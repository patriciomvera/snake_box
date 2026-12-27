import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s31345 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 8560172056890246201400) (lf 90117)) (node (lf 11476967587) (lf 9298194936729743179822) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 1022435872735952918) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 6493974571253223391252) (lf 909421) (lf 909421))) (node (node (lf 1646761) (lf 102263507337268) (lf 122059750096976) (lf 1646761)) (node (lf 11745452171) (lf 1135007169977909302) (lf 11745452171) (lf 11745452171)) (node (lf 101553310987325458780586000) (lf 1022424879901212728) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 8560027923010472411158) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 1089648) (lf 5570256915) (lf 5570256915)) (node (lf 837769598262853778) (lf 139652607492186) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777753) (lf 81373255860236) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 7305649331493499338784) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 1144034161046044762) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 9298194960918998990938) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 5903633721598635327502) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277079) (lf 7674737337554715590692) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3506533) (lf 114361826410556) (lf 1335431)) (node (lf 56628540203047) (lf 15301640244) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 1022413883174158368) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 6789149498030877360148) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 12214919222) (lf 13624369291) (lf 13624369291)) (node (lf 15906349197) (lf 102262098214970) (lf 15906349197) (lf 15906349197)) (node (lf 14295916739) (lf 936853182742134846) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 101165136543766) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 1008918475777507404) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957911) (lf 981896874993238092) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622493337) (lf 6789122472035066576908) (lf 123709622493337) (lf 123709622493337)) (node (lf 115457101795695841518534718) (lf 1153018272367902752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684796045) (lf 126452897808486) (lf 12684796045) (lf 12684796045)) (node (lf 1597507) (lf 1022421578413490188) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909216) (lf 7674584203072756809742) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211559) (lf 7674701309857208188966) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3408241) (lf 1153040264614051902) (lf 1613957)) (node (lf 1384489) (lf 1144031961552699444) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531337228) (lf 1022421580024102948) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484325) (lf 104463537258516) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723237347941498886) (lf 954865384510095418) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957880799342247591950) (lf 123158993305676) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311307415701) (lf 13959454800) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089207) (lf 8560181045397803286550) (lf 2089207) (lf 2089207))) (node (node (lf 1677910037) (lf 138547525812302) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 1026938369496236110) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 7674638245168773726220) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162371) (lf 8560172043696106668064) (lf 3162371) (lf 3162371))) (node (node (lf 14966841505) (lf 102266258800686) (lf 14966841505) (lf 14966841505)) (node (lf 97926681115943860034904068) (lf 1022420479036063758) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280612) (lf 7674692289463813898254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 101166881374256) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598041) (lf 3441021) (lf 1153049061109858372) (lf 598041)) (node (lf 12416524453) (lf 123157516910646) (lf 12416524453) (lf 12416524453)) (node (lf 100948774286038799349235726) (lf 1022435873809694758) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 6051252714582900473878) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219409) (lf 14362001413) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688745) (lf 123159530176596) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038389123694614) (lf 2097403) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248886969) (lf 7674638252865355120666) (lf 17248886969) (lf 17248886969))) (node (node (lf 12416458905) (lf 1026938371845161046) (lf 12416458905) (lf 12416458905)) (node (lf 94905178115550791936065562) (lf 9371909876321398472788) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025195735) (lf 8560172032700990390284) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293453) (lf 7231916400593078714404) (lf 3293453) (lf 3293453))) (node (node (lf 999903581216882830) (lf 1035923578652573742) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 98530627489893313900199942) (lf 1022424877485293588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1153040261392826382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490125) (lf 8560181059691454447664) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548871) (lf 3473755) (lf 114361557975096) (lf 548871)) (node (lf 1351717) (lf 1135007169977434164) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 140754333909014) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 7305631310497920057364) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 1105972) (lf 122060286967896) (lf 1812045835)) (node (lf 11879669901) (lf 117660227125306) (lf 11879669901) (lf 11879669901)) (node (lf 1008921229187940496) (lf 1022435875017654328) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974899) (lf 1153012774138593302) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 16912539772) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 138553498501216) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332377) (lf 6493929530858903093260) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436586065690684) (lf 6789149504627947126816) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12550627467) (lf 123154362925152) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672815) (lf 1135030259722092640) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401054597152) (lf 82472901722126) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195163) (lf 127554355527716) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3457383) (lf 8191327249606954909756) (lf 1597579)) (node (lf 100616656707747) (lf 17046683700) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698520779) (lf 1022425977802244128) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 96766955749396) (lf 1859755) (lf 1859755))) (node (node (lf 9887797105876965343236) (lf 963870384741597238) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062952877965000844) (lf 9298122885732774887482) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14430134419) (lf 1022425980218163268) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 7674692293861860409366) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256632912558071889926) (lf 116557292929102) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 112157702864972) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272217) (lf 87970325725196) (lf 15101272217) (lf 15101272217)) (node (lf 141304358887647) (lf 7969822190140798730272) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103364831690892) (lf 138547525812336) (lf 103364831690892) (lf 103364831690892)) (node (lf 13624713411) (lf 15234859020) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 91268994875406) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 107763280150566) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3506545) (lf 1153049060707205182) (lf 319495)) (node (lf 7046766631) (lf 1035951066443415604) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 1022431475628900388) (lf 114912724033677) (lf 114912724033677)) (node (lf 2072813) (lf 8560172037099036901396) (lf 2072813) (lf 2072813))) (node (node (lf 11745222795) (lf 1144016568994218042) (lf 11745222795) (lf 11745222795)) (node (lf 97318524477583) (lf 138552156323916) (lf 97318524477583) (lf 97318524477583)) (node (lf 117112082825364) (lf 1044959922079203408) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114783975) (lf 1153035863883120662) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 963886877550231636) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 119854284357710) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956382669815962) (lf 1153018271025725452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 1153030366995988512) (lf 3514795) (lf 3514795))) (node (node (lf 12819062927) (lf 119858445107246) (lf 12819062927) (lf 12819062927)) (node (lf 125908377182403) (lf 1022435872199081998) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 7305793436785970806798) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 7674692308155511570480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253511) (lf 3359103) (lf 1153035867104346182) (lf 1253511)) (node (lf 15637881001) (lf 138550679928886) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 140754334040102) (lf 1712209) (lf 1712209)) (node (lf 139654017630382) (lf 6936696430122569564182) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14026940559) (lf 14630821978) (lf 14026940559) (lf 14026940559)) (node (lf 11879702697) (lf 119861129461846) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881991) (lf 5903597691702104670220) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753999036600) (lf 7674728324857902694426) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 50031738707987) (lf 117656804786262) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399648923) (lf 9298140915524447191126) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321431) (lf 8560226075896518934540) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 7231952429390097743908) (lf 3244303) (lf 3244303))) (node (node (lf 158336117121048) (lf 9298113871936450363438) (lf 158336117121048) (lf 158336117121048)) (node (lf 127008023044291) (lf 1022435872601735188) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 1153043559927758862) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457359) (lf 1153035865627951152) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 122058139484216) (lf 286739)) (node (lf 88255274414891845003001860) (lf 1026922976333217844) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 1022420479841370138) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 8560009907512451268628) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 116557158711348) (lf 127558247841886) (lf 9597722763)) (node (lf 12685025445) (lf 126456320278586) (lf 12685025445) (lf 12685025445)) (node (lf 1008921229187940496) (lf 140754334187576) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 111830139851395718072385586) (lf 7305703369191469744150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 17046757502) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 138553766936676) (lf 1499191) (lf 1499191)) (node (lf 12691792317210304249880) (lf 82472767504396) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140754468946156) (lf 1153012774809681952) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10805797005) (lf 1144037459715145824) (lf 10805797005) (lf 10805797005)) (node (lf 12819325103) (lf 1022398488668962828) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 6493974567954688507918) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 7674638259462424887334) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7674737351848366751806) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 1026932871938015284) (lf 127005338427555) (lf 127005338427555)) (node (lf 981896882577490058) (lf 15235022880) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224444023323630321834) (lf 7674674278363839266836) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758472331) (lf 1008906381149601846) (lf 13758472331) (lf 13758472331)) (node (lf 26941189349415) (lf 1008908578629353530) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 1044959921273897028) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 7674701301061115166742) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282175639) (lf 119855827861582) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 8265123241897275113548) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002698) (lf 7674584201973245181964) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099734106334) (lf 7674692299359418548256) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805797007) (lf 11677368366) (lf 10805797007) (lf 10805797007)) (node (lf 14161633475) (lf 1022398488803180558) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 7674638246268285353998) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 8560226090190170095654) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3506547) (lf 1153030369411907652) (lf 1368199)) (node (lf 3825606697) (lf 1135033558256894004) (lf 3825606697) (lf 3825606697)) (node (lf 1062963875027697804) (lf 1044959919126413348) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523751535) (lf 8560226080294565445652) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731791) (lf 13691314252) (lf 2214731791) (lf 2214731791)) (node (lf 131404458745999) (lf 14630469710) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106587159) (lf 140754334384208) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 127553416003606) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972959257) (lf 1135023663256404052) (lf 5972959257) (lf 5972959257)) (node (lf 12416639129) (lf 1135030259721961550) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701915) (lf 8560117989505461846028) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 1153035864554209312) (lf 3227913) (lf 3227913))) (node (node (lf 14966513807) (lf 11677859886) (lf 14966513807) (lf 14966513807)) (node (lf 125908377247941) (lf 140754333843470) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062975421309026468) (lf 8560172033800502018062) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342661) (lf 8560145030894435418160) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253509) (lf 3473791) (lf 122059079008326) (lf 1253509)) (node (lf 3959775267) (lf 918834387058524214) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192783) (lf 1022431476434206768) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 87970996813846) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879587985) (lf 15033475168) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 14362214486) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 78074720927756) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024123) (lf 1153035864151556122) (lf 1024123) (lf 1024123))) (node (node (lf 1270064576834265098) (lf 1144031962157006934) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224227824150619963546) (lf 9371954913417183887446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587355) (lf 127552744914956) (lf 17114587355) (lf 17114587355)) (node (lf 3195157) (lf 7674692301558441803812) (lf 3195157) (lf 3195157))) (node (node (lf 1319057) (lf 9298122879135705120814) (lf 1319057) (lf 1319057)) (node (lf 1035945575462789254) (lf 1022401787874983958) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282128667113555558440) (lf 6789077440436839301140) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391829) (lf 1153043562209460272) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 7674728343549600366652) (lf 1204357)) (node (lf 15369281699) (lf 14227767348) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 15234973722) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 7231862348601457147924) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 125351036878855) (lf 10403045515) (lf 10403045515)) (node (lf 15906250893) (lf 918836583800078394) (lf 15906250893) (lf 15906250893)) (node (lf 6107619411) (lf 12617277500) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1153018271696814102) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 963882479369502796) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 139653412798566) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 7674539165976971395084) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529118) (lf 7305703374689027883040) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684845197) (lf 1135032459483644004) (lf 12684845197) (lf 12684845197)) (node (lf 140200551833775) (lf 1022407284762116108) (lf 140200551833775) (lf 140200551833775)) (node (lf 141302345441441) (lf 87970459942926) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195173) (lf 7674674288259443916838) (lf 3195173) (lf 3195173)))) (node (node (node (lf 565253) (lf 3457387) (lf 114361960628286) (lf 565253)) (node (lf 8486285992611741450374) (lf 1026937269984591924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12248998395249496195084) (lf 140754333990944) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584194637) (lf 7674692292762348781588) (lf 7584194637) (lf 7584194637))) (node (node (lf 1679501) (lf 12482723847) (lf 1679501) (lf 1679501)) (node (lf 26941189316623) (lf 13690847308) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308434414017740820) (lf 1022439174492110918) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800631) (lf 107762206408726) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145171) (lf 126452763508814) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 1144026463994773580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 8560036924712169029644) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249067261) (lf 1153025968949411872) (lf 17249067261) (lf 17249067261))) (node (node (lf 12819112087) (lf 1035923578652360750) (lf 12819112087) (lf 12819112087)) (node (lf 55531042086981) (lf 1022407284896333838) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7674674275065304383502) (lf 1876069) (lf 1876069)) (node (lf 3227961) (lf 17181229094) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204817) (lf 3219847) (lf 122058944790596) (lf 204817)) (node (lf 11879653543) (lf 12214452278) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 1022421580158320678) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 17181081620) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 1105998) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 917582) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 47834326425623) (lf 15235530846) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249001657) (lf 7674566195271317061658) (lf 17249001657) (lf 17249001657))) (node (node (lf 14563877015) (lf 981902375571374166) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399003) (lf 8412679184486756958292) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909938767) (lf 8560145011103226118156) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 1153043561135718432) (lf 3178765) (lf 3178765))) (node (node (lf 999887088542466190) (lf 8265060175009817395246) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8412670172895966150788) (lf 1022407285298987028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 114358739402766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342663) (lf 107763951239216) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384593) (lf 11678031918) (lf 1153049061244076102) (lf 1384593)) (node (lf 1532075) (lf 8486484158687564480566) (lf 1532075) (lf 1532075)) (node (lf 62128917192781) (lf 140752723509296) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 6789140491931134230550) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 125358956118106) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 6051198665889813790732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 6493992592248802672672) (lf 2072827) (lf 2072827))) (node (node (lf 1794203) (lf 119855693824090) (lf 1794203) (lf 1794203)) (node (lf 68723570860085) (lf 1008926170815397978) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690018385) (lf 6789068429939049660430) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 104464611000356) (lf 3326229) (lf 3326229))) (node (node (lf 15100813465) (lf 8486511175887282241582) (lf 15100813465) (lf 15100813465)) (node (lf 5436416071) (lf 1022418280549646358) (lf 5436416071) (lf 5436416071)) (node (lf 15638257833) (lf 1153003977911222292) (lf 15638257833) (lf 15638257833)) (node (lf 3424599) (lf 104465953177656) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 7674737348549831868472) (lf 155653)) (node (lf 12013838499) (lf 12214255668) (lf 12013838499) (lf 12013838499)) (node (lf 7047028805) (lf 15234940950) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 6789122476433113088020) (lf 893027) (lf 893027))) (node (node (lf 7379454317793767374980) (lf 425989) (lf 127557308317776) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 112162668904506) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556937) (lf 1022425979412856888) (lf 123709085556937) (lf 123709085556937)) (node (lf 958515) (lf 7305658333195195957270) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 1106032) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 125359358771296) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 8559955859918876213260) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436586065756268) (lf 7674584212968361459744) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698373275) (lf 1026943867054456839) (lf 14698373275) (lf 14698373275)) (node (lf 34638576148527) (lf 9371981937213971415130) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457315872) (lf 6493929531958414721038) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293463) (lf 8560181053094384680996) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3359079) (lf 8560226102284798001212) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 15435874356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 1022418281220735008) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 7674593213570546450452) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 918834388467810358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846773498378748044) (lf 1135009369000886330) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14295916691) (lf 1022431477373730878) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 8560117995003019984918) (lf 1728691) (lf 1728691))) (node (node (lf 14295441557) (lf 1135019265344110668) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091751) (lf 1008918473160114252) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 7231844329804901122060) (lf 14564368585) (lf 14564368585)) (node (lf 141304358953199) (lf 6936804522011184791584) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 846764701211852940) (lf 1135033558995271782) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4765294659) (lf 1022425976460066828) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564843680) (lf 8560027918612425900046) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227943) (lf 104464745218086) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3441009) (lf 122058542137406) (lf 1105927)) (node (lf 2751782949) (lf 1008926169741606964) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 1022424878559035428) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 1153025968144105492) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105863934074886) (lf 981886982408585274) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105015240155307) (lf 125358016593996) (lf 105015240155307) (lf 105015240155307)) (node (lf 118761551708356) (lf 15235416144) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023655) (lf 1153030366324899862) (lf 2023655) (lf 2023655))) (node (node (lf 2214797335) (lf 139646903238734) (lf 2214797335) (lf 2214797335)) (node (lf 31339772813353) (lf 117655261069390) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126021967331868826) (lf 7969786150348663422988) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195139) (lf 7674737335355692335136) (lf 3195139) (lf 3195139))) (node (node (lf 10403111055) (lf 112161863598126) (lf 10403111055) (lf 10403111055)) (node (lf 125907571876035) (lf 1022425976594284558) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598382910851810972958756) (lf 7674701296663068655630) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3473723) (lf 8191183127821809025072) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598057) (lf 3473789) (lf 7969930297422576746566) (lf 598057)) (node (lf 15637749925) (lf 125356540198966) (lf 15637749925) (lf 15637749925)) (node (lf 100949364581849158054887438) (lf 15235072038) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 6125039690877872898070) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 14362386518) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688721) (lf 14227996756) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110882003) (lf 1044959923018727518) (lf 122610110882003) (lf 122610110882003)) (node (lf 17248755897) (lf 96767358402586) (lf 17248755897) (lf 17248755897))) (node (node (lf 14563942553) (lf 1035945570965700694) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 9298140914424935563348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862875) (lf 7674737324360576057356) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326221) (lf 7674638258362913259556) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 95665028448302) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1022425976996937748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 122055320911886) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359055) (lf 1153030368069730352) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 8191291218610912624696) (lf 155659)) (node (lf 55528894275619) (lf 1144014369366392884) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512069) (lf 1022407285701640218) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 7674566191972782178324) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 112159112134708) (lf 127557845188696) (lf 2885787659)) (node (lf 12684976293) (lf 119859250413626) (lf 12684976293) (lf 12684976293)) (node (lf 114912656949392) (lf 15235219512) (lf 114912656949392) (lf 114912656949392)) (node (lf 811091) (lf 6789194535126662774806) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 17046683653) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 139653010145376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103971162662587912732344344) (lf 7231799293808627335180) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347516) (lf 7674593220167616217120) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111115) (lf 1135030260326170720) (lf 14698111115) (lf 14698111115)) (node (lf 105015911309487) (lf 9298194966416557129828) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179345) (lf 1153003977508569102) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 17181212708) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3506535) (lf 127555966140476) (lf 1335443)) (node (lf 127005338443943) (lf 112155421147188) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 1022431475360464928) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 8560081965106489327636) (lf 2056395) (lf 2056395))) (node (node (lf 1207006482449645572) (lf 981884783251111990) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1062952877562298508) (lf 9371909862027747311674) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14698569923) (lf 1022431477776384068) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 7969840199041750106134) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 117656670355534) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015642841255) (lf 8412670172889455689804) (lf 105015642841255) (lf 105015642841255)) (node (lf 8265118743802991411352) (lf 8560009903114404757516) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304358887615) (lf 101165807632416) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 103364428988556) (lf 139646903238768) (lf 103364428988556) (lf 103364428988556)) (node (lf 14161584323) (lf 1022439170599796748) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 1153012773601722382) (lf 843875) (lf 843875)) (node (lf 3178801) (lf 8191246172719034187814) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3359091) (lf 7674737355146901635140) (lf 581639)) (node (lf 3288670245) (lf 1135030259721961524) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027697860) (lf 1022435873675477028) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941709) (lf 7674737328758622568468) (lf 1941709) (lf 1941709))) (node (node (lf 783705509597364358) (lf 13690830853) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015240155279) (lf 139651667968076) (lf 105015240155279) (lf 105015240155279)) (node (lf 118761551593620) (lf 140751447810128) (lf 118761551593620) (lf 118761551593620)) (node (lf 17114783959) (lf 118757322850326) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 981901275925528660) (lf 3825410069) (lf 3825410069)) (node (lf 1405154423445192728) (lf 1135026961187029070) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1826911) (lf 7231952416195958210572) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 114359947362336) (lf 3383707) (lf 3383707))) (node (node (lf 14966546575) (lf 123156980039726) (lf 14966546575) (lf 14966546575)) (node (lf 117111747322053) (lf 15234875406) (lf 117111747322053) (lf 117111747322053)) (node (lf 1062977070778040516) (lf 7674728318260832927758) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227973) (lf 8560136023695180660784) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384583) (lf 3383707) (lf 118760544075846) (lf 1384583)) (node (lf 8560118009301034123428) (lf 139650191573046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 53331750412365) (lf 1022420481317765168) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 7231844335302459260950) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805715085) (lf 14630469639) (lf 10805715085) (lf 10805715085)) (node (lf 11879702673) (lf 123159664394326) (lf 11879702673) (lf 11879702673)) (node (lf 135804653084887) (lf 6493893502061884063756) (lf 135804653084887) (lf 135804653084887)) (node (lf 140753998905528) (lf 114359544709146) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 50031738707979) (lf 1135024762768031830) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911211163) (lf 9371927891819419615318) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603743) (lf 1153035863212032012) (lf 17114603743) (lf 17114603743)) (node (lf 3260687) (lf 7674674287159932289060) (lf 3260687) (lf 3260687))) (node (node (lf 158336117121040) (lf 8043744282121173909550) (lf 158336117121040) (lf 158336117121040)) (node (lf 963880284776317062) (lf 15234924564) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454243913) (lf 1153049057485979662) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490127) (lf 122057602613296) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548883) (lf 3473761) (lf 127555697705016) (lf 548883)) (node (lf 10773348927598900822020) (lf 1135009369000722484) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027399365) (lf 1022425977399590938) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 1153009475469443092) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 119855827861556) (lf 17181687902) (lf 10403029131)) (node (lf 11879620749) (lf 12483166266) (lf 11879620749) (lf 11879620749)) (node (lf 1728595) (lf 1022421581634715708) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 7674638250666331865110) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 112159112151116) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 139653278580836) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509781) (lf 8191029985643268849676) (lf 123709622509781) (lf 123709622509781)) (node (lf 140754468946108) (lf 6789194540624220913696) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12684894363) (lf 1035953267547095140) (lf 12684894363) (lf 12684894363)) (node (lf 140200551866543) (lf 1022399588180606988) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345490593) (lf 6789122473134578204686) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277089) (lf 96768163708966) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106501) (lf 3309929) (lf 108864402407486) (lf 106501)) (node (lf 127005875298467) (lf 123151745400884) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1022439171941974048) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 100064484524086) (lf 13758472331) (lf 13758472331)) (node (lf 34637904994347) (lf 9298167921729048674362) (lf 34637904994347) (lf 34637904994347)) (node (lf 48933972254741) (lf 1022431477910601798) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 104463671476246) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 123154228576334) (lf 14429659287) (lf 14429659287)) (node (lf 135802505322647) (lf 8412724216084984234060) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844703002650) (lf 90169349013516) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445881521099734106302) (lf 103364830920736) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819112091) (lf 95662746533934) (lf 12819112091) (lf 12819112091)) (node (lf 8338874188302428700867) (lf 1022399588314824718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 96766553096206) (lf 1892579) (lf 1892579)) (node (lf 3424565) (lf 1153035864956862502) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3252619) (lf 114362363281476) (lf 1630343)) (node (lf 7046832169) (lf 1144052852273938484) (lf 7046832169) (lf 7046832169)) (node (lf 1062962225558880396) (lf 1022413883576811558) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 1153035863748902932) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 638981) (lf 3288473615) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 15033172046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775721031) (lf 15235481688) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577650871) (lf 17181098006) (lf 16577650871) (lf 16577650871))) (node (node (lf 5973155865) (lf 1135023663390621780) (lf 5973155865) (lf 5973155865)) (node (lf 101717040758936) (lf 1144037459110920270) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332690001999) (lf 1153022669072302092) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260681) (lf 122056528871456) (lf 3260681) (lf 3260681))) (node (node (lf 14966841495) (lf 138550143057966) (lf 14966841495) (lf 14966841495)) (node (lf 7822338331541218279556) (lf 1022399588717477908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 108861181181966) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 1153025970023153712) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384581) (lf 3506559) (lf 127556637229126) (lf 1384581)) (node (lf 3959775243) (lf 100063074959414) (lf 3959775243) (lf 3959775243)) (node (lf 53331750412305) (lf 1022435874480783408) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992432) (lf 8560009908611962896406) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027071633) (lf 15033491552) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 8190993956846249820172) (lf 135804250415255) (lf 135804250415255)) (node (lf 1040507) (lf 127553684439066) (lf 1040507) (lf 1040507))) (node (node (lf 1269907) (lf 1008926172224684122) (lf 1269907) (lf 1269907)) (node (lf 9224218816401005428890) (lf 8486529212276024311894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587351) (lf 17181016076) (lf 17114587351) (lf 17114587351)) (node (lf 3227925) (lf 103365099356196) (lf 3227925) (lf 3227925))) (node (node (lf 1843361) (lf 8265123225404600696878) (lf 1843361) (lf 1843361)) (node (lf 1035945575395639430) (lf 1022405086409916438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960214593576) (lf 7674521155976508391444) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424597) (lf 7674692312553558081592) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 107764756545596) (lf 1335429)) (node (lf 15369314469) (lf 14362001460) (lf 15369314469) (lf 15369314469)) (node (lf 15638077641) (lf 1044959918455324698) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 7674584206371291693076) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 126452897726516) (lf 11476787339) (lf 11476787339)) (node (lf 12684927117) (lf 8265060181606887161914) (lf 12684927117) (lf 12684927117)) (node (lf 6107586579) (lf 15235252284) (lf 6107586579) (lf 6107586579)) (node (lf 2056419) (lf 7231952421693516349462) (lf 2056419) (lf 2056419))) (node (node (lf 10182981044251920580612) (lf 963882479503720524) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730988573316399126) (lf 16912449648) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 6051252709085342334988) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 7674638256163890004000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805747853) (lf 1144039658604183652) (lf 10805747853) (lf 10805747853)) (node (lf 17114325175) (lf 1022408384273760268) (lf 17114325175) (lf 17114325175)) (node (lf 141302345375905) (lf 8560009904213916385294) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260709) (lf 101166210285606) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1155205) (lf 3506539) (lf 8191291221909447508030) (lf 1155205)) (node (lf 8486322021408760414342) (lf 981902372551442484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827885064449117683724) (lf 1022408385884373028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 103364025614356) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 12483354682) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 116561923440716) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311307530437) (lf 1044959921408114758) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 8560172038198548529174) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429905047) (lf 126452897726542) (lf 14429905047) (lf 14429905047)) (node (lf 9076626847213796245654) (lf 116555749425230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 6789194529629104635916) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067233) (lf 7305793446681575456800) (lf 17249067233) (lf 17249067233))) (node (node (lf 14966595735) (lf 1135002771930906670) (lf 14966595735) (lf 14966595735)) (node (lf 97926090784102505085681668) (lf 1022408384407977998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64328477483045) (lf 101164599672846) (lf 64328477483045) (lf 64328477483045)) (node (lf 3277113) (lf 1153043561538371622) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335889) (lf 3375485) (lf 127556503011396) (lf 335889)) (node (lf 12416524455) (lf 116560447045686) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784527) (lf 1022425978204897318) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927727) (lf 1153043560330412052) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 14227767301) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 16912449614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641372183) (lf 15571116136) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577798361) (lf 7231862351899992031258) (lf 16577798361) (lf 16577798361))) (node (node (lf 10805780629) (lf 1008923973201428566) (lf 10805780629) (lf 10805780629)) (node (lf 34638576050203) (lf 8486466160781729382484) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1153025967607234572) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 7231871364596804927524) (lf 3195149) (lf 3195149))) (node (node (lf 999903581619568790) (lf 963865983540903982) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 8412670172896167501956) (lf 1022408384810631188) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563297027211302) (lf 8560226076996030562318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375437) (lf 8560172052492199690288) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646737) (lf 11678048302) (lf 8191327260602071187536) (lf 1646737)) (node (lf 1400971) (lf 981884781841825846) (lf 1400971) (lf 1400971)) (node (lf 62127843418129) (lf 140754334122032) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 6936714444521079078934) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1543675923) (lf 15435874309) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 126458467762266) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 6493920523659648335884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 6789140497428692369440) (lf 2089211) (lf 2089211))) (node (node (lf 12550627475) (lf 119855828041818) (lf 12550627475) (lf 12550627475)) (node (lf 1548475) (lf 9298167939321234718810) (lf 1548475) (lf 1548475)) (node (lf 53332690018337) (lf 7674512145478718750734) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 1153025969217847332) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 1008901981559586862) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 1022420479572934678) (lf 5973286983) (lf 5973286983)) (node (lf 15638241481) (lf 7674539170375017906196) (lf 15638241481) (lf 15638241481)) (node (lf 3178841) (lf 1153025970560024632) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 108863999754296) (lf 286725)) (node (lf 12013854883) (lf 1026920777309929524) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 1022439171270885398) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 6936696429023057936404) (lf 893003) (lf 893003))) (node (node (lf 1138699) (lf 1089588) (lf 17181573200) (lf 1138699)) (node (lf 12550758539) (lf 12482887738) (lf 12550758539) (lf 12550758539)) (node (lf 123709085556881) (lf 936849884207251512) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 7674593214670058078230) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 16912449541) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 126458870415456) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348809) (lf 1153002877862707212) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 90170691190816) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550627475) (lf 1035951068658057312) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 9298185957018279116896) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457250336) (lf 7305586271203111387150) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326231) (lf 114360215797796) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3408231) (lf 1153035866433257532) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 917556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1022420480244023328) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 6789194534027151147028) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 100064484245558) (lf 1155085) (lf 1155085)) (node (lf 1062952877965000868) (lf 9298113878533520130106) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698602707) (lf 15235268670) (lf 14698602707) (lf 14698602707)) (node (lf 1126035161941164210) (lf 1153022669743390742) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 954846693886673028) (lf 1144026464464650316) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091735) (lf 1026932871938031692) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368537) (lf 7305631306099873546252) (lf 14564368537) (lf 14564368537)) (node (lf 141304358953183) (lf 7231952427191074488352) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 87971266199692) (lf 1144040758115811430) (lf 87971266199692) (lf 87971266199692)) (node (lf 5570601027) (lf 1022431474018287628) (lf 5570601027) (lf 5570601027)) (node (lf 1153045214162190496) (lf 7305658328797149446158) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3260711) (lf 1153025969352065062) (lf 3260711) (lf 3260711)))) (node (node (node (lf 122887) (lf 3457393) (lf 127556100358206) (lf 122887)) (node (lf 3288670247) (lf 1135026961187029044) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 1022425978070679588) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941733) (lf 7674728321559367811092) (lf 1941733) (lf 1941733))) (node (node (lf 9731956875) (lf 1008908580172857402) (lf 9731956875) (lf 9731956875)) (node (lf 97318524510351) (lf 126457528238156) (lf 97318524510351) (lf 97318524510351)) (node (lf 118761551708308) (lf 999913473130086480) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023639) (lf 114359276273686) (lf 2023639) (lf 2023639))) (node (node (lf 3825410071) (lf 139647037456462) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813337) (lf 1135024762163740750) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126021967331803290) (lf 96766418878476) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260675) (lf 8191246169420499304480) (lf 3260675) (lf 3260675))) (node (node (lf 12819062935) (lf 11677581358) (lf 12819062935) (lf 12819062935)) (node (lf 117111747289283) (lf 936826794463068174) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076771388835266596) (lf 104463134605326) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 8560118009296671146032) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 114362497499206) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 126456051843126) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929465358) (lf 1022439172344627238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 6493974572352735019030) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715087) (lf 14362402902) (lf 10805715087) (lf 10805715087)) (node (lf 1369121227842846736) (lf 138552693194836) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311441748167) (lf 140752723886174) (lf 119311441748167) (lf 119311441748167)) (node (lf 15638143161) (lf 8560081968405024210970) (lf 15638143161) (lf 15638143161))) (node (node (lf 14564139161) (lf 1035945571099918422) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559987) (lf 9371927890719907987540) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101321435) (lf 108861046964236) (lf 15101321435) (lf 15101321435)) (node (lf 3162383) (lf 96768029491236) (lf 3162383) (lf 3162383))) (node (node (lf 158331889188880) (lf 1135002771931119662) (lf 158331889188880) (lf 158331889188880)) (node (lf 98531217821732469624815622) (lf 936830092997951508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 127552879132686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408207) (lf 114361021104176) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 8560226100085774745656) (lf 286731)) (node (lf 10773132748219717271556) (lf 12482723892) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027399367) (lf 1022408385213284378) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 7969714097152671875092) (lf 909355) (lf 909355))) (node (node (lf 5033271307) (lf 112159246352436) (lf 17181638744) (lf 5033271307)) (node (lf 11476967565) (lf 123157785346106) (lf 11476967565) (lf 11476967565)) (node (lf 123159329734800) (lf 1022439173552586808) (lf 123159329734800) (lf 123159329734800)) (node (lf 811059) (lf 6936768487716607623190) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 17046741118) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 126459138850916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691760790363645214744) (lf 7674521151578461880332) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711436585663037500) (lf 91270202834976) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14698373275) (lf 1135030260460388448) (lf 14698373275) (lf 14698373275)) (node (lf 12819325111) (lf 1144052852273938544) (lf 12819325111) (lf 12819325111)) (node (lf 141302345490649) (lf 6493947546356924235790) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178785) (lf 1153043561404153892) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3539303) (lf 17181409340) (lf 1597587)) (node (lf 127005875314855) (lf 981896874993221684) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504387) (lf 1022435873407041568) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 1153018271562596372) (lf 2056363) (lf 2056363))) (node (node (lf 1207006482650996740) (lf 981884783385329718) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1062952877964951692) (lf 9298140900131284402234) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14698569875) (lf 15235317828) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 103364159832086) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517546404981246148614) (lf 117656804573262) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 8486466156383682871372) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1153009474932572172) (lf 1794139) (lf 1794139)) (node (lf 141304358756543) (lf 8560118000500578123808) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 103364831641740) (lf 139647037456496) (lf 103364831641740) (lf 103364831641740)) (node (lf 13624729795) (lf 1044959917515800588) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 6789194530728616263694) (lf 811075) (lf 811075)) (node (lf 3211569) (lf 1153030367398641702) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1171591) (lf 3391859) (lf 8191246189211708604484) (lf 1171591)) (node (lf 3825541157) (lf 1144037459110920244) (lf 3825541157) (lf 3825541157)) (node (lf 936861435992506508) (lf 15235055652) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 8560181044298291658772) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 13691297868) (lf 1187857) (lf 1187857)) (node (lf 131404458762415) (lf 14227767374) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 140752723771472) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 1153040261929697302) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972893717) (lf 1035944471454072916) (lf 5972893717) (lf 5972893717)) (node (lf 1405154423310975000) (lf 1144034160575987790) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332690034775) (lf 7674674273965792755724) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 8191291205416773091360) (lf 3178761) (lf 3178761))) (node (node (lf 14966841499) (lf 125356003328046) (lf 14966841499) (lf 14966841499)) (node (lf 125907840344261) (lf 1044959917650018318) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062977070778040484) (lf 107761669537806) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260741) (lf 7305766433879904206896) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646727) (lf 3408255) (lf 8560262136579375169606) (lf 1646727)) (node (lf 1400875) (lf 918834384776822838) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 1022425978875985968) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722499121) (lf 7674566193072293806102) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879456909) (lf 14630838362) (lf 11879456909) (lf 11879456909)) (node (lf 97318457376912) (lf 125358687682646) (lf 97318457376912) (lf 97318457376912)) (node (lf 122610110881943) (lf 7305550241306580729868) (lf 122610110881943) (lf 122610110881943)) (node (lf 135255501242552) (lf 8191291202118238208026) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1270064574753816586) (lf 1135024762902249558) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150620029098) (lf 1008923971792142422) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612375) (lf 118756651761676) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326223) (lf 101166076067876) (lf 3326223) (lf 3326223))) (node (node (lf 1297089471455625232) (lf 8265105211006091182126) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1035937878814244998) (lf 1022439171136667668) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454227529) (lf 5903633724897170210836) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342673) (lf 127555160834096) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 17181376568) (lf 77978150488493595035746308)) (node (lf 10773348927599102173188) (lf 13690830900) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14564270277) (lf 1022431474957811738) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 6493992585651732906004) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 123151745187847) (lf 17181769832) (lf 11476770955)) (node (lf 12685025421) (lf 138550948364346) (lf 12685025421) (lf 12685025421)) (node (lf 5839167571) (lf 1022425979681292348) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 96767089967126) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 112159246368844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 15435956326) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384981) (lf 8559964867118130970636) (lf 14564384981) (lf 14564384981)) (node (lf 139105000063164) (lf 6936768493214165762080) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10403094669) (lf 1035953267681312868) (lf 10403094669) (lf 10403094669)) (node (lf 17114325179) (lf 1022401787203895308) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441489) (lf 6936696425724523053070) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326241) (lf 8560081975002093977638) (lf 3326241) (lf 3326241)))) (node (node (node (lf 172037) (lf 3359083) (lf 1153030369009254462) (lf 172037)) (node (lf 127005875364007) (lf 126450682937396) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1044959918857977888) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 8560117993903508357140) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187981) (lf 12482723845) (lf 1187981) (lf 1187981)) (node (lf 26941189349391) (lf 9298185936127558189114) (lf 26941189349391) (lf 26941189349391)) (node (lf 12544308436063486623812) (lf 1022435875957178438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800679) (lf 1153025968278323222) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282159251) (lf 123154362794062) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 1008918474234003532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844702937114) (lf 8560027917512914272268) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445881521099733975230) (lf 7674701306558673305632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966595739) (lf 981880382318608430) (lf 14966595739) (lf 14966595739)) (node (lf 1613893) (lf 1022401787338113038) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 8560081961807954444302) (lf 1859779) (lf 1859779)) (node (lf 3522871) (lf 1153040263003439142) (lf 3522871) (lf 3522871)))) (node (node (node (lf 139271) (lf 3449251) (lf 8191291225207982391364) (lf 139271)) (node (lf 7046897705) (lf 102266795671606) (lf 7046897705) (lf 7046897705)) (node (lf 1062963875027648652) (lf 1022418281623388198) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584210991) (lf 122055723565076) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 1089614) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 15301640270) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 1022439175700070488) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249001705) (lf 1153043560464629782) (lf 17249001705) (lf 17249001705))) (node (node (lf 10268893333) (lf 1144030862511161428) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 1144040757645852750) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 8560136003903971360780) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 127554087092256) (lf 3293449) (lf 3293449))) (node (node (lf 14966841487) (lf 139649654702126) (lf 14966841487) (lf 14966841487)) (node (lf 8412634141899923931268) (lf 1022401787740766228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 8560181040999756775438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 7305793455477668479024) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646725) (lf 1105925) (lf 17181491270) (lf 1646725)) (node (lf 1433771) (lf 8486466144289054965814) (lf 1433771) (lf 1433771)) (node (lf 62127843434513) (lf 15235153968) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225344864161882050265136) (lf 1153009475603660822) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14027202705) (lf 15301640197) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 139652339056726) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 1152999579327774732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007707) (lf 17181130778) (lf 1007707) (lf 1007707))) (node (node (lf 1269899) (lf 1008926172358901850) (lf 1269899) (lf 1269899)) (node (lf 9224227823600260169882) (lf 9371981935014948159574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465621479638) (lf 1153043559793541132) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277077) (lf 8560136017098110894116) (lf 3277077) (lf 3277077))) (node (node (lf 15100813465) (lf 9298140893534214635566) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 1022407285433204758) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 7969669061156398088212) (lf 15638257893) (lf 15638257893)) (node (lf 3490133) (lf 8560136028093227171896) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 7969885255928744820796) (lf 1597573)) (node (lf 1026913085091496068) (lf 14630469684) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638143177) (lf 1022407286104293408) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 90169885884436) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 139647037456436) (lf 13624270987) (lf 13624270987)) (node (lf 15906349221) (lf 918836586081779770) (lf 15906349221) (lf 15906349221)) (node (lf 14430150867) (lf 1022439173821022268) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 7674674279463350894614) (lf 2056403) (lf 2056403))) (node (node (lf 10182981059645284720644) (lf 981896877879017548) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015777091763) (lf 17046683760) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622493385) (lf 6125039685380314759180) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093884496544902398014) (lf 96767761055776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684894357) (lf 1144039658738401380) (lf 12684894357) (lf 12684894357)) (node (lf 17114325167) (lf 1022413881831981068) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564909264) (lf 1153009475066789902) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309861) (lf 8560118003799113007142) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3285391) (lf 8560226103384309628990) (lf 1220741)) (node (lf 8486322024707362447494) (lf 1008923970718318644) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12249124497688531386380) (lf 1022418281489170468) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 8560136008302017871892) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 918836587491065914) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770743823) (lf 117661435084876) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311307530389) (lf 972891875365814352) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 7674737329858134196246) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 8926396494) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 1144030862041055310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 7231916387398939181068) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249050849) (lf 7674728328156437577760) (lf 17249050849) (lf 17249050849))) (node (node (lf 12819112079) (lf 1144009971319865390) (lf 12819112079) (lf 12819112079)) (node (lf 97926681079912863791333380) (lf 1022413881966198798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 8560117990604973473806) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309881) (lf 1153049059096592422) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598033) (lf 3391869) (lf 17181474884) (lf 598033)) (node (lf 15637749927) (lf 117659958689846) (lf 15637749927) (lf 15637749927)) (node (lf 52232104501263) (lf 936839988602601510) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 7010456384819777716246) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 14228168788) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 17046683726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 2097251) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577667257) (lf 7674584209669826576410) (lf 16577667257) (lf 16577667257))) (node (node (lf 12416393365) (lf 1008923973335646294) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 963886876006727764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451407) (lf 7674728317161321299980) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 7674593222366639472676) (lf 3244301) (lf 3244301))) (node (node (lf 999903581619568782) (lf 981880382318821422) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1630279) (lf 1022418280415428628) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1153035863346249742) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391821) (lf 7674737344151785357360) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1384601) (lf 963865986829303854) (lf 8560262142076933308496) (lf 1384601)) (node (lf 11745452195) (lf 8486529194683838267446) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192777) (lf 1022420481854636088) (lf 62128917192777) (lf 62128917192777)) (node (lf 974965) (lf 7674584207470803320854) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 15436144742) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 14630649946) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 7231790286609372577804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 6936714450018637217824) (lf 2056411) (lf 2056411))) (node (node (lf 14698111123) (lf 1135026961791287386) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 9371954915616207143002) (lf 16980091067) (lf 16980091067)) (node (lf 53332689952801) (lf 81373390077966) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 7674728330355460833316) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 9298167915131978907694) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 1022425977131155478) (lf 7047028807) (lf 7047028807)) (node (lf 15638241449) (lf 6051252713483388846100) (lf 15638241449) (lf 15638241449)) (node (lf 3211609) (lf 7674728341350577111096) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 7969930289725995352120) (lf 90119)) (node (lf 8338730055520019054755) (lf 1035927976698888244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 1044959918186889238) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 7231844334202947633172) (lf 892971) (lf 892971))) (node (node (lf 1006739467) (lf 425991) (lf 1153043564356943952) (lf 1006739467)) (node (lf 12685025451) (lf 116560715481146) (lf 12685025451) (lf 12685025451)) (node (lf 123159329734856) (lf 1022431476971077688) (lf 123159329734856) (lf 123159329734856)) (node (lf 974931) (lf 91269531746326) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 16912523388) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 15033303136) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 5903633720499123699724) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065756220) (lf 8560027928508030550048) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14698111123) (lf 123154228707424) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705583) (lf 9298194964217533874272) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738332016672) (lf 7674521152677973508110) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162395) (lf 8560226089090658467876) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3424615) (lf 118759872987196) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 16912449588) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 1022424878290599968) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 7674638249566820237332) (lf 1859787) (lf 1859787))) (node (node (lf 1206973497100812292) (lf 100064618463286) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1062946280492531852) (lf 963872582355566650) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14430134467) (lf 140754334236734) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 7305757412386998288406) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 116557158711374) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 1035940071326990412) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 7674566187574735667212) (lf 15101272265) (lf 15101272265)) (node (lf 141304358953151) (lf 7674674284960909033504) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 103364831690900) (lf 138547391594608) (lf 103364831690900) (lf 103364831690900)) (node (lf 13356277955) (lf 1022435872064864268) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 7674593210272011567118) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 7674728331454972461094) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3482023) (lf 17181425726) (lf 188423)) (node (lf 3825541159) (lf 1144034160575987764) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323589) (lf 936838889090973732) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 107762072190996) (lf 16980484301) (lf 16980484301))) (node (node (lf 11745239183) (lf 102263507779642) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155303) (lf 13691125836) (lf 105015240155303) (lf 105015240155303)) (node (lf 972894631594852500) (lf 1022439175163199568) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023607) (lf 8560226081394077073430) (lf 2023607) (lf 2023607))) (node (node (lf 5972893719) (lf 963886877416013908) (lf 5972893719) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 1144031961552699470) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 8560081960708442816524) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3416479) (lf 8560181050895361425440) (lf 3416479) (lf 3416479))) (node (node (lf 14966546583) (lf 117659421818926) (lf 14966546583) (lf 14966546583)) (node (lf 125907840311491) (lf 1022431474152505358) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1153025967741452302) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 1153022671488221232) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187975) (lf 3539325) (lf 8560226107782356140102) (lf 1187975)) (node (lf 15637815465) (lf 12214730806) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644899552838074382) (lf 1044959919260631078) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718383) (lf 6789122477532624715798) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456911) (lf 14630469637) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 139652204838996) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748119) (lf 140753059471464) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753999036632) (lf 1153025968546758682) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1269787) (lf 117656670568534) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 981902374027870294) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 114358605185036) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211535) (lf 8560081973902582349860) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455625232) (lf 1144009971320078382) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127007083520195) (lf 1022431474555158548) (lf 127007083520195) (lf 127007083520195)) (node (lf 1908841) (lf 17181032462) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 8560226095687728234544) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 1153035866164822072) (lf 548875)) (node (lf 10773348921001831055364) (lf 963872580610506804) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270279) (lf 1022418280818081818) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 87970862596116) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 9060335668) (lf 1153043564893814872) (lf 1812062219)) (node (lf 12684976269) (lf 125356808634426) (lf 12684976269) (lf 12684976269)) (node (lf 123159329702032) (lf 1044959920468590648) (lf 123159329702032) (lf 123159329702032)) (node (lf 679987) (lf 7231916392896497319958) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 17046683655) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 15301738596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691792317210438467608) (lf 7969669056758351577100) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224653501) (lf 8560036935707285307424) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805797013) (lf 1144037459580928096) (lf 10805797013) (lf 10805797013)) (node (lf 140200551866551) (lf 1022395190134030348) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345490641) (lf 6125039686479826386958) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211553) (lf 6789194543922755797030) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3178857) (lf 7674728344649111994430) (lf 1597603)) (node (lf 100617059360931) (lf 1008918473160097844) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698504331) (lf 10738229280) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 7010591491709087449108) (lf 1663147) (lf 1663147))) (node (node (lf 1155211) (lf 1008906381015384118) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 9371927876426256826426) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 1022439174357893188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564533) (lf 8191201127926667378710) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777044238889312262) (lf 119855693643854) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 100617327796375) (lf 963882477960216652) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 7231862344203410636812) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 1153022670414479392) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805797015) (lf 1144052852877934716) (lf 10805797015) (lf 10805797015)) (node (lf 14161600707) (lf 140754333827084) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 7010555459613533536270) (lf 811043) (lf 811043)) (node (lf 3260721) (lf 114360350015526) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3424627) (lf 8560181070686570725444) (lf 1237127)) (node (lf 7046766629) (lf 1135032458745249844) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 1022439172210409508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 114359142055956) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 13690830855) (lf 1140973581) (lf 1140973581)) (node (lf 105015105872015) (lf 14362001486) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587207) (lf 140751448006736) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 122055857782806) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825475609) (lf 116557158940756) (lf 3825475609) (lf 3825475609)) (node (lf 12416639145) (lf 123152819290190) (lf 12416639145) (lf 12416639145)) (node (lf 53332690034767) (lf 101164465455116) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 8560226086891635212320) (lf 3211529) (lf 3211529))) (node (node (lf 12819030159) (lf 126455514972206) (lf 12819030159) (lf 12819030159)) (node (lf 125908377215173) (lf 140752723230734) (lf 125908377215173) (lf 125908377215173)) (node (lf 1044961022799544484) (lf 8191237152325639897102) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3293509) (lf 104465416306736) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1187973) (lf 3441023) (lf 1153040265150922822) (lf 1187973)) (node (lf 3959808043) (lf 8486421108292781178934) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434569) (lf 936845486160740400) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 7969714098252183502870) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940557) (lf 15033171973) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 7674485122781442850828) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753059381432) (lf 8560226083593100328986) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1270064576834265106) (lf 1144031962022789206) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227824150620029082) (lf 9298167937122211463254) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070935) (lf 122055186694156) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 8560118002699601379364) (lf 3178773) (lf 3178773))) (node (node (lf 1319065) (lf 963865985285799982) (lf 1319065) (lf 1319065)) (node (lf 8486466154191170060422) (lf 1044959918052671508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 6493929535256949604372) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375445) (lf 17181311024) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 8560289150480558047288) (lf 1138821)) (node (lf 11342749859) (lf 639028) (lf 11342749859) (lf 11342749859)) (node (lf 15638012101) (lf 10335576090) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 6789140490831622602772) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 123154362794036) (lf 1153049062854688862) (lf 13624254603)) (node (lf 15906349233) (lf 139650460008506) (lf 15906349233) (lf 15906349233)) (node (lf 6107603027) (lf 1022431477239513148) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 8560081966206000955414) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 954875280114745420) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 138553901154406) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272279) (lf 1153003977374351372) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 7231916398394055458848) (lf 2089087) (lf 2089087))) (node (node (lf 12684845205) (lf 125353251962980) (lf 12684845205) (lf 12684845205)) (node (lf 12819292335) (lf 1022405085738827788) (lf 12819292335) (lf 12819292335)) (node (lf 123709622460577) (lf 7674566188674247294990) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178789) (lf 1153018272770555942) (lf 3178789) (lf 3178789)))) (node (node (node (lf 303109) (lf 3391851) (lf 7969930293024530235454) (lf 303109)) (node (lf 6715398561535624495238) (lf 138546787237940) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124497688531386436) (lf 140752723378208) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389533805) (lf 1153022669609173012) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 12483338298) (lf 13758505101) (lf 13758505101)) (node (lf 34637904994343) (lf 1144016568390123578) (lf 34637904994343) (lf 34637904994343)) (node (lf 12544308436063486623764) (lf 15235334214) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800663) (lf 7674728322658879438870) (lf 8523800663) (lf 8523800663))) (node (node (lf 14429642899) (lf 125353251864654) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 9298185946023162839116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388194831515674) (lf 7674593209172499939340) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9408965512754617893054) (lf 104464342564896) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805764239) (lf 1026916379263402030) (lf 10805764239) (lf 10805764239)) (node (lf 46734412161093) (lf 1022405085873045518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 1153018271159943182) (lf 1859747) (lf 1859747)) (node (lf 3178809) (lf 122056931524646) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335879) (lf 3187075) (lf 8560226106682844512324) (lf 335879)) (node (lf 11342766245) (lf 112162400469046) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 1022420480646676518) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 127553281785876) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 638983) (lf 2214731789) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 15435874382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 1044959922616074328) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249001689) (lf 6051252716781923729434) (lf 17249001689) (lf 17249001689))) (node (node (lf 12416393367) (lf 981902375437156438) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399019) (lf 138546787516494) (lf 34638710399019) (lf 34638710399019)) (node (lf 69825498701903) (lf 104463000387596) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 17181179936) (lf 3326217) (lf 3326217))) (node (node (lf 855771900466610318) (lf 918829986730311726) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8412670170696942895236) (lf 1022405086275698708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 1153030365788028942) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293511) (lf 7674728336952530599984) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253521) (lf 9060614149) (lf 1153043563685855302) (lf 1253521)) (node (lf 1400995) (lf 963870383332311094) (lf 1400995) (lf 1400995)) (node (lf 62127843418185) (lf 1044959919931719728) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 6493992586751244533782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638256168252850316) (lf 15301910628) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550856883) (lf 123159932829786) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 5903624713299868942348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007675) (lf 6125057710773940551712) (lf 1007675) (lf 1007675))) (node (node (lf 1532059) (lf 1035947770123173978) (lf 1532059) (lf 1532059)) (node (lf 1548349) (lf 1135024762163953750) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 5903624714399380570126) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 7674701308757696561188) (lf 3293461) (lf 3293461))) (node (node (lf 15100813457) (lf 9371927869829187059758) (lf 15100813457) (lf 15100813457)) (node (lf 4899528773) (lf 1022408384944848918) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 82473304375316) (lf 15638257865) (lf 15638257865)) (node (lf 3408215) (lf 7674701319752812838968) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 8191246184813662093372) (lf 1204359)) (node (lf 1368103) (lf 15033172020) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1022408385615937568) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 8560027921910960783380) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 12214902838) (lf 11476885643) (lf 11476885643)) (node (lf 15906152589) (lf 1008908577555464250) (lf 15906152589) (lf 15906152589)) (node (lf 14698586323) (lf 1044959920737026108) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 7969822184643240591382) (lf 1859795) (lf 1859795))) (node (node (lf 10268876947) (lf 1008918475643289676) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957927) (lf 139654889193596) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 6493974566855176880140) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 8560081971703559094304) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12684894349) (lf 126452763590758) (lf 12684894349) (lf 12684894349)) (node (lf 1144019321196298414) (lf 1022420478901846028) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1013431976446263456) (lf 6789140487533087719438) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162407) (lf 1153022670817132582) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3375473) (lf 1153035866567475262) (lf 1351813)) (node (lf 8486322024707295297670) (lf 1135024762163740724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124496039062568972) (lf 1022420480512458788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 7674701299961603538964) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 102263641718842) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637770711055) (lf 119860458373196) (lf 34637770711055) (lf 34637770711055)) (node (lf 117112149942421) (lf 1022435876628267088) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 108861718052886) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 9060614222) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 981902372551442510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 7305703363693911605260) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304291885280) (lf 107762877497376) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 14966595727) (lf 100067235512366) (lf 14966595727) (lf 14966595727)) (node (lf 97926681115941660810297348) (lf 1022418280012775438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 1153022669206519822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 7674674293757002055728) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335897) (lf 3416479) (lf 1153043563551637572) (lf 335897)) (node (lf 11879653541) (lf 119858981978166) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465414) (lf 1022431475763118118) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 7674539171474529533974) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436088337) (lf 14228185172) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 2097379) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248887001) (lf 7010555466210603302938) (lf 17248887001) (lf 17248887001))) (node (node (lf 14563877013) (lf 1026938371710943318) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 9298122900026426048596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418639) (lf 107761535320076) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 6789194542823244169252) (lf 3260685) (lf 3260685))) (node (node (lf 999903581619536014) (lf 1008901980485697582) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 56630687948871) (lf 1022420479438716948) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 118756785979406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457357) (lf 108863462883376) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646745) (lf 100064484048948) (lf 1153040265822011472) (lf 1646745)) (node (lf 12550791339) (lf 9298185933928534933558) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 1022421581366280248) (lf 62128917192721) (lf 62128917192721)) (node (lf 958563) (lf 90170020102166) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 917509) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 138553095848026) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 7674512144379207122956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 7231862355198526914592) (lf 2056379) (lf 2056379))) (node (node (lf 12550627467) (lf 1135026961925505114) (lf 12550627467) (lf 12550627467)) (node (lf 2072765) (lf 8486529214475047567450) (lf 2072765) (lf 2072765)) (node (lf 53332287299617) (lf 8559955861018387841038) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 8560172045895129923620) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 9371954891426951331886) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1022431474689376278) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 6125039689778361270292) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227993) (lf 107764488110136) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p31345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21828fbc157010547d61638238a3e713a427881de8ef7215c3bd51f18a52020a8f7c8291011475e0b091d6909b217c42686908ea71d4c03251ed83ce47868f0877e90fb0ae426b887ca21f144408d87fd0ee321643b84511880214425b8c065014e2dae8ee874e83db1e440f64b5381f604aa5a3cb530a9a153c2a88b4696a7443c5a9855916e12d365b5855316992cfe2aa8557167d47ae58591e995ee443e2ad8aea8eb7443c3ad51e7963e0e1c4e951e58d5e213e42a884f0d211ffe42987fea3c71e343b2c8570ec947864298790a3bf2a541c28a68a3bb21643ad51db862e44728ecc16323af03c404151d588321b9a8e9c75b10b21df25a0c55b0aba2d028e8c7990e9d1d4e3a9811b107a1dd288dc51100ca446c400499d809a0b724cdc99b133a020a8e7c0e9010547360b28082a39742a435486050e051c5637c8714a39312941d783eaa36b1bf42a285430c4646d28e3d1ab0a8e18c425684ab04f6471613b8030a3870ebc1d384c2a38305dc857c37b215d46fe17f82fd22c946f637d86c90cc61cca40ac6f7070a2052868c58521a2200a138c27104191c4637c87108ff321543fc51bb893e150241bc65308da185441b845e8fd7205c3f5505fa0be16f47c648358ca2156c35b8834a26703d404147c58f921f12414c847105144be30a91330f8521a637b8385225d1c6e43487bf0de61c6c344835ca373435442d51b78ce60b7c16a51b58d2e1cda8d9c61b0c2e0e6c84d51b18932153429851af90be20423f1c86b0fc544ee2d5913aa35b1ad432b8718a357189c34f8546a3530f7c2eb51a7882e020a8d2c429093e151a8b4c6ff21460dcc85282fd05fe45a28d1c78d0f0f215c3c351a18f26467e88d8064a1471bfc3178283050a428a8cec7910f73214c3dc4837906e217c3f247bd901a1ef2098c1310105466e3288718907320e430a51998d961cc28b3c6ff0d460bf417f91670a91465e37f81830a8a150c31786a306e91d1e3a3885ca32b11b433b514f8dea108c31f914ea3270f44225518382ee460a8c8c49d09f1463e35184c4a317192c8c5518d84f20dec8c5c0b90551462643588028e3f1bcc38f5187902216128c2c65d0e3d205635c871c8e931d2440a51838dfe0bdc1c6836ea30312842518030a2ff1bfc1ca873689fb1b4c09d833e89ef13f434b84f6a2fb197c37986b907121c6a8bdc6f30e0645e68a086f30d6a195c38d45db8b56176a386c63f0d521c328bbc3990e6545d612e82570b9942b62d985b7047120d685687188e971d2c41a8614a2e7185442d886b1069202e3a4880aa2e3148404151518dfe45428b7c63f22db1574379916b0e06216c3a5880310d242fa8b5c55d084a1974379867d0d021c642468530900b217c4025169885e459e2168030a2cb10ac2138030891b123440251638bd217628b0d13d10dd457e2da85b70061457635b855f0e31456e43187df908e1f7a8acc70f0c61455e339915590ba217c420515388461bcc8a7515186fa1c528a7c86d0e8e2014434874b10b61c0c3408530a29b19448a5c6f30e35452613f82d8a28f16c432290f0a28b1b4c09d8338a28702e41535141a24621a289fc6a309fd44f642a8826a15742ac30a513b87be176a89cc2ab226f03b417651358c2a2024899c847107144c605c82aaa25f0bd41ae512d8c0e184c33b82b508c944ae25286d30ade04ec27f47198de61c62894c531087a449e401886b0fb54496401912390d6216a3d4c8470f5144860818124a23f014411b866521cd44761a580650f76446e41e8752a2330e9c1f65117807e095c0ff821c864b0c941a9511580a209641638236a227052407e811903d244463b8910f90b21e3a0b8c4a50a8505be0b8800b02dd443606b81e4a217042408386a4a13f1b4484f5109881a122a883c6990d4613d2882c4e309d61a92881d1031e26095478f510384a2094c7965101822612ec29e84aea1ff00f40ae80828bbb16cc2ee8630a1ef014c87b50fd8b6216d41ea50fb84b2095c15250f5a1ea3d041ff8f4ea1f3190c2ff4f3b9e763d1c1fb8f409e770ff42018f3aa1ef0eb41f550f5880e100c79e50f3a13a0fc4205840d089543c637f82790c6143be028825b010543b612883469c0b06540cc8e04a1d709d432584290c6143a62d986fb0d921a923ccc8590f31439e12b805103fe08ea872c2c721c7014412c823c8003003c003800100ca0f843a687d390ae1f4a870c4830105437e0f9856b0b411c2e3a5885b0e15437620d8082a1b701dc29550d98fc218543a4883a8317125428184dc830f061c0c58030a1af129437e8549085a0fb286ac86b0f7d0d8e37982f50d720d8c85a871aa1a742ec2c050d190d6203a246c74710d9121e243807b0919433e2358421087942868508548a19b04ec27c50cb83b60b2c0ec50c98a061602863c5b10b9543163bf88530ed1430e36986a4a1831bf42148546a17f1bcc32e84250e321a1c29850bd882a1b9a85dd0a7101d42e62d883d10ba142de379871d0e3e19f43008704a16b21b43e0c85f0f8142ce179835ca1631bcc40188050e961d1c42d886d0e06180438c50af84f20dc2856c61510da42ae42f8836a1531bd424b8530a14f21ac43450a58a8e1a8c1b950a38a8e428625584ad0061427e2d98665046a179284ec3ad07e5426e3668736a133154c21083df08bd) (ReplayFast.packedGroup 6 0x49fe38291b906bd49f633186c9081e10742ef527b876a49e624e84c2a4ef0f54261527582ba0d4a939c8050a6149c63549248a4df0eec3e380648b9717ec2e543cd8c860f34863469190161a42936c2690bfd49ae13c8372a4d309941a944dd89ba1fe440347a78f4e1d3a933c27f06d945de31e9176a4cb3ad426b9040a4c744943825261893e497e1e884c2a4bb20143a390d6a4b70ee428184950d5a12d292cc12d24af1dec3a2525587a2127428984c2a327190c8c952538cce49463608730a49f108c41d524d8b7e492e25a87f51041492631f8702a45f190c1e890c690d711ac43552258c821c42911c63f23ae481e8928702a40b1fa440451fb8e9216028fac6470e21475e24c91cb884614c28e3c2670bfd46c62128530a35312942a05177877216fa3f3c7e70ff213728a9c3a707dd44c60a7911c8e831d043a250a9884642a2896c033240944a637e91c6906b1bcc41a4837884220da891c6612259440637a9128a1e716c491750d78de2472a850c6fd2141172e2d885caa17f1aec8d450b38c6e454a852c05321e5426602990d69c0b1bfc8524b538aba42fa1b1c38506c521ae32c909890bf1b4c91148598dfa489242bc6fb22ed215637f920690a71bdc8594851808e2d4a425c5ab23f5211e02891f4908b09948eb483d8de6448a138c03704e120ee37a91b0864b055c19248398c9644c2419c1911c09208e2719100903709841a945bf8b5216fa08cc0350231175e2d585d6842700dc109420f806e083a108c0370421083601b820c877b00e41de43bb80720eea1dfc039077d02ae01980aa814f00cc05340a9806602a2056c033015904b6023812c8257011c095412f808e04ba094c047025102f602280bc8183011406040bf808a02fa061c045018508960248224844f012411342238092088a08ec03502390f0601c83c0842b00dc10a411b806a046a1f1c04b07c50f9602583e487c3012c1f0471d8de61c722ecc5ab0bb11f7642f87dc8fe3217c3f8481790be206a3aac86b0ea91f564358822802b20f400a47cd907a1f323d2c83d0f491e6e41e879a8ebf20f43af47af907a1eba3b5c83d0ed51f2e41e87d48f93214c3e547a390a61e8a3bfc8530efd1dce42987728f6b1f243da47f5902e1fd23f0c8170fc120764238838901b211c42247b390aa1eca3f9c8550fe51f4642a881c8f8f1f1c3e847ed8f8e1fb23ecc7c70fb11ec640688328f4f20343d8479f901a1e9a3cec80d0f391d0e42c87428f1321643c4474190ae1d023abc8570f3d1a4642886908eab212c348461590761852032c75700c91d3e3aa80648e9b1d3c03247458e9a019200ac74500291d0e3a18014a2c7193c2d59162a30b1bcc8c2435d8dee0d721afc6f706bd0d8637b83608e071bc438147098de21c22390c6f30e4114d637a85348a731bd429c45318dea14c2299c6f50a6514de37a85368b8316a42e045c38b52170a2e2c5a90b8948e60299238a45316d4914518d8c9646328e4c053239142be37f90aea3831bfc8e051998df6466288fc257223d45d62d89174a24300f4890511980a644628aec65d22b905c637e8170846f014411b423980a208e211dc051047508fe028823e87df014c1f743f380a60fca1f6c05307d90fae02983ea87e3014c1f8509d80a6427239ac6fb0e691cce37d87328e631bec39847378df61cda84dc6fb213508f6028823c8a8b1bf42a245438dfa150a1bac6ff06e9152637e85488a831bf42a045478dfa151a8ddc6fd23751c4e37c8712840f16dc10343b38b6a0eca065c04d019517962d985e4827b013c09e4125807a04922e6c5b10b99173e2d885ce8bc716cc2f145e18b6617822efc5b30bbd087601f821c87ab01041ea43d380820f4a1ecc04107b10f5e02083d687b701041ed436d8dfe0db21b7c6ff06dd0dc637f837086e71bfc1b945d18b621742919c6f12465469637e91a4a43f00fc90f51ab8dfa46aa856c051215943f602090fc8e831d0400a524781ba03847935245828a447204ec09d0c61490e3528115248112a625384a9006149063149240a21f053401c910ea483189c051915ea47f0cdc0e9833aa47b00b40128430a4770ec42188025095d48e61d683eca46f1a543735235809a014416b52338dea1bdc55652318b6217343748261244d48be2db8629043a0a9a5c5c5a90b562e2a916c42108d61192911c5692199371e6e382b91f4942f61a892228b9742f42e5522b8d8a14543754f059e7e16f47825229881e10541d951f18a4e47c2913c6e70dd205941a95225893e1a92911c34f0105488658b83df15e5487e0358021043948760278051067d46be29186e68e171bc4385485da35e217238dc6f10e35486e0a5911ca42f00f40209216a4331a9c31d87058de21c1290bc51f0995485621290a88e0f1bc438350b384de42ca909c431050e18c2891c4990ab614ca38dc70522461c6a3f4c8470fd11efe2ad87188e171c2c3df51798de245e4382510f8966443a908c4e50d49483e3178452a41b0c04352520b8dee09bc1c1835ca413090c6334b6b96d60192903c2c505960dd2902c06516d602b2901c49f0991200e401886b101e1602413c82710aa1f9a900c2f7066d47fe28a84f4903f211c40f51fd8a3e131a8fdc6570bad1d46429875100c91e563f681e70f8e1e528e8c06523a208328fcc81d10aa)) (q (ReplayFast.packedGroup 6 0x1ec43a754218b6616d427483eea83f47740535411807a5042a0ecc5117de0c1c64747c780ca1f1c1e05395882603bc9ca4c81987a16f4640541b8f4e0b92a0cc1650106099413082a6a82f03bc24451d58d2a4752a0ac2610439301665c8cd509ae3012a09c26906a55046082809322bd503e2d885b3281b01fc03e85fea817106ca04c0f5091d501e1028300a80b445ca01c645218d50061d383d6a7ff097437753fd84b608ea890c15522414fee35586a7136d4fe610e911704c617829fbc5d104c6431a9fac47908e2275a9f9c64b05554fc607680f5089d4fbe36c86a4a7db013c02681e0a7d710a42a253e9831a42841ba51678d46459a850c62f05060a1485053e7893214e294ac4970aba4a529f2c6b922954f8e015821ca5c71adc24c90b0a3af4b8c8eb53e1a5161c629efc49927b542fe2d590be8a7b1a8c29e90a306e94f768928536a7b71c0c89291b0a7b3200c8d853d78ada1cda9eac40d07e14f4e431880d0ce1459e2a4842f22cd1efe35b87be83db1d440f653d18d8e4c1a9e7c64505514f362f38670a60f1bfc98353cba14e46b29e4c56102e11eb606c82e5014e47743d653c78d9e177a3f0c7e110414f162b18730a787105c1ed53c18bea1bb29dfc3df22ba157c43887e908bd4ef68d893bb9016219438453b98ca218e423c8670a76f179c16f8672a76b07fc11b4817902e21029d9d0a722954ec6321844b08a6431c07785fd0bf6020a9d7c5e90b7d4eb635583790e094eae23c8580905b0f4426447b58d521c0a18dc82d0f6a0c6a9d4c39b02794e9e36d86a4841b0c1c106410f827a0436087810d0d494e963ec876ca7474e443a252e98c2e188c2274455a5d217fa226c4550c3a11323cac0df0f2a12029d0c2f906a54e7e17e828306e54e7608c939b868e4e663de87768ef30fdc1d1811b0ef20eea112c5d504494e5e32285cca72b1124244539381be07b29c8c77b02514e3e06b8033008e03ec3a9538d8c3e18bc22847858fb21e129c5c6630e6d4e261dd87c70ec5475620d91d4a70f3f8c22e8db6a70b03d4248538381de123a989c07d26254e06094801104454dfe176826504ce1bba9bec26505d94dee24f81790a854de620883f0a37710a48dd53778d2e131297ec6170c4611424f5c64b25f91de63e3877893b7276c2a6855313b9276e4f5854f13b54dd6040937380f2123a9b8c2ed26df097c15551578c6e455a9b6c3fd0ea14dae07a848f227f020417644fd8da604ec89f84fca6d31b4433282350bc14d9e30e862f05494d963248714867b093401b8047028a467a19ac33d0d320cd29b1c14d01f6135c09653618f7a0d229afc4bb0d49252e493855d12954d76027804d03bd4d6e2e383d682230444352535981f6046a3cec7770f7a0d323b0c2030439018e030805d00c608343ce87770ec24d5e08c800b014d4d5632185cca6a703f408d53518efa4d3e3b8811aa69b002c054534b81f6046c3b7877b10a11d5e11387570f2d4d263ce8776a68f1d5c1135345862e07f41135341810e4d023b3d1dd0ecd4d0e3228631051a173298dc119263604aa9a0c0bf0ece4774054533f8d421a5419d533da29642d685a835ca677097c10e5157a2ae1c0a99cc6c7066d4cde3b4877f0255469e02091a6a66b129427c53338c02452a998d1f90b7d1a26344835ca65f03fc094532d81a6034478d532b811e02fa994c0df01aa364270cc035007200dc70c5327996a31842ea8cd68be71d3c3d885f2a64b045401851538816454a991c1fd04194c8685d8584a63f09e41b8531d892a12da98dc7710ef90c363d9830ca6330c1c69053178fc61f6a985c24f233d4c2617b838f26124c2a1b7c36f06e21a643128732a5eb18f497a53158ebe1dd2989c07705d94c46211843ea61f08d419f45318d0e182c298530d90e6219438f871d0c0219f43814a9d954211ac54e530b8d9a0e3c39953098c4a0dd2983c2f70d494c161bc8852a6071aa438348578d9a199c42b530185f208e297fc27505b14bf613a8630a5f7035c05652f98d824bde28f86e6a5eb0ee42e252f384be0bb2978c70322821c72977c6cf0d491fde30785308fe31fc43fb52ed8d821cd2975c09100614ba636185e4a5cf1aac92452e585e21aac96f52e38c7e498a970c6cf0bc14b7e2d586bd109d4b763018702a5b71d5442d52d981be46868d081e4a5af1d443b452d58c5e0aa2969c25b04794b463048718a59f127426252cd89ae41c2965c3c5098549ae1bd926aa5930a7431852c78ee21d32962c6450ba14b0e32183d6a5831aa49249125215145a60c19168a57f10a494e52bd8c920dfc38a52bb892a12d295cc27906d94ade35485030e0e21742c152b58c9602e422a52b3901621cc38e52b190da1d1c38152af8c761a9c38152ad8172114a955c283050a4602954c49725294a9e2148540a51f1b0c94752a58d521adc281929b0b054a8e2fa922ea5430eac1e9529f8d92198c398529d8c9602e422850b1a16214c4302860b0e06450438c52958d524974858853110da4a5294dc811101e1d1c85392998e06180438c5297a14e14c494ac60b0e314a4e2f386e6a523179c1ee85dea51f17d42ef85e30c2e1994943d175250e08da946c49f09854a2e8a08704a51319942ef47f58fea2192943c1ff0b994a161bc927ea5070e9c1f55281a49211ac8fdd1fb10c9) (ReplayFast.packedGroup 6 0x192c22950e1890a4382a98c6a30a8154be13c82a4a88b1bdca2251b78cca4da411a85e7236d54b684f94df26d14cee32593f326760aa2945d28b2295548e9d691b9260946fe31b91be830318dc0c047fd829a1ff29a9c3f726a552661249498a8f301aca3c548b8292522a9dec54f27794e760a5939ca68716c49a148378c7220da880c42322014aee35492ba8f9b0fec3e6538f82864e3a9dfc65d277d43ce30c90f2a22700d488953e58ca24f92a8dc14b2a35526e0a5949aa9df0354a7754a781aa529aa57c0d5295d52760a3949ca94b0354a5254678486519aa43c0e7290d53fe0a4811aa683033c9a0422584920892106c24d04194be639d92f8a96b1b24a9143bb84c60eeaa39c42b29fd50fe2cb94b4a647090c99154018c3251ca996c15d024942fe32c90bea6530354996485181c24ca2425c14110a1211e35a884a9047096442347ab8756208a173c0d305ce50fc3d553b584ae4ed29c5c0451bcd4ac6205940098ef038c63b51c58d924e2a88fc1ff223d44662059118a37f4ac49f25129a2ca46fc0bd837283034a2c9f2417d817216c4214912908a618c40be8181078e4712a95c7c510ce1c1a0f7c1f103de020aa94c55d0a69549e13a82d4aa4b1234390533d8c02181c99e55238ae64e2a8e6c265239944561919114a6ab0f4c9aa83d6897f12fc3525521849216f40fe820e8137039c065809b0139547e36185de8183003c060551d8a2e13da1ddc5c70439002601c87c90ea200241dd475b8eb64432a8dc3070239546630b862505491ebe3d78792aa2f057c0b181aca1bb03a406540a184ce437204fc0a1013e18c2a8ac63f084610daa89c667073a1cca878d26b21e254460bf950f82f6457aa86c421086d542e8aa8676aa1316d42d9869f0d2a13d4a83c40d07d90b6e3b2877b017e002c09442d385b6189416955058c821c52961d2c308a1540e431881f0b89499e17b9266a7d316d42d883d6a75f18d49d750bba33642ec2c3453d8d4614f49f455018c6e4eb2a7fc0b304f6028a1b1c26f06c546a62b791a8a9fb15c439a535181f64d42a7dc1b3038215129acc14126b153e68cf88010a1d044e2de8a208223044c08854f7810e53da85cc643217153de06780a8a9eb0a3431854f380720ffc8cf54f1881e020aa77c08f294d53b60a194b6a9d71b7488554e988064682a73c6d702194d8e20c9362855b0c1c1a642a38546187c156536382c603cc00c412d825a4d3e3c283e48f9b12cc1d193630f9a0efa3fec50d269e1ff2a72c41707ad538e20883eea9c3500c10e54df88220faaa1dd43b03c95376a628118a9b70e9c20583d2a9b3105429554a381b6528aa6bc089015153560a48326a9a709a404154d1893e151aa67c14504aa04a41a594698f7a1e0a9a8c14126a251a2a66c3292997096c1a954c9810e033c05f54c783ca46768ce834aa98b1dc43c781e4a98703448d054c1881e0faa193c0fb29150c76193831d0d4952fe3668734a97b127c2a142c589b60b129b6c04b26d9006600c801f010552ee1018300a733052c18290ed27320472a5cc07700f20c741a954b7808e4682a5ac419296703cc24454b187520f529a9c04b074649ba04bc14926a5025604a80970c6152be22d80bea95b037c06a8d92a6b7105c9ad54ab857e02f2a54c79103c9529e22c80be8ea700d43a954a5810e528e21a80a8a94310642ca8490a93f0e6c1ce8236a93b135c095549b81fa0c1c08c4cb1848e32c29b0d3610e9d526602483fd0baa1d3ca4bc79f044d5256017821ca3db050c07f91ed0251524e1f883f300f6524601480caa1b701ec86d548f848607f4108548d84d209842e6534b893a145426342c582824d2a04dc09b058a032aa45c1e72222046aa44c40b2505437607a90dca90f0b2411c9485804e032aa41c08f017943ee87d8847067208eaa40cb030bd22c12a3fc09922bd51ce3149472a8fb013c028933ea7b3125c9ec547b8146039c06482eca3b7053c8ed5479809a019c16e82eca8ef013c085945382ea457a61ed453187a31f41848bdca8eb03445e354738556516c15454718cde30aaa37cbd7029a30b2a36d0fb047528d62ea8a34a8d70504a34c0fb0251514634a86a1037a06dc19f4cb186260d1a655ccab19620ffc6645209a8a24824628546786124c8aa32c15102922fa2a31c03f00760aaaa30c7bb0699517e06b945d8112029aa2dc5b10b6e4ceaa2cc0e101a62f1aa2bc1bf05b951561848a38a8a7514c5ef830317b1514e1828307187d51461278249187532ae20384031955513e0fe91d0a89b51343a64ba581ae037c5d253578ea21d343ae877126ad51363b8811c97c300d401c8be0a897039c16582ec98ef02440654c5398a631dc1228c6698a7094c1248c52a843103ca104cd599aa32fc2bd8cc699ab15fc2be8cd4a8931e040954bd397c6135c5e9544781fa443aa22c81d0f860d82a21ccc30cde31d2a20ca1914420ee450a543f8eca02f2a1ec75b03cd50ee9c8878c981f16c42db94149817303c605830717a9309e2de8c26a873050c09547cd8f9a1e02a1bc04b008e2ff2a1ac6950d3e16cc2da83ed09f550ce34a86a10b6616dc11d823907320ce2a18cc31285f330c2bf8cd2a85b16c42db8263043950ae13182a6a49b18f41dc924ca85311e41dc8caaa84f309c2598c2ca84b153424c8532a847))) (q (q (ReplayFast.packedGroup 6 0x154497152f58d5a4bd239ac6cb0e694cd62b09334aa1f18a4a8751778d5a45da59bc637166d08ce17c8232a82b080ca0a4e0586fa060cb238e04a74701249d1565f83e615a4b16512f84de44bc905565d8ad6494a244c4190911596e3248710ab7f1b24adf46038c064eb2b29c07f2ca555569da9554acb311f48d056578c8256e20bed56b0dfa05f286cc42121b15956235950caca701dc245565190221602b27d1b92415593632984710ce1592e12987aca4170bd4905531b81f64c6ab24c26f06b9465631c9194ac8f187438a564582f2151ab21c3a707a9515e0e09456ac8311c433b563f88f218e433b563d8ca219c2b1dc0d723411ebe3d781e4a41f483c8c556398aa24bc28b8c4c9098a0f3c8b855ab8c7e56aab1bc62308a558d637b865f04de2072592c47108f22c92b19c0dd2341575620a84c8a67b4cf42ae95d4ac630ed4264562f893a144c27b84f90d9e4464263562d8a261682b15c5512395584624e85132c2158a62b294bcac4f2b4c2a88ad0abef157c574533d8cba1574390486985ea0e1499e870510d257dab12c27505ad588e36786650bc158860829552ac3f44840ec43638cbe0d8ab0ec17501920772b0dc0b102ea06a2b0cc0b1085611429e7c279279d584636784f882ab055409e55f7a67a4a2a426c497109921a642d860d21aa21a2977c5b325dd4f1e33293c6803f007cb0853b38e160d72426c84d0c0618249d9870282fb57dc0be41818ca206021ddc2770775585eaa885e4ac27185cb0956158c6e1c0ab09d2fd08a6104c247561180d20492b07c26521fd5836027804d03ad0c36020803b08a505a61868860802b05a40b58014a5df129497741eb884219c4948845e802b00540f547f790c2216c42791890fed07ae3c981e983d201640f5560ba49245048ae53b784fa4edab04c651237d581e13795a8ac0b10a48d4533384ba08f2426c6f1109a213c43688612665435e43090d6ac0712343df56018ca21efaaffc2f3061d56a633084210e95478621295a8825f478409755fd8c4a0aa2999d3330e0557ee63b81dcabf30f1c1d955878b56561aafbc625231557d617995f384de0d82429c37910a54b6e17992db275957c631a881ca90f0964a4355ef8da6129409d856f09f157b610186a4ab070be4ac155ebabd64f5aaf2c1792bc957ae0bc86232bc557a60c695e4abcf1b2c35255e58ade05c2ad3c39b2b4d578e252856d0a914f5e36593d6abc31a6439b55df8c7e548aaeec18d2a81576e2ae9214abb3156c95452b38ab64acc41e55d78cbe452a9d9d3b310b5575624691b0aa57077c0ed80990195214ea958852aba7104427b55d189f213dc25383ecab9f31dc0ec55cd8ae2571a89fc07b227d43ae37d866721d51cd62b98734a147060c85155cb87361b3439955638ae20e540c69562ab9315c4abd55c78736426aae2c39b0ae6426aae1c1d70e5a076292bd25702555706ab78452ab7f198c2ef55bd882a0f6a86cd0d92a19563636586672b19204e4068812ab7715cc39b558d8ae65632adcc041007e1742adbc395238156d62a79214ab67199cac6c39d0e6d55e62b285430d2e1a8c0f995b5072e4fb4ac68336aa1f1a5417b838d2a86062490e950e8c23435430855778c4e1a92a7cc40929f14f260c69578876f0edc9e4553d872e46da8b1c6bb22c5031e0bc85650a861a8c0f995b526ba07740ed9539224206940d38c77053654f406353c988ee10da346c6a90de21254abb46118c221a341ae53358a2e1b1499a40c78aca54e40bc81f300564f249f581dd03b6031cad9813d0b3e01fc24553b784624eda3d8c7b10be10ef62de83bcab6b00ec01e81a4ab6714a428b813cab63101c3a855af87220dc2ad6c6990dd956ae210881c844f1e8c11355a98cc22072ad3c1792369569602880530bc91e9631782a68447088c3d28780ab470decace55a1884610f2acfc37b22d156760c19564ab3700e40198440ab3302fc8f1d1e303cd565e88881e6ab2b00d401c84b88fab1f5433955938ca619caabbc5ab2aed564617c953ca41b00b4017920cab1f11b4a86555f8d5a18e4aaf9176ab1b08bca9c558b872e4c3a098c1dd03b6031c098558982f215942a155878cb21d2aac2c5690276076aac1c2fb006155fe329957eab030f5c226557f88da19c240bc8170ce155f62b2957b82f24faaabcc56527d555de35d884eaaeb198c36485e0a7271d449c955738ac654daab8c0af035155be30e862f055555b61da844caad700fc01d82a2aad3199c1cc909a966f18e431a8b36887f108421f5567875210c28cac65323290e4e1c9827f06e155962a185450d4618bc1b9556386ea189431787370d2e1522ab0c497084614daaafc8170ce5557630b86230895556e20a83d6aab317d4933c6c30bc10e2e1c59266aaaf0ea41e955558b9a173c20583a70c860f4aaa9c15f0249554602983e90061553e12d8238aa9b188c2a4554b88d211323eac7d5107d4c3e368930e9707125c29b4b75876212ba5aacb8316ea15645aa5549a2ea08e2aa3c44d08a201048b2554582ee550e17b838d06e9550613f839106e949ce3df84990ab649cc43653b78cca0b549db85e0aa7f02e40f981a8aa7b09f41178206aa7718ec35385c0aa731594a9bd537030e150c2a284ad085e00c2119c233040d54de255842d0a8154d621480b92a67) (ReplayFast.packedGroup 6 0x1a7c30c91c70836105c20e92bd0896130c5aa4187830e46aa657c41527d12d962d885b3162617a458c4b61832e04840d0924096ab2c4c58f8add15965a945734b3dadba2c7434a86270d3e16c430c92bd0dd21bb4b77873f0a4e16542c6851f0a824fa4225947d05be2cf46718c4f195e16f45894b3d8b6216cc5aa864f167a2c4c56585e92abd2cf65b08b3d0ab22d92a3ec6190d421a7cb6e947d0c5216dc2da82a5054e00ec0d080af033200c409a8114adbb1a5435085b1222e0cec09a803f28fa457c057803f28fa16c434a86a1222e0cec19b96dd2de3073c92056ef8d2a5bb637486ed0a2e1cfab6ec6a10d2a5b72b75c1752481510ea218cdaa8e330d4a388c20add3188431386a10c3243c2b73cc4d0b7a32b2b38c6270d3e16c430c85b50826105422884c507b153fe00594feabd31bac20e91c6a8ff042ca3f55dd8dd6575e20e85fe9ee70c141838f72aac7106424753c9829207920c4c2850312550a9dfc423084a2ae28e7c419239d4bbe31b916ca0e3145c2b4859f20e203a40ef5125a24a4c0a953cf57210a15f484951679eae42342bf90849c0b05dc70250c38c8a17d42e650718ad254aa702c38d05ee09e41ba4b8d8a2a1b9a5bbd58321852d768408de308b241c25abcddd08ba41a259dd08720ee11646f444a5894a4a9a597c54f08d62adeb2889ef900a1d1c4d6d1cb0d024922319c421277d174e33186c92b490df6534838313a50dae1b585550ab62de21b5cb6d0aa22d9a0c1d563156e0dacaf485d303062ddc2af8b5683070df40c1854b2ac9174e5c689ad1356381229ec04f00a613fa1b5d563163a2adc2a591972ac62adc1b58391071a0e0429e885b214e57a42e98a7722fa27ba2e9c6b70abe575c4f1453d8ba6157caf4853c8ba74f2459492712ce22cea29ed3c9165e49c4b388b5c86d70dac0c6854b162a174c4c389890a79174e0c6854b0aae24fc49e853da2ce14f45a7855f2bd22db229ec5550aae2d0c37e92ee86d706342a585430ba61a8c252849f2bba19a429e863306d61aa459d855f16b918ce4b4855f127d14f64b3855f12790dae2a5818d2aca0ddc252869f0cae1ad437e853d06d60e0494586330c7e18c42148b290abe2cba55bd563156e2a842af95e5154d558eb739562a50f556432285f5250d55562fa9554adcf0e5454955639526152c8cb554d831a558c34c86a32a995b963638858adc7134c26b8ed491bb237446f8082ab33021cacc56e188b64d02a78c05329e10c36317861f061941ee2bb855308d6121c83d53d7abc6188c9eb51ef88d64212813c425107647bc89d45dba03638ec25990268183053c0f6406580ca1d443ec876901820f8a18dc31b0bb55b7e32f867cadbb0cdc0e2833aadb71094b35920508cd55de20683eea7670bcc35593b2a2771aec89d45498dfa55dc2a447218d6a1c82b6cc143234157c62d495f0ad87039c17646118dee1c14431885b0c225af28b9c5a90c7645cc90c470b8e160d82220c5c50fa2218490c44398882181421c50b58c7e568238dd6c310b519f638d867d0d0642d233ed14b0cfa1c6a9f2c38527c95b5e31b87048c7b18f43538704875b17942f083ad29bd5b5631b9522ada70bf41418374ada30f1c229513b8cb244eab67c4990ab61adc8585529884a54a2b66c25d06695b2e04980308d1f1a3c340860d0c024eca5a6cb471699555636486632b7e55542f056c983fe5522b50c54d0aa62d2a86cc5a921b11d5e0fe875726454e060249380ac0f2bcca5a8b16aa9b553439b51438c96450a850c81d2d410dae1b590a09ea73d5c3968f52a3f31bdcb035177a3f245daaf7c62f08954266af7912b081e4262b63c38707122952b62c37724314aee1dc92710fea4aea8fcd1f924e15b0e853917ca52f462494b448dab6a1234a9256c1a2821c7a98ec50326391a2638f871d0c1a1a22b5fc5712b655af613791e0ad774abc43087f310c61f7c24b83b9258254542bc84b4ad73498c90a50d9877218f486c56b5892a5ad2b5bc55d23095ad628184b4a1b311ac86c56b38f361eeab52c63507725a9493855d98d6e5762b58c6510e3d5abe24b93daad5b17a485f56ab88e21ed442e90c8ad5317a482b56a781ea122ab52d15b2b1d5a8e8bb91f90e095a8643192aea9bb0524a6e48698d7221a2b4fc6370f695a7620c9408aa4b19742ae8718907b156ca92883cad271094b49569b8ca619544f356998a3e1baab15c40f07dd481e36286ec8d0f18fc343867d240e472a986d14f261a1c7440586872c554c5698a9358ad2f048c265569588b23b22a69c41b29a55a4e32e9272ad2311ac2a990c8ad1f11ac2a984330aee12c428190892102436c244568d8aaa5a2e35b919aad1305e486051a582f24692b43c4710c6e160442e8702a97f0e6ca5f56858ab2488ab41c49f2b114aa62a892a8ad031c7c92e886cacff144c24e885eacfb127428a84f8acf71a04381544f8d821cda9c0c243289d1e8e3bf87a3270159e604380bcacef1054020804d01ce4732b3ac1fd293159ce1bd827eace30634b1455af82ee5502851c221163138168518e0484ff09fc0bb95aeacdf192c13c837b107202e41e882192252114ab36c17724d559ae24c8559236159a6a9d91f9255d599e20084052a29599640693ccacc715648eb566181f61d4ab23c37914510ef620183bca5c7)) (q (ReplayFast.packedGroup 6 0x5ba426256eb82824c6ab74c41301e65ace2cb848ea3d3155c8f44b97995a11240ce94008a1b16cc88c8c2908b211746158c330b6216d420983d5086611245cb94f70eba1dcc9f484b10a1a2f5c0d29359038e2fca286c7ff0892104c9f484b100825a8c61683fb2d662fcc26b81470a195ace09080bb009e5bac8af545382e6514aaafccad2abe5aca173c19b05cd5aceb598cc2ad971a7c26256b38b6216d420983d508664d04b59566182825982b59c449175157a62d885b3238d4ff619493fcaabf30c4aaf8cacaaef334c26b8c02aabf02ec23482e70c4e066c94e95118d3e16c42da83d907aa105426242e78c4e16c430c85b508a20f641ea806d2ce2048417355078eca53ba8bcc63b0d4e45e2a36c5b3223150ee2c98ccca83b0c54a6744498b6216d42098448a64b040434a869f0b66446427f8b47167f2cfc8f44cb9998e116465c4c05980a4c9426984d517f94c9665a84db18014bae027810b18f949fe22d845d19651d9e3b380a6a46b1a5434f90f1809e014c27d50e581fe04aa673c04d25d5324e0a180ff28753206081915e84e701341394c7f8b6616d4abb4c7d8b6e16d401d96ca98d7096416490ac855b1e443dc814b049a0ab262cc25326d9309604380a698230c2408c4b65819e59e259ec5b30b6a541a4cec04904921d3244ec00d014d0b6616e83a505b11ebe0a7868f81ba1ebc17245a78c521864b7442e7807a339a105c03d2dfd04062d3810107022cf4310862913aa0b9c1058345809a014416e42e78c4218a42d990e728b60b52105d2bd21e20d140808b3d0c5218642d985b70d1e0c4c105946d18ad082e51485b11626557c54b85a702020e044ea96f9167a188431486190b6616dc2da82e705aa0a9c11d889d034202e4040820b28390b9e95e8b1f0b622c4c31d82e714511a3e95e8b1f0b622c4c31d8a29167a557c54b85a702020e044ea96f90d1e0b9e16f8b1d2a024554173468f8c4218a42d886190b6616dc2da82d5054e08ec44e80b90102323c1ea8c808b4f0d1408083810c521a841c18a9712222434b594345967a29aa080cb3d14d631644ea8101121a0d12173c5b316322d94b8941018b662c6435e85b116264af458f86a70c761bc408082df05ce0ddc2d38a9705ea48644318861101a213c3478b1d16ca19ca3a0c6950b6216ccaf486e8874b16cc2db825904750d161a280510c4218a41c8899d068904060808a28868b1a84a8842d780960ff49634101982204043148621246a1a844869511152d09ce01e85b70b6a02640828030811302243d6420b87aa5b9a080d6fd257a0b9c37b82f118220ddc2d385b10b660b5c1a18345163e242c58c8b13121e2c7435586bd0c764864327927f10c6218442d881f1052203442790d50b8216fc2eb86710ce604041ae820b074a0fdc07082730e810b5e3148621246a5be459e861918fe323ca16889d054e0b5c01d81cf2649304662c89d4913b16cc2db825d04750b9e62c889d05ce324a5e0c0d1119326bc05e42e794525be463e88c9167a16cc2db8343184a315c11d823f059e4394873825d178231ac61e8c9f05ce3044a088b9f010e1eb2173c08f16ca0b9a612d6f918fa0d1418b8bfb038a06e40e78c11184a2f040689483135f1d943c681e49193013c028970e913b5be42d886192e2a487c44e8c3d0e2a26bc1bc96fb11915c5695e90f1a1e22c7ab89c64f0ce55c465fb8c070baa2ff2851c5e92cd1316659e85b30b6e0abc11f9711073e428c62c57118d4259b2b87cbfb062e315ab86c56909e95c2e03f808106a55c263539684ae0f06742625705ae0a32cab81d7031851335e1fe83fb19ad5c1666485d518bd5c0e60f85d518695c060e682dcaa0718ec3539503255d5bfe5b09120a7fb16cc2db93fc995332a42de8c44aa235444aa056fd96ca2c72b7ccb1d2df22d9466d5427a84e2f5a851d0a313a95bee31486a10c320dcc0ca82aaadf32cf4134940f06a54cfe31486a1267d428e8518a6aadef2a5c1c18a6aadeb16c42d9926c988731245cc843518855bce58f8c8dac8e2a5a627cbed191a0c1c62756ef84ba08e2992c69f0c521a8430c85b70b6a0a9c0d080af03324c92b74c0af055543c648686210c4e1a8430c964721e22a5ab6ec1cf066d112622483d4ad8b16cc2da84f107dd5acea888374ad471304657533faa220dca8bbc6950d4216cc2db833910464cfa613cc271839339e0cd818f24812d56183939c830f16dc2da8186967b2c748bb8b3d0d3e4af458f8ce70dc21b8c42f8b650b6616c458986352d4632ec8a98b54ad472bd42d98b1907be2b72673cb1d16ca339c58e8b3d257a2c7c2d88b1314521abc31a8b650c4e1a7c2d9926d0dca106c20b955f152e0de494e8acb2d46130c573555f92222434b745177a2ee50a695e873ea2ef2cf458e8b6519ce2c2c2d88b130c4e1a7c30c85b324da1b9420d841709862b9ca149176967b2cf466f547d8d2a1a7c350869b037206cc92152ad80f601e42ff517788962b2a59ed2bd16792d562d98b190c9e16c458986270d3e18642618ae722ee2b2c22584690ce221043a392ae967b2c7c58e8b3d16aa16c436f85e70c4e1a7c30c8637162651f42618ae722ee4ab4565547d8d4e179c31485b10c3216cc1da84170b7e17fc3e8826310c25b141524ce386925acc9914b558b6616c459e8b1d0c4e) (q (ReplayFast.packedGroup 6 0x4bec656805f2d460c9c1738ba901ae2fac0a4943d0aee1864656805f2d465444313832708a203d420a848e864f32b402f96a317d60c9c8568199195a017c65784b105ce0d1c993857d1796306466c809728421dbca838cb6868f0b9c0a490ad033203b4656844900be32bc25884152d46010434f86a1009a0244635915f01f204540ac96c5010655dc65b824104ce0d1c3a983f907fa33221a3c2e7029232b402f8caf09620134020809122be03e408d87770f7a59dc149844901be0d1c6248307190d0c9e656844905ce0c9c06f8cc2864f42b40cc8cad0892017cb51951108660b9c1938be717aa1e545d88a350eda1d943f6878d03ce0184240946d08b22f8a51accad00be5a8c2d994ef22322f8a3cac293195a017cb51832717b211245f390ad03322e5c20a82e700821a7c350804d012231acb3b915f17b62f7408a80490486053cb628be307f24e4a193ccad00be32bc25882e700820c9c026809122be03e4a454327a15a06640768293195a112402f8caf0962105417380410f2a47341938bb528ee2fc41498cad00be5a8c0768041082a473485681991816112460a85b302b25b14041826704b230346098c1b08b228d2a3bc0fd29152ed61738149195a017c65784b1082a2efc5da8bc717722ecc12696c51786012c1fc875a8f2b0b9c0a48cad00be32bc258804f00a65394a6a8cad00be5a8ca88843305ce2ff45d983f90f2942b60768293195a112402f841500823224856967728ee4732193c2e7029232b402f8caf09620c9aa72c2e724fe32b402f8caf096253545ff547780a60144021804f05ce49fc0a485b3196e51dc6248c9717fe0c2498d889b07be223aa3bccad00be32bc25883f9189a300c63182432cc142b61738c89029232b402f96a305262e5c65784b1187a04743ba87770f7a42b41a393270afa31346458cd9049a508465b804b27d30fe48cf5327995a1124661532587fa467a1a3ccad08920b9c02d80df24fe321c635834718be0c4c879cc37194542b6656805f195e12c464482e702920a4cb518c3d023a1dc43c781e899af565c08e4c89995a017cb518bea98a7314c149920899034314a354b9daaee4ff4a1b475b81fa1d4a286c5b10b6617fa113c04f1901017e65685b10b66017c20b8227089214342ff422797520b9c02f8cad082e18642d885b507aa189c22895e92dd21a7ca7284c5024210cc09180410b6e089c3ad804f28ee00c404280a90eba1ee466b8c891739335e20b96f4973b0c441a58c8a8eb732b402f84170b6216d41ea8ba905ce57a4b74843328ea1d6c05642278b6216cc12085fe80bf0b9c65680410d2a1a7c35090f3082611249f484c502460484856804f2c3651dc02f80cd01ba035c0418b8f173a31ac13296dc80bf32b402090f308921a7c20993e9098a048c09090ad28ee0c442da85b7009e00c404285b107aa10cc17385b319ae017c0a88c89174e303c19491190152312c63093270eba07f41134cd7995a010487984490d3e104c9f484c5024604848569477009e59c4a2985b50b6e32b4020804f006202142d8841307aa10cc22482e70b66490407491190106335c12085b103a25bc488b93252a12012c65b56f18d2a1a8419b8c0f264a55dca84c74d0ea247743c880a903ce2e9c2bd8baaa8ef013ca3b813d24820744a845671809e32b420993e90242112402094772de1586e65690f308264fa434f84c5024216d42db8041215a013c01885b107aa0b9c0f180bb0416586a856ccad21e6104c9f4869f098a16c42da83d50892010431485b72ce202ec856921f16c24cea856c2e70b6632b4209943522a6335ca3a943708922ea46568449264a0b9c06885b10b6a104c1ea8433010e53dc3ae87590ea21d9485682af017959c665690f308264fa434f84c50242048c6568449082616cca1a915319ae2ea45e582e701ae00cc2d98cad082650d48a994370b6216d41ea8433089201042db804d01d200c40418085048259c2b74c0dd01ae2e72b38d4750e9a47740548ba899af335c65a8409197551d60a88143180143ce656850d28ea43cc02086270b6216d494e83d907aa5444036812116c2169c8af55778096012462d555f8c521864153547baaee32da879ccad009a010428686270c5216c42da929d07b25444090827322be0244a3d90f28a1b0204035850ca8eb16c42db821c991305440a78c88a64b00dc0198b98a15b09048569208a4ff037ca3a479588b21e525cbc035006e2f62286c0410d3e16c430c85b527d20f5426296190242457a173ccad0a1a30c41738b97033a066ca0050ff8bd22c5a5cbd0ff00821a7c26293e9172e59c287fc04101ca1054b5195110b32189c30c8b97091e1142173c2e7179533962cd848e99731a543764c37859631da286c2e70a1a30da5e7c26921fd2e5e2db85b5009a0244018869f0d4206dc0d881148a1b32b40f98bcf009a1884020869528a606fc0db91ab0e624c9467242e7995a557c2868cad172e4fa420985b3223249fc65c85b50b6201b41ec80bb195a0b9c02086950d3e1a8434d94530376490c08a80b122bd2e5e65680bb172e0b9c34f84c50b66446493f8cb90082189c2d886190b6a10541ea845103221a7c35086270376045430c845102c616dc2da9619033e00c42db806b0b62087434a86a1038248741a98c3d11112e5e6568b970d3e) (ReplayFast.packedGroup 6 0x83e26680d501a631c46398c7f09ae31b20f4cbbd178607a4a2c412d98ea034c5d880fb00ba2f2208fc03b0b6e16d4673405d80ba017c25987fc80232ea406c8c75068e083c0b58c7f023e0154066805f076a16c42d98481077a004418883a50a922fcc6168c352e0630a426b8b73181e309a008cba9019e00446358bca80230ef41a38481041e05ac63f811f00aa016402e805b019a017c2858549185a307cb818c290746135c1f2812d0fae0044a4b4549890248dc13286950c4218a417692bd28ae56cc39f450b868e1204107816b18fe2ea406780550d2a1a842d98bf317665c440de833f037e301453a43bd868e12041078cb882d71a5434f816b09f50d1e1078ba901b2033c06d805518562f1c6388c6b18be32fc5ff86950d3e1a840de8ca3067e06fc18c8cc709f2135452e420f841e2ea406d80d918e2033c5e38c6b18be013402a8c2b17fe047c06686950c421a7c35085b3068e01d420e840f19925c141de81bd28a6328c19f81bf0a920c643718cc709fe1cc45a38a78877b2ea406d80d918e2033c5e38c6b18be2ffc02f83b50c4e186422785b10b66321c8bb831714fa29bc2de945b18850d1e6358c5f009a058c5ff805f0b6216cc2da83ed068e47340418c8722ee097c133831718923324b8285bd14f90d1e6598bff0d2a188434f86290d42005c06594572b6606c466384ff0202152426d8273a3d224aa107c11f019a558a08fcba900aa047c10785971861083e06d805518561664666411f9752036c02a86950d3e047c27d84f9167a50ec615411f9752047c107834719a609cc601434780be0ed4193c6270c32114a139c57701b2033c02a805900ba017c2d885b304e62edc6108c29090231ac1d184d72e060f945968b730fa60ee43fd850a84e7166c66f420f9752036c66141e998fe05ae2069434823f16cc2da83f280ab0174066805f01ae03441938055174a2e3c2408c6b175a2e6c59e8ba30746175408f8b9302d62e5407f81e907ca1e14a1c41e9967a2e8c26d84d717562e9c2c5956282d7017c59e8ba3074609cc0e58b911756136c9a7884a823f035c02a8327174a12045d680d1171e31ac5cd8b3d174617540b5804d28fe047a0b5c05f0b6216cc01f816b1325047e02a80d7064e03445c78c6b17362e942408bad167a2e8c2ea86290d4216cc5ca811f173e0dcc5488359039e2e820b5c5bd1731047e02a80d7064e03445c78c6b17362e942408bad167a2e8c2ea805f0b6216cc1488b990b7a2c3202ac32701be016402f803b0526015493f8295189201340488c6b192e457c62f80f902d616f4664834703d2305408f8227039e083c5f38ca30eee0c243de91131962074464386e519a907a61498c492822519c5f3411f81be01545ff832700be0a4c624816b0b7a3324133927f009a00ec048915f019a1a7c3508115077a1dec3c681e9023e020c20e942e877b037c02a832724fe013401d809122be03e46358c5f00b204a418c90f2868f037c02a83270526312493f8c6b18be013401d809122be03e414a8059019a1e5c3cd8775041e2ffc1a38ca30596032a107cc9700760ef20b5c0df064e0a4c02a8c4924fe31ac62f804d007602448af80f9052a325c02c816b1946083c3cb879b0eea0d1c5ff83bd844e30445f3434780b20c649c8420f83fa016c107416b864e015461b927e80ab16dc193829301a2017c34a85b3090201545e68bb90b7a2cf40b5834700a20e944118311077a4ff437643bd97922f0c0f1805f17661f345d8941103ad0d1e0688055167a2f0c02f832709022f341498bb90b7a017402d8bbb0baa17c441887992a4105ae0688055167a2f0c02f832709022f342d88293177216f401d80cd0b6610641a38bb302d62eec2ea8995239a45dc5df831714f90d1e20c805f01a2015459e8bc307460c9c2408bcd05262ee42de803b019a013c0ac808304b22eec2ea83470f9e0ef4219848a868f017402d87b082d701441d291cd22ed01560b58054844b0c2498d416b809a00ec048817322bd0156026803b0122457c1938c6b09020a4c02a80cd0d2a1a842d9834701960abc16588550e862cf40b581d1026a1db4ad98c3b188a310408085d515220e14532416b81f2017c313869f0b662fc45fa8bf717fa5c440fe83a3044a2a442a3816b0f411db602f87430b7a024406680cb064e013401d915f18d61a5434f86a10b6216cc11381d1026e1524ad98c7f02021db45f68bdb0f0e2f8a3b6c0910d2a033406595b302021a8434f854900be16f4026803b22be03e463585b10b661db41848295193a315c64a8787968217545bf476d80b2016c2d881190ede1dd43c3879b291e08446068c65001a2d040b64743864e02441a3804d0076457c07c8c6b09020a4c02c8c0718ce31441138bef0e8604643ba879b26451d0e5f7829318a20c2414a8c9e82d7017c01c85b10b6607f42de874302d62dfa240c41b2bd111261d183e0868f0c9c1498091009a00ec8af80f9064e31ac02c805b019a313463181fd01960abc1658ca50632088e1118128864f037463a42e78242132202fccad05ce0c9c02f96e908920d1a02fc2e7191205240f2878f195a017c65784b119120b9c3b880972d465444219848126b22ea460c92eb180512068ee877129fe02a21a3c32705ce037c06e8c70864f32b402f96a32a220c9c21982e71752))))) (q (q (q (ReplayFast.packedGroup 6 0x22ba445c9010c6e22f41c395231115215623c908484e7237401e80410996140490b89012696132424f827311d25a2c4ad885512ad23a6439914f0e924eac4b948dda42e00f402088dd123e4d2c2648919093e247497186ab1115237690b89269167548c44248af84de5b7a454c8b7110a0e1c98247ed868e21e23a1c2f111c519268cd91412c29142e234963c868f1d0c01d801b007e09d4480864911ee0d1c466864b26760a9c1bb82df0a1618d4328803b00824864431880d2a9619da324c03f00824b121a3c901068e142e2858906868f0d1cb5288d4868f192428588a9120e0d1c020803d26961fb431b88af0e120ddc13a94630c8a23da1a3c041007a4d2c039807100de01d41a3921709961324351849f116601d42dc87430e2e00fc02080730bfe1cfc2ba893291674da411a86e5072e4ce2457c07300e201bc03a83470e86218c42d880d214e46b445789010ca25ac41c08275236d22be3a189632d16267a454c6490a16254445488910d5601cc038806f00ea0d1c3a18275129e194431b870527c2218c42d86b5101a429c4a689390e3d22a6448837706f20e2c46047ed807e010496289968f9b011cb30464980e201bc03980750c92485c46e46498e8600f4020864926961f3445488af0aaa1324249849f115622cc49e886d100a472c49388a28f9b1d0c020803d26961f344a2886d100a249c3f684c911d2124c8e588cc928b1d0c020803d26961f343a186b90e32197446a49438d4e4922139c2730aaa156c4b9493d8ca21efc3f688aa92730e048db4937884649ca499d05f212d24be0239258925711e49e9492780de00ec0208075091e1132471c5a923c91d0e3a1890d007a01049a586c10fda544cad9856b0e72152c47148f1a1a2493a471c03f0082238c47488d511e2240448384990c6e59ac9ed88090d4e203447b964d0bce173a492c4992779244e31b870890ab11e455b48239df60c2479148038d4613223fdc69709911fb6020803d24051f5e201938e8e871d0c48647a18d825afa3a1c6c12b1a544cad9856b2d7e1ce42a586490f4223543a189008f4325cc499898713161aa431b96ae8e8711c43a1897d12d656d428188028e871aa431b96af0e86255a3cac6370e851e1632582a68edb3c147aa47438aa65aaa324c07500e201cc03788dc87df021c06787672cf10d1e1f78347010600f42a587950e8604ec32487852c5e252a324c54b068e020c00e83970e8604ec324912b0f0e0fb23a1c79507de0d1c041854b2ad21d0c3d0876c8f9b1f34495855512651f362ab855f12b51e862a587a126f6249a3d0c54b0abe4dec4a3479587de0d1c041854b2ad225544a187950e8625bc4c08553093e56244c74795868e020c2a5956912860fbc4aa967f131e153caf2898087df0e5c1a38083003a152cab483ef027619243ca878707da44ac3c28943131e153c4c047858f0a25cc2ab892e8f2b152c28b86488f0f4da411a86e506691e162a8855d12651926369813b09f25744351958a87df0d1c04183ef0f0a152cab48649124a157c4894649868e020c1f786490f0a00742a595692a5a0fac3a185ff0f0e1e543d0855f127217a449e47a1935617a44d247958f2a250c4d283df20e51e562a5855f2af624ba3c3c99b0abe24da3c2c54b2ad224642a587432af6255a324c3ef068e020c3c2864912311e161a3808307de1e142af803f0082174432189128f0b152cab489250c93190cadc43ef868e020c1f7854b2ad21e144b7892b12ce595c4b5863f0cba00fc020846d24e219244314785803a0faca9684330a9655a43c28943134a0f7c24589ab08da41923c2c55f11a91db64ab855f125d1d0e3a1855b0ed91d0e4b7855d12550fbe1a380830e860fbc4af83b912c6257c49584330082122c2ff896708da5aa21f7c54b2ad20d1c04187430f0a00741f780410abe125449c893707721ab449e85ff0bd2413c269924c8f0b00f401d896f0eda26044a18553131e07cc0bc81a48edb15644a14743803a54b2324c80d279a173a2c5c2f30d6218fc94245498c6e45ea285c37f04ea1924a3143478a9655a41a3894500a6152cab4834700a20134027839703be13f44b8855303e62642263c051009e1a8c34b833e877b0144026862f0c460b721a3c04d009e152c1a3839703be4fb41de892d0ab605e449843bd8aae157c0f9895c868f014c028804f0a961b4c27f86a3072e0cfa172c0e9221108962059642830b061417f9540841f03a4206949107d908361069349293507a615c82e4825b448425e86a4823f0bec08a411b860e38f202ec05d20aa1164826405d88ba116c82540118022300a02cc317299d0046008805500b2066c61840598022015402c81911861016602c80551861016634f86a1022a0174008805900be0ed40b1819f0992046c06a80d31986165c20c852b099a31d41498beb19360894626411b823e2f2a02ec1e91796004409681e90236067c06a8cc319a60044149869f00be0ed4263816b18fe12045f5805f076a16c4259805d197632546228ca928a9017607d805c8237015402c805f185a2f5c5db84b301f6035408d8c2b0ede05ac63f877b293a30a20f4c01100761a7c350804d023e514c08a412d80aa04b46108c2d17ae038407d8c2b167a30a402ec4d700b904b6008869f0d42064408a811f025a083c5e484d703d1) (ReplayFast.packedGroup 6 0x17a42e1443988f210e25ebc4972b2910fe0198039087d2f5601980390c7e4c425e6c6a70b89000e005800301aa4b5c05f49a7828a0c544d3946921d92f26541837914292f1ea3383090f361dd408c4b61848a0c5c182939c8fcf1aec1ef86590ab2109424c87e708bd005e00b8b60978b005ca294227802e089a5e1c017239d2efe00b947e977b005ca3e4bbb802e4cfa0c3c017030d07be00b81ee9773005ca784b77802e2dda5dbc0172cdd2ed600b91709767005cb0b4bb1802e560a5d5c0172b3d2e9e00b950e974b005cab94ba3802e5542098c01702612e8600b90e0973f005ca9b4b9b802e54e25ccc01722512e5e00b91cc972b005c8b440a1802e02825c9c01728312e4600b92aa971f005c9d844a9802e12a25c6c01724852e0e00b924096ff005c85e4b73802e47c25a6c01723b1211600b88449683005c8b24b3d802e4602596c01722bd2a7e00b90ee8063005c0184083802e020a53fcd451fca10d47ec4a7d8d3e58c402f4a798df6579a537c23d25a64ffa51cd6c12dad28d63338663047126ae00b84192265269e0a28128934b10cc83d499f8a9a4f7a356c6ad2d75251e025894693371564b6d499786f24eca4cac6f122e5264e01b9380932315dc5a6498f899a5a3a41ec6b71079262e2a8930c930f1bd4b5e49818d525aba4bec6a92d711f2e02587ca913f11b444f450d88361432105c04f04150eb631183ac8eaf090c3ab49798ade42624b9c555254904660a08118923f199c48f444987ee11224b8c3952a9925be328969a927b127449e496b808e3b3a0bec64302f92136354884c92cf188cb0947f78dea1fda4b1c6f12b55214e355885292bf1bd48f0495b82f255e24abc03926a52556028947892a31544858494f8c72563a4a6c017083a099c8ec494ba95e15f48f1411981f6046201ec43500121d740548007001e00f24a3c0df27d10f860a080fb09b60f84a2446078e8e1f0417993ad0c0e0d7238dc71b249102ce00b83d1094646048b280b308a52516366813b0a2a15cc8c8491f85f20e6c13e822f123e0b720c4c0172a1e06240bb93d12da646023d3c49d0a2a13120f4c2450f4e07a249ec053009e145449cc6c509f524ce927920510d5249eb4f91412d1908360fe820c800b053c898834b000a4d1c3db491faad21b340e8833e923b114c2288413123303a42474917802e534a3e5c3fd06190f863b587cb017e003c1f0490d8b7a12cc51c49078c6a18dc53f490184c24f8c99648f78b2e4dd2474c34f2671237624e86c523fd209e2eb882708bd235619a9301067123368198dc508b240e2463c419270923061ff8407209d22f6325929d0172445c3d241eb8ca620343f4846d03d5227e210865308bd221615d82b91f4521e66d98da9056e37123f6c6c517190e3e06980d919e10d1e325827b01660a9a186c03726150ace0a3812a856311e42368a9e84030a8c1548201043909ce00b90e1253901d600b8083239a099c3744073802e03d405091cd0dd101c60ce819703ad01be00b804f23ed017618a946a80831aa49318b82807f00cc06b94ec807b00e421a83ff24dd00ee30b86250555005e00b88cd068e01bc03982ed007600fc325830d054d00766da8fd1057e3e5200dcdeb20920afc7de401791aa1fb4139888510f20ac44d386ab007a11ac4c380710702006c00b85670ac6259cb428978802f01bc03a8433091609cc00b8347019600ec00e8041238a0fb402e843519e6115c676401b870209cc1a3801b003a01cc03a845b08b20afc2b591c504720fb47d54071856222f201ec8790562269c31f88850d561bc4330806f00ea10cc2458273002e0d1c0658071007a01cc44f88c11af62f1418392491b72218c42d95ab23f20bb41a988c71b620e3c1598dc291830ac443c89a70c7e221435586f100de01d4219848b117a0aec15e88c12b52216c92448c1868e01bc03982ed18dd22f643c89a70c7e09cc44295232b6e231a44fc879134e18fc44286ab0de2198403780750866122c1398017068e032c01f8c471b424924431885b2b5647e415e88c7072a3dda158c2b1113d22de31c82bb057a4654ad4883e856318e444286f10d561c0c23686390cc2108403780750866122c1398017068e032c442801b00e6218c42d87e9101a19dc33885e7116e118c5e283dd2b5256fc15882391b4d22de2368639068e00f400d803f00e60aec15a82b92b5231746508be5188e08dc1918307190922ce3559614915718dc454c3832a4522962f395748a6f126429b48a38d9a0e3c900489f90f2241a448c6cd073657342b883370c4654c2445c7330c2e1c4208dc11b1fea0c2471a427384e6243202ec05d1b96373c22b8dc89103109489a95b484e709cc43cc34700de01cc176887884e709cc483487986fe55aa08dc303023509ce1398879120218dc3f6888110fe22da440c2730c961fb44808637007600fc0208881115e0ddcae0487f86f222ba43cc34700de00ec01f80730c9609e417682a684e71fb413983891116227a139c88b04e621fc35588a3112221e4480961510b6429cb58854b2b45228e480916f2c122292448c9010ca246fc4554273911609cc4808651122e228c35491be9117381443cc347111621e243fc273120221fc44886a92c11222e480863711160e1c459488b911609cc460927110b6435445448af870e)) (q (ReplayFast.packedGroup 6 0x1bec37c85770e7e33826bdc54f0aae2c02224c45929de4e942244d2f809201146c74cf3a0221cb480a424599e634bc12982451f3934be6798f8f04923f12679c24704aa09447ca4cf1849209547844ced9e1e091c79647a3810e1e8a673c1591771335612a95b0999b3f0c805866f202d003615c800c87c311741f04013a21e12cc00580130f45331e1fc845707c132c698a80a6995335346dc900b20063ff46548e30995b052c3a94ca987ee317e22e8c5e994742146b9843520b9328659d845b08ae375a398c73103821cca64ac7390d8232544454c9d9fd235ac6ee8c1b207d325639c86c10e22185c0e0873097bb09bc5ee4c93876a5952644c3c5006131d6421964c98e70f242e74c7188261242637c0d11b81137624c84dd2cd516762d0859d122f0584079891698db16c4322863098cb10943298994978701345e14c5f819e0f8244ec4150dba0594882935f0a55084e08c87750ebe1e6c10a821300b6227262ec6a30985315e01a9356979f014c2088bce8fb3106c24743e387ee0e8c22c94a507c61d8e3ec87628ffb135c07d87fc98a3058c2954c478de24b6a622c5032d1a15548694c439ef23fe41838e40948f009c5234c41840a08ea61dcd971e160ae478d475b9d263af475b8df301ba012c1fb875a986f40f47bb85bd205d30d607380829857036406e80d31a4e06fc6774ab1956233fc06f8cf69563036c06b8e0a953b013c0288334949b4fb40f081db01ca020a523c0250601160e40785829487014412e808294831954329864f13c128ee52085510aaa28ea520ca430ab628f24fdca4d148e153452047d593f611b44ef45d78faa175a54dc6c52cf92a661588a9d15610ac61588a9b08e22a62613c6c52ba61b9a486c30912190d1630f86170689308601c8037006634ba60dc2bb07dd30568718206968f03f407d8e5c93232d1c4c84b7d805a00bc1804b3f810201f42954991967e26445be4c1188f24c82606c6ab06f221a2603c3350f0e09742ff4bff98ee075a5fac42d085e00c25f8c57126f521762c2885d0e112fbe35284c3076a017a5f3c07706a52f665ec823697bb19543a54bd984b609743744bd78772492c97a4bd58d8246f4aee86e896ab18fc9dd924e83130e340c448e385e6238a4f1d5d5098926b615b87ac920b105c1d583d691ff099413082a291f703f45aa48f5819e5172477c0db29ad20de2d583df106d181e1bc860691c3194c238864691b75b1c4df838513811e8ea51843527111c7607f816c8a6316c435242238aa2195c38e871f101614c2006c2450f461da405e800b001a088a43ac15f0982536240cc499204e0f7c18c84e08caf1544439871d0aa221cc32b871e90271b0c2fa86e88caf204c32e86b70d72154443996b10cae2c545398b4326d208d409d8397066a1b8482348138aa221ccb58865d0cbe278a390c6c30bee46ba32bc6570e411fc63f0855d16311f862a594bf0fc21fc439d8b048feb108c9ee92488fe3152c3fa47e18a961f843f887f58cc6571a3f8c54f15ad1f862a7855115b91d9ea6480870ecd1f6e86294c88c8f160440986708c8303d4a0583cd091d15b605c956f2539129618b8c9288731b5c5f141f7887e23ec32088e111de129447381f7120a10e446588ff006e00e4a8187f511ea236c24e851524bd10e60fb890517aa1f6c3ef918910c626b42a788d283ef23fc0fb88cb08721f843ed88f5214e489439c890b0fe246b20fbc8ff10ea191c388873912161fc48d6887110de207c3f981f711ea2f9c46d8bd70d62220a252c64111c223bc25289052c0a234c47788ff08e200cc01a88cb090e1f846b38e4f11ea0684a8244a591a600cc01c84a51196108431f846b17ea10ea252c03700721294214854b0ada242c8d6950310da23d43a38bf118191fc62ab88d28c8323bc32088f50fe2232c47f87e183ee1f8421c47f197ba2414323871111fe1ce40fb890b103215549e5464191de1fc4482864117de242c39c8710887300cc01c84388fe323bc5ec87f111cd2fbe2aa91ad17de234a5f8c87517e230544654bef90e21fa4437886b17fe232a3f8c6bb10ea2fbc4658429180e2184608854b11a60f7c3f888db182b0f449308525171d1fc6354849503161fc4aca4c11a376303646d969f11fd301e4698bffa27a1fe435d855307be42fc0c585e7245e236a5f7c0390c7e234cb2a931710d52f664778bd911962f54893924e97b3153443a803517b22f9c46d931d0fde1fcc8c490d697cf00cc01c8035245e0f442fe85fb1abe391c05b812301052f663558882887f2f6421f8be711b61aa45eb87f310c2585447f4be797fe232c47d8be711c2495460388f50e762f3448588190d6a429ca9288d297cf147c5f3886f17de242c605c73b21bd301e28f849d24aa1fb491584c304d20f2c2ff4be78fa244f45e688f5245e179c5f34bff97aa2fd63ef886317e34b9c4414bcd806e00e431d8bcc97df195c3df4bed843202cc26147f58d522f5c3fa961497b703bc245443f887e5a0c473443f97b221d446d88e70d52220c5ed88b5172a234c1bb843f17d92f6e354837917b61ecc430930297db55f44654be7a17e234a21fc63f087e456c3824bd9920a1cf4b2d41f78c6a2f620fac1f503ee020a5f2d0bf22c245725f1d10b2aa52f7601b80392a052f6e01b803506f257fa5ecc0370072) (ReplayFast.packedGroup 6 0xd0c23b8df11bee387402380df0eef00dc8d0447787fe101c1fc8e4d1c910d0e23484b11bda380c7088dfd1bfe20cc0238145006e0c5c0fe8343156233dca4c94891c110d0e6fe80371c060a540d3876f00b64d8208ecc3504b2097c12084b119da0d0c06f811d08ee11f41ff840707f21ddc7bf94891f051dde18394d51d4511de06f8cd6823b037c01a8c3504b20904073811d0eea175c23e87cd224e01247434343896220cc23b83430eee036c3e68e67060e39823bbd3191a350d0e6768035023a1ddc3b887bd147a036c1a14a3d9a0e34841a48d1c88ef33b414a882308ed20ce23490f5080e0fe4a448f469047208c18283071df911de01a84b1023a1dc402d83438f9a28ec4ce8e6280b711fc50f40578a4a1b8c291851f0dbe015c02d8343035a0a447078df108ee28f470e80371afa01143a887910eba20ca51eca3d1c6a093c70b4a3d849a095470f447788ee101c2378d7f2682340a419c1e708f253dc680434385260a54524824104b20d0c7198e1d060638ea3b7c8331c060c0c6fe43439e460d0c6f8805b1c6638746fb833d28c10d0e02d8ded1c0638446fe8dff1a5e0514203830d02331eec1a4405b81aa037c6bb405788d2149437185230dbe12c4676805b023206b46778a3d0522015c23e840708de0d0c1838d512b3236f21a1cd352b32368a02bccd700ae0d0c3b78ea3049e39e23b7d3590eea1dbc6de830d1b3d1dbe3b78d4e8687093412a834326a23a0266bc7cd19ae0c1c7504cd78f9a39fa51ec46919de39c47aa90ed1e5504662588293052a04645248241147a101c08d8f6f060a3dd2524c0ed226e020c1448667073a255251ec7cd1d420c141838e7a911b398473383031cd1046606a94ad01be0c146ca405b8dc633b423487390a4a148c28a851f0dbe12c408e87750ebe016c0d68cef0232335c23c847d147a0a440568d33049a353a08cc46919de12c4676811d0eea1d7c08c888d1b02287c23c94f71b69223623b840729ee34aa02dc4b119da04743ba803501da016c89485d708f211f451e8241010602e44464a3d806a467c3e68895808a36222ebc2df112e22545258a3d010618dc1208259233e251caba84071492193c35d85d6a25333b42588c7b1b023c8e23e8a1e98f709047918c7a80b712c402d879d29593636a2e80a7010e36321e0c3c10eb943be02d90ef19d51f2623c8471122917be21a94a3007a1d742f783c18f920f026c0c7cd224e01146c05127806a5132889c263010544267a88e3d1ca543ce15f83eea117037c8454cf187e20eca676c14b029205047334c7b99e233b263ccc7b18f21a926f7ce271fce3f5c7df8def1d2542c60a2803c9b0f00e4a7647d7829e04743ba875f2162029c0438ddb1b96361c12a87d6a16335a46ae8def1a1930d60268c349f1f0334677804d01053c8e02880829c0f3f9c2018fd69bdf09547914db59a5609546904cf79c1643d47018ded19ee384470381451bdd36c687b95be99f7515cad94349862e0d2266ad0ef006633ec3ba8d8319aa10cc1128db11f7e052c7c74db188ee1f3474a4d839b6236d48588d829e0b104c782501781e6405a877c0cf01b636c2876c40721c309543e64def84aa00f266ac033008a53dc3ae877319f637bc7138e2b1c4a051466a4d47a912351a6a4cdb7268235226a3c7750066033c3b78d4699f74d6408e814b1d151dbe3b787750eca1d7ca64846d29ed33ae6758cfa9a8f3a4c0a08f8e99d733ac6a38d411a12035485850d788fe11ec23a8b22a1a3434406b80df1a81434668f80db1e3538b67168d91019e347a677ccef21a2036c06a8ce8a1a3349c0678d9699df035c06f80d119dd431659e84c9022a32227c7cfe71f1e3f7285ecf1b1e3e3994858c4070f99335e2588cd69b3709541fe8752823300d46c98d971b02366c0a580470232095420392c6817b02f46be4df1829e050c6f850ad9fd615f47f25099809a038c041508b81a237727f1d32910a236c23e5c11d0f961dd2716c0d701a233aa33dca91150a42fc54446798d4e598a300c67b0c0219e220bc5d30cc6422c01842c59fc638b474c82c51fe10fb620b83a7044a17d41f6508b812a027c0d2507b8c3618ac2285073a4321a9c9984fbd9c6235346dc8fbd1d3941b633295a491c32c244708ada9f5705247d5505da0ba417e23c846d15a5269e71889a71be51f569fa87d513b1397e0698d968eb71f347368e5f02921d6a82ecac92cd22b0a82ac3f920d9102e029840b0105413e23b847d15813936a448e4c9f8737cc722804702863f0a393c6fb27521c9c086504da10615fc845501788325aca6c2c0451b09402e06980d919d13fd6a4483eb075e13227f4d5b301953f4620187449f8700e4a744fbd810e32c27d5c14d028239ba4d7c9af017d37d60a181511be93e7607995629f2b00840414f8f80964c927bccf251e46399a66bc14919ad3dde06e80d91a413c8e20187cc9e1f042c09e4f098d2e1ba2782c0f3091d3976066848e934f37ec4d38e3e9c8f1cac04f48c9810e0aec464479d82961e7271ec149298a04726f5c6ed0a4a145409e49a781fe269a3cec79d0239373e1c0831305a626fa6e4c8db13a9370e0a5939b023928ee70887cd1ce527ee51d89fa8e8b011c01a87cd0e8a12c43bd852b099a212a6e0c577132136a60b194d89b4f1bec37c873e9b1f))) (q (q (ReplayFast.packedGroup 6 0x12c406e825104e206641f5875b2106100c82945d7a70612c47498def1fc6175c84c8f6326a2095c18b8f9084231b8c79580630232015c37185230a2a147c36f82112706382a108d10309621d4c9c182108ea7440c25880cd0b761e74182875305364e0c798475399da12c43dd8eff1cc2124407d8ff508661de478040638232015c37185230a2a1b7c25880630f8e267406f8ced1f8219bc7519001008e03ec1ff875304961f2e12294051edd11ee10194e080c711ec3eb84b10f960a6c031447b88f628f6700866f1c2111ee26484a108d243d488184b119da0fac51e80e108f6399478b8f1901f61de251ec469147619bc85e411980ae1b8c28a851f0dbe12c49ca8119147a3efc7938e9d1c62491c524c143298a4d6251ecfc1145f19bc809499d9c4a19bc71a47c79e2619bc7964119a72a12c43e381190536393c138c27104a21e74182902084e33f9c7e4825504e104669ca84b102320a6c3e587d79cae19bc71447cb8f9640ac182879d04a23fb23e5c0df0cde101c12a87cd04e23a3208cc4b122060a6c05c87cb023238023e5c0e10cde413c51d41199e2a42f418281188f8f4e5425880630f76175c7b18e7d1f0e386c12880dd0f9a0ff4a448f808baf393c12684b10bad1eee8818e0b0bae3c0a138c3050f39018e258806301be09c47c4866f080e095470a87cd1ced09c625882710962395c2ddc24d0bad09c606f866f080e3a5412687cd1c51018e88180631df219bc783406389623c7433785d71c21015e36b86e30a46147c36f80570182018ca049008842703b408e84c9034e1a8c0498a4900d616ea060c6fb0526084c68084bd0181084e14984c101830a440d640638426015c29285230a3e1b7c03184c101825024138434387320cd2138cc210b9e3e141388259186a0d0c841879ba0421e5e1818a210b7a414a1a1c1972b8509c60a7957506861e5c1388ec68f2f0e4c8104343832e3b14aba814f06863bbc6b48fb101fe517c18b91d302510d0e1a180d7008e09340a791a10bd617b45864343829e357468c8d372a4203fc18b93910f2d030636f80630982173c09084bd0426015c29286d70a46147c07681950342047406083431cfa3b747c38f5d0f3303fc02c434386863adc76381131d511dd61818a208687093401b834300aa32aca7643438df61a941a1877484e309348118fb1060609c23bacc772b850e4e1818349944617a45104343851203b408e866705d20e4c84c808305ba00841a44215806e16f420187c680c7084c0a780570a4a148c28a851f0dbe12c41a18063099238642509409042a39f470d8d311efa3e1c02380fb01ae100c12a87528e8b05fc018421589623b140a7821504b230d47c78e4f060e1f5a10ac3eb210608545588e231c960c5cb3a4215849a0c1ca8d87750f36085499185bd1f4d175e183879c80c71b5c53e86fb0686069408881ad0426053c02b87390a4a1b8c29185150a3e1b7c258935f05de0da49cb8287052e5024941809b00c639f470d8d311f0e3e0402380fb01ae366a04dc6fb29620f542eb8631005e096451a4063ab7e06b414b81a502ce0ddc258843325fa4a7404d8067019a018a04dc4332b7e1bec3cc82ed013601ac6778063968207ec0318ebd1be63b1c18387ca80c709343dd8e511ad20c1c03187448f77011c12687bb03fa44b41fe8e4a8f7733fc6b183fd0e891e66174839d077a020a2ebc6fb29620f543188b7d0e560cd21a1c5250a4603b408e8295034e024c524806b0686132435185bb967a09dc10343438dbe03b49cb85230a4a292453e86fb017252c4144829905d218c439587292a55084e02b821284e30c5c67142138a46147ca048f4a842343d43e68e6c83fb0c1c9ac82130eea18d42dd85e90f36294454882710e150306076848e80b7012c0248e8280af1ce429286d70dc6148c28a851f0dbe1bec2588057097a1304680805b0182039c61a811d048207f43dd80df0962053c3cc8c21008e175c0238c2101be416c7d4840723b507f661a82410b9e06540d081fd1d42037c10880df20023da4203803729d907f60fe8eb91cfe3ab476881138606044a0fecc350482039c06f81fd042300e41ff94ec83fb011c0a7811d01be406c1088037060607f2060c05b0df634041a180c1111b22347b6824f2025223612682551f11030625880c10f773a8406f81431ffe0ffc01e8d4e8183308406f84b1029e03043ccceb907fe00f468840c1808e03042ebc3ff029e4b62060c047029e11a422680df209e1d44060875d08f2357ca7b8dcc86930e6418042119eb6129476d41fda8c2037c2eb847d233d016e37d8d0119ae039c63d811d2aea016c7958cf708d243d42e784b103fa346c77f80db007907f6234844d21ea28f406d847f08f634ac69185bd1665046623f847b145d016e0d08f2b1ce205140ca846921ea173c02d888d02323c1c77f8ef71dae00e418b80ff290211fc9d1411986063cca02dc46921ea016c08c8e731cc2398c735803703fa26742de87990421046602383491dfe3bdca798118869311a487a833d0f760d247864cd78df634041a18f2b19ae093412a8f069a03516c12f95ed29c1335e2588f2b19ae33de0a28e7099af11a467790f5147b34a401e8f3e86870654ae1411d80a2096404140578e72149437185230a2a147c36f8057186a090412f8259023a) (ReplayFast.packedGroup 6 0x34847968f791c0612f435280a91df64dcc3b040a9880616f41e080ac801f10cc10a8417001e100c7aa400f896239c401c8047028a255c93780090742003c3ae80a907d6349220bc4331cd6105c2488f3a8f33445caba4417828a011c8968d22807b1b7c371805700c6001c3bc851f0a46016410a803d082d1de6129824b04a21f2a01ec5250dae1b8c291851f0dbe00f43bc83ff0806121c84147798f76121c3cc847b00be018437d84b1209e415c1fe904b14921de425e81210d4a1e746e5879b00f21f5c1888317062a3e9c8178205059e08da3cdc47b00a6020c3cd87d786961ee43c8910c8f37415c18883171f4e095c10285cf1efa0c041bd879a8f3b021c886941f0f1d11ee6b0866f1ab900f623d8d87090e1e7401e8ea30cde3a7201ec4b1029e00f4762479d9a1a19bc68a447b8df611ec3ce87bb9d7619bc2438eb68f3b00cca7647999ffa19bc80047799c8a19bc724447b80be12c46a58d0b1ac2051402387cd0cde33f46ae84bd29421a9403c91a108f6308220bc51f00c61b7c20b848721e9105e36f851f0dc6016403180070a46085402b84170ef21e64739866f090e39b23ccd1030f3205143e384871e4d1e66258803d090e3d2a3bccd2b0cde121c69344179e8219bc2438f3c842b033406e80e101b2123c693400780c6016402b86e30a46145428f86df042a105c7e084330962036c00382d7092343dca9940078922053c3bc80390012255c3ae800724de0e8400780a907d634fa003c047000e02a468447799a7a3a3c2f7c0472259124668f8f171cca3c7c0238145080644b210ac0570dc63f0428f852300ae016410a80630dc61b7c25880db090e29fc248814f0bae17bc7ec8039001249bc3ae800f015235122f7c5d7008e001c6848e931d2e17bc74745d78bae381a248cd1f1e2e399487a90b11e35105e72e844c85af0b5c7ed83f71fc10b5e20183fd1fa90856066849121a1036e3a9821480c7016402b86d70dc6148c28a851f0dbe1bec25883b50982017c0d681a526be0da4088877900c6036c7bb8a2f0f321e741e493970c8a086420b915305ad1e76258822505af121c6a68e9d201a38c4801803302864d6412982d68f33380c6908f271cce32c4638808701d2364a06dc1ad034a0da412880db0f3a52ec18884870f321eec2588e6d1c163d3c3e683fd1fea3d0a3ddc0cd01b231c4693479d834a06b41b480db04a212c49cb83d516fa0c4424387bb0f330374089c14f298d036e12883b500be1bec25880e10cde044c1e493970c8a0864a5d84170622454c06d41138cde038412883d5044a2df4adf831101b7036c82781f72262012c0238ec081b728ec1fc8f4680c71b7c28f85230dc6015c02c84c1034a1b5c37d83b500be4d7c0d6836902221de4258806301b6044c69d8e251d163efc6588c71010e03a46d64779876a017c37d922f078a192c3bb82032976445c90f83351c8e00c23bbc64b068e0a9c13b938d0062019c247411380c61b7c28f86d700ae016426081a50df60ed402f935f035a0da4177811106ee044ca5d8311090e12c40fece2726a23a4a089c1670e7212c49cb82252b7e121c10a8e271fce3a4c6a081fd1ec5036e0668c7121a1018e36f851f0a461b8c36b805700b213040d286fb076a017c9af81ad00c604442348fc101b648bc9c6864b253a0a9c101921f1681036e06f86d70df60ed402f935f06d2044437185230a3e1b7c0a7904f01b6080ca5d829d0622044c3c887b9069609041228761146a01441e4809f0061044e06f81e481b708549cb83d5044a2df4adf831103ee447402580471d21018e2588d1f2206380473280631e36123c06680e91962021c6c8406388d2036c85e405980ae1b5c37185230a3e1b7c03184bd098206540d0805902263f04517938301ba3ff474e900d0072011c0a1825329d1044e36f851f0a461b8c36b805700c612f426081950342016437d81130eee1de405c80dd282e1e6401c879d1956100c3528ec71dde080c25294e104ae3ec23cec0dd04a2053ca01911729da3a1402491a08f33017c75b8ee90d4a12941018fa704ae53823bcc0dd04a2173c05c941721061de47be879720311de601c84030ef21e5ca768e7c8ef353b47544777817219bc06e8251209e416c01c94ed1da11d6e2db86a48423287c23c8a1482271b7c28f85230dc61b5c02b8063097a13040ca81a100b2044c3a982110eb64e0c7f3475b8df61d6c01c84030eee02e4a0b94ed1d251dde00886a50406538412b80b9282e3a4c77087991f211d6e9c18fd68423175c1084753a80a09122ebc3ff080e3f6a108c0df1fb200e4a768e94822712c42e7821502263fb410893831ec5084610a814f1fb216f42eb82110866505c3cb8fc88baf03345108303091e3f2210ac24d04aa3d9a089cfed01be053c2038113007208542de821108f209c64c181ec842b53b473b42118b7a0854023889906063a32089c14f1d1e3d84023877680b301643e393831e4d016678e811927061beca388e6d1e9e3cc476c86a501fe044c10194e104ae016478541139e9e3cf478185cf022504663378f5480c7015c29286e30a46145428f86df0232018c10882710bae4e0c71845d78bae037412893831f8639422ebd3831c4d09c625882710bae03749c18ffd1d3a403420182530f99175e9c18fbe84e3175c26493830942)) (q (ReplayFast.packedGroup 6 0x162eb8fe71f7e3f747c8804b0baa001223bc4771482283a3e3d22115b5000e048800702b21bec00194050a2a1b5ca27862129ce04f440183368f27044c7cc8ff7135a35323a6ca0f08ef19bc82e40a7a38a05640278f0f0d9a426c19b8bb10c461a8c9148cf080070244003800307920b9c1da805f0976013c0858175014e00c41018a788007024400182e7834a0a6c0d34003876a017c25d8091000e0564085817700063c3ca5d8a788007001c0e18091222e0ed402f851f238a12c418886cd02760cdca4480a70ec20f14243824104be000c03283c11c9e402410ac149233a4f22032cbad042a3d3c61d8f271e86365c17380091e1600d40a583fd0baa0192001cbad10a2000c23b8035029259640a4803510a21d340f387910f261d444a384071ba911de4ce847703ee44c23a6c1492916079c005879112961ee41a58ccc814f056402786fb1e1e05d43668bb126bd000e4288bad048a08543e38833006a052c656874d224e1d4400591dd060a1da4053800319d206646ca40038016529c001845b1e890ad615a83ee964b0cbc11fc205047d025e9e49111012d084e1098c7b1c720c1c7b84ab5a01a3e1c1838e50948b0c1c8044a3f834a0a540d34a3782761dba173cf4d1b2e11747a1421398f60c141818e1a825f389c7df83071ec502460038159009e1bec28086df0a3e145429186d70e7204bc2e782e7238a513c30b86230c9a188433383f1021a04f40c48683166e084c25e812d076615041978bb1246605d40ee8091018a06a4041837704d60b7c3abca0f0cee210441f87471422335c5c587f518de09bc3ab874a9423219c90c8a20941f2cdc10887d5056209bc3e28cd710c6203433989b713e326542f493bf15f526de5928b028f8b2b2423c8b088427147c291944f0c2e188c34181590a2a1bec310810d027a013c3e282128d07114c22580b7091d084e0c485230a2a4714a2786670c42193431286170b9e14041098682892312447054867946e294452287e7147d1a0e59b8803099206b40d28859066e124c1bb8167043e0a9c16f86771086210489e87c10e8e1a0c66b87f52bea2a44554916315691fd64f289f114021f9c4fa468390ce26dc13783610d06289c50a87f5143926de5488a1122c6283a433c9b7243226ea3e2d44f0c46185c234844b0a46145402781590df6513c310810d027a062428f944f0cce0ac410882f30c4247142e7880310b2084c0d681a506ee059c3e24213a89e1c8c0ee819904265462173c12f0a2a001c0ac872727521a7c173463d91321f521c9c5b3187a08446248c97190e0e4c664412f8e721b5c28a851f0dbe001c0ac804f0df60ed426084bb00be1a9408687272b660bbc09e91c5289e290419793d1112246cc31285cd025e06b40d2837702ce070c0ba82a717620b7c9b583c519de2cdc3e2867710821f043a3886718e218f466b95f31529335e35596d68c7b270c4e9863d139931be5488aa915461f9c55648679e16349c79a90f31b2d1f1659b8a4104221f54158826f06c21f144339501171651143abd3bf15fd04be18895b30e4607740cc809317620f14a8c91c522322eb40cc9395226e0904637812f0eae31c40898c7b9ed638c41848ff298e312c471e8e4e8eaf03446ec412f825e3c2c7a78f031e8617543ab4c6fa26e090486b82110faa04bc0fb904f234244c40a48e211af20afc7174bad809601240228da48afb0fe42be8416966700d401c803319f91d6ea7087610eb5260e0b98219006125ae4c1896a9563419c1fb905694ff012c6c2403d84a200f2524cced1bda05147014a2f9c4e28bc7df4a3d8096011c75e4a3b897a0c7204dc241047a091202bc3b500be1beca58809b00ae18c206dc77901b511ee23d8d3c945f4d64a8d8e7c93070374868496ba1a2038406c8d26912b011c44a457d81be15f44b591a092af00d401b803319f1246607495629183081419583009157270c5648a57150622a450a4899904611b452c8adb142e22ac542482393862b2452b8a83115628521fcc3f911811f5e3eb8ff71d620c5c7d047d78fae3a741898e848faf0c5418c8f988f973ae476885bd1cfd1eee18a83191f351e6e20c93828c3f187caf747998d9a23523b8c08f135d045608a8b2c8edf16d4906412f83320654097472381c602447f445efa0ae40641c98f7c8bd7038c04880cb073a549a08cc1191e3912467858f271db20834781441781be079c3c887930ea2251c460405b808e016a1e0c0dd1fc50e8606f8c6e842b28f4705400980123f8a097c8230edd02a60a48df080c7050c09781e480b30ed402f829b05420a3c2e694b10c61015e391935e807b0c5447d400fa9761a92004c0e11cbd001e36f851f0a2a148c37186d700ae01640318007042a1de401e844d001e02a41d0800900c2100c6a8879d123236f2004c43309623a840a18008874348bc21990011a963a6c1d081430bdd02a691784330ef212c40a780a90012100c1e0814f089a1e7448c8de48783053c37d8d1503ca2eb4258878f0f221dc43dc9359069a0d2c6818311062e0c5425e81211a7235643529117040a34d4180830306ca3552004c009295102a691780a91abe053c226879d074224646e843a18bd617b458684912b7d02a691780a91d72053ca5b40a998421e640fb400f889a48bc21984b1042a1bec0078f251846) (q (ReplayFast.packedGroup 6 0xa361d081b3073656dc37d94bd001e02e40cd8a7d015e1bec308829f051a18c4ab3843109421322308d5b70a4607c424795b3192a14542809397166e18f410988671156082c50b8a1b2e122872007c1ab0546500425e8121001d0e8639b86170c4a1d5c15442d38006067453e8193297a067c29185150b3207c402b8c950dae1b7c04281630df612c4adb83a10e560e6c1699403245e4e5c322935f07920a2c3188a4708610b4e258816303e2067c0c9819d297a56dc1d0839b037a0e049198a7d06ee56cc520848f0df614043bb8209222e0a2c14e921f048a18c40f7841f042e1e4c2269619218a0ed41778797061e19ec10582d3144e285c4d88a0d143a1a9c308430f948219bc336866b061e273483989d28f2f0ed4a5e9233148212c48778e2919d6360c66a8d4707de0c3c9ac8e928f270fc425883d50c7a3b146548e4f26a20c5c7d747778eee4e343c24777a97a140459b863d041622ac33c8ab50bd22c5c5489523139d19e65138a17143619e450e44bb956a17bc2f4911d162e22a454843a1891e56cc39b8a4d0c2e189497e82a70412095c10d83a10fae3b149a88e4e80af1b5cad98003192a148c28a86df03e202142cc81630a020b7c08e82ed2aea097c9cb80572b6e56cc0f8848f0eee0e041cd81b30ada52f431e8a41166e19dc41f87e310821d1c10588ab0b521e4c25d8943144d12ee30384bb13a51e4e5488a8d151221ac54244bbaa4647e456d43d589761dbc1ea47778e6e00ec3abc1910e46078202bc6d72b66000c36f81f105da097c9cb81630a460474aba8c950a2a015c0018193297a56cc1bb82df0a022904105867b0cee21043a392190e9b2b6c5798b170fce2bfa02bc469000606740f886d72b66067cadb81630a46047464a80850b32015c22688030faa0cec44c40578dae56cc36f800303e2058c291811d2aea290423495b7192a064ca5e9233033a29f41438297033e0ddc176825f272e02142cc86fb076a4d7c02b82ef12ce4a74a27841f070219ec335830f139a274c4e785e920e519ae50b8471143d0c3e33d866b061e2a3c8398a948cf718dc31a8b108cd719ac1878337952217a4547430f84de5924a9187c317162072181cf671f960c0c7e241899ece38ac77288fb1f89030608d8e1f1ede4e647b340858dbe000c0dd81b9238a06dc0d781f1009e166437d85150a461b5c64a944f03de56cc31286230c420fc4a738deb0312021425e84c1033604b41d980a3176102161f888f70c42193431186250c2e078c2808545010a03040d5830f01621a0c9af83c517610c3e18883f1061e0a941048257066e200c1da821b0b9b2cdc10585cd0b8a1a9c35788668b9b2cdc41087d10e92210c33894810bd2161c57d87f115ad0c3e12090d704222a6417987c503ee413c35583792a0221843d982a50412095c185830f175a486a060c6230a8a1934312861706ee067c4b380a3054e082410d8217166e00141da80c104160b4ca81886685a71abc2e287d1108621843388cd721fd082e5868aed15aa1f9c57c40c1966e1f144db90730cde283a042c2df04be173494e8b3700b206ac0528477042619dc43388410fba1d1c5088bc9216a287202ccb3724660ddc3ab4007840e0012001c6e3000500160188b3d0765000e003800309da163410581590dbe071c392872900b21cb4a0280850e720304aba81d10ae2500c36f94e126ea148c1f8940505a6090410490af0cf604840aa8311000a4ad41d0400585a61d341e080050eee40f46ed900d05761eba3bbc1f7175a17bc8988db920063e642ea82b9139d1d367858f4f18763d0c2ea89ce8cf7013c3c945ef88060ff482545d7a26246840a48e30874329041088a990f8a0de43a6420b8dbe082a085c1490215092e7c38e51201a3f9c777824b11f504d60278135065e2e0c352420b800e000c2c681c70e4a1ca427680590e5a056402786fb0b9e175c25e812103a20554291873903120e84105812d065e55d41f885ee84171864314820b054917be392858d247e09ac17c80830bde02dc5a083b30eed17be24380b501ed0e86276857102b205540e881c7009e1bec2f7957507e20e822f7c159009e0cbc08e812d01da2e0a1d0c2df0622140491f86a10742020c4d580ed03521134175847710650e869ba92b5166e4dd412081f705be0ba452084770cee210c89e8f4b10660e8433d903d1dde0d6481143a1975a0e8444885ef029e1e5c6d08403298522467b58ffd20063e642de85d516190e8680c8ff30742100c898483394820b7c59b867710821d1c9198377052e0a1c508863119ae107c5c58c6f0fea09bc85545d7800e000c0e387250e52016427681590bae04f425184c88baf148c0e38159009e175c419808310a302d40d24833809e09ac1148793899206940578b3c8baf071c0ac804f0bae020c07681a48baf0964401923e88ef2a641088a41141e0de43e2410b829e267202cc6fb098210540d281a70dbe02e402c40918292053c71840858056080c09e86cd066d000e00381590006021409085152751021628a8007000605649d4800702160b9c04840038a2a02448e286df00061304a028121097a0824003804f0df6055418886cd2ad2426c8d988a3066e224468086250c46431c3b08753010201e495e83f107662ec404280af0552114c1bb94a112d6147c23b8f4b0f26) (ReplayFast.packedGroup 6 0x1cb42a587390dbe0b4c3cc823d166e05e408c805b0ea219e41fc87d6813b49f4adf957507d600bc11b4095822214fc1468b750eb5016602c819f012a199c39587292bf5025600190db00b2067c0f482a1051e0a6c14a8b3f0dae1b8c36f86fb0c62111404a815929ce4ea4673813d0a5611dc2b8830306220fd40e88b7503ee02e497f86a5065e068406d81190ee62eb41e087270faa175a04ac0950006436c02c819f054202723bcc0dd0afb19e42be85ef21051dce7148f651dc63f041068f92812b000c86d8059051e1bec1508631088a02540cf86df0dae1b8ca278bff055e15c405c829b052a48ec218837b03420464446876f01520c443478e291eca3b8c47d8fc0888b1114a5041e980061b7c02c829b272e02e4ade405980062cfc36b86e30dbe436c37d80590c2e1894333872b05da0a9c0f494030eb61a8c3b9815929ce04f499c877783fe28d23b9c0590e56189400186df167e07a430b90db0cce0bb4153872903c25214a7041e980062cfc86d86672ac6198c39586230dae1b8c37d84150a5605643cc822d03d119e60fb91a083d310541e992a1215e1dba02cc00321b6558c3b9844d00061b5c02c8737053a1b7c3b987390dc61bec21c81e9034a0dec1c08b3f21b60ddc28081e318a249f41cd839d05da18f41468545001d07a6599837b28061cdc59f86fb05220a7c3b091170cf255d419d82d3034a016c62883f50f4206f431e8fe51d8a32a40a28dd91f5e0e3c0f4405980061dcc86d853b00b11d4652d8a5914be260453446798eee1d6a2c3d563089d14eeab1844c81b7036c3bc8f5f049e3f1202cc00321b65284396854b0dbe1dcca018b3f0e721b5c37186fb0a0214ec21c81a518a20fd493e8571037606fc4468059052e0a1c1768631055e515c91d86a50b0e0c4405e89b70f96011c0058141028a38ca05ecd6707de3762005cc2121ae26dc8cf87510f961e043b4946b0252002c05e405986f64bfc3cc823d148219e402c87270fa91e4e93e8db08a77500c59f829f0eb614ec3bbcb750056538208cc1191e951dce0018da910ea06923acc4152b7a0f4c9cb83a9053d1d5e5488a9521462a3a1afc7c10e8e0d7c3848a948e9b099c61a4727910a21e233cc7d714ae29a45308ab714bd015e1c180568bbb219c50f8a1714362874353899e8b9b1bec1cd839507a916ee23c8ac48b0f0964620456d8c3218a415542998f922612144c289053218c225dc6190c520aa223bd5c70279103e30e92d4861f185cafe4303a4fa092a054c0a914910b4e20783f0853f0a2c964429d82b21c9a04ec72b0df6570c1ce80cb04f60272125c6fb2aea56fc87b85dc845b192c22841fd84de31920c4ca210cf22852060c2050d49000e371800280af295c23c8a60801f003c50b8a2314361f9c50e400f80ae003a042cb412539015e169874c801f1fd466b86ab10ca1d2400789df13e627b4b3189d8801f276c2c3400380061bec02b87250ae61b7c007927d0ba655d4adf81ef045a0fac1d795b70edd006646c847111e5003e00181630b32015c2b986df0ae21ca4392872d036a152c0f8808503c61bec28092bd2b6e148c247824b0312003c0cd80af017229f414e80c100320f54264863d094210c40fe8213853e53d20fec2130416280c4d88a0d070630da060c4b106221e6419a8339153a2ec41208257100631cc1da81fd0182084c4d38dc326a23a72060c66f042203043b941fd83fa084454c8303136e1f142f486af06f22bec57791d715890a7624782df023a0a4c19a939708ee084c3eb8a028313067c0c4424b837e4bfc13a811d28ad003ea0085230df6092c00c800f1482123c95e850105be0474176825f0ada2cdc23b87d70f2d092e3cc833504b2095c15141898ae6148c1f881f1091e15c495e95b7246606fc0da854b02c6078c37d850109620ddc0ce8a7d0f264bfc0c4824b00320a7451e8c2b1f7a09441878e3f207a40c45a383fd19590c3e1288501061e439c1d0c7d714ca297c52e87e714b10c3e280820b257a19ec0fb83f1147a0a3494e83d511563b1433c8145062a12ec4df40198a46500c9cb821904364d7c00c8300853b19b43378a4114fa4af431e844d253a0ed49af841f05de0c3c335877720e62a3c1d089cc849712c4877824b1fba389c7f38e931f7e0ff4870424b896243bc97f8a7d06ee4af4125828b053a439c3188245083e33ac6c687590eca16ec2e69403245e08649af923d060117365208a0f2ada1d5a2ddcdaf1f9a53bc76f424ba57a0a3494e863c83132904adb92bd0ae615c425883110f320cd419c824104ae200c9cb8957076a22f40c48773147a30ac7de85cd0416092c2dd85ed248a37ca3b9cb370cde1f1483989b6831329048778ceb1b1a1d743b98a2f15321f5413787c5136e27c40c44793833a29f41bb8523091e4af40b181e30a020b7c08e8291052e0a1c16e8335272e18c4520841f00b211341da87930fae241c3cbc67710921d242c38a608f271d5c621866a8eaf1d5c3bbc37d15291d5e52086370cd61aac66b8863103e1d5c1d089cd275e273a3abca91275e2a3a1d0c26f1152265453142d38c6e335ca918865151a2a2454587490a9a161a146c61d0f49015e36b85230a2a1b7c37d80570cc656fcae3917f07d60ebc3b7405785a6000c2cc80570dae1b7c04283a10e560a32308c3fd18bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7603086c10016544c2b58b3f21b60bb400e800b0d82544c097801d00c215ac00586c12a26152c04281d307360e540058501065e179c37292bd090e3fbc10a8ec51bb2393c7a58eeb201203fc069829f29ba4ed41838f84842b435c3ea82b10cda0b847a98e5911c233cc10a88a90cd50cbe59f86c10016489a042c00b0d82140439981d70c2e056429585cb090e1c440429084803b15ac360800b2a260184628913f0d8201842b58c5100161cc430b85cb083a436c59f8163177207040df8da92a26067c3128617090e0a9c3bb801d07a50cae7c28a451c9d0a860738074851f3b247298cb11ad50626352831d06562ec4374806b08a904be63b81a480c315c436086fb2b6e0f8c03081c107361cbc0d280af05420a3c53e8631086212843b740618d82002ca8985250a461ccc30b862500c2013463b834280c3002c8de82d30d821ccc31086250c2e0dfc28f84872a26149429183770df60fd4b0681d7010601d40868241027a0c441a786e91486098c2fe8bad065e12440fb81890782175c097806102061a3a1fac5250a46147c0cf8343090e01ac176801919390f8e0f88850875f417c55c847115810eae2fc808287271f54081c72710f2040c7e740a3ac1a075c0518369821a2ec409e4343810601d45c982a704c61ba2197c7d504221c9c43c810318850c0e07d8b6085b31de4856429f9d8a40247d78dd9028a0da214ec3ab0edd08de657813e84271134014842b2585082e0d0844c82ab1d4431b8a68810b26dc3e280850d4e2b04b438ab8827f1864313844a82372d046448004822b18a416c4103857e3e4a005c29f0172002a053c6a10d3e045204fc10302a9002e14f86d70016057c0ca819b013e1c8c18181032b85027e36f80030e762cfc86d800b02be2ee4adf81f70e721cb42a5829f033621d4a018b370a560fd40ca94a10dc615c404f9121052644dc0eb888d05920d0c02d87510fae26dc86b876d2db21f2a04fc7290e5a1cec59f81950dc61bec89081d70bd650cc21c40858f8a11e45758ae125762c0a005c0030e762cfc36f800b2aea02148e295bf013e5302042c0030e761b7c371829f001649f462886fb0cc60f8c2d987930426223486d95bf03961cb4295813f167e339ca5094c1075e43a4adb8b7d06221e1c89b8119078207943c687910ef61ee41a58ea128d638ca005c6df0df6000c14f80a70e560214a01811b0322082c39d90db29422cfc36b86e300161c8c1698237015206440fb95b3073644dc11e8119175a09141e0857c814f0a7c08d8191041602bc001873b167e1b5c371800b289e199c39191372a321ddc14e80a703bd0a76001873b04160a7c36b87230236064420a852b02b2077a08dc20b053e000c39d90db29421ce436b86e30dbe002c08d81a6846f05649d4829d005653841c94085ab7a02149a1411b967e14046d494032b6656dc89b8237073618f408d94fb0a864d9c2498209065e408211bd1b50235082e37d80030e761cb436b86df0dc61ca411b90db29421ce40058501280615c4adb811b966e046c10590092042393c18285dc87c7002c0d3411b8f8a26dc1f18a990cd60de408d85bd20350c0e0ec93a903b90a7e39d829f0006436c59f86d7060656cc17643038016000c18186fb097610e21f1c9b720ba52042f485ba87a73ebc7f280bd057237621b4c31700190c0e001829f001606b486d8b3f0606513c0d981aa865f208c3ab832f142e289c50c96a514410cbe1bc8ae516221ac45eb43038cce0bb4187429f80165004001829f0df610e200ec9b70faa21e4393801d1a8a3f7c7ec85e907c50a7e00581ad036a06aa11bd5bd010a451c59f84152b7a4a841e980850a561dbc636815904ea2352005c73b0016000c86d86df046e0a7c05c94a0853f0a54a2142378e76002c34a8003195e189c34f85b10c321bec86d8b3f0eb6558c22781e999b6330cb7389b6818316cc6198c2318522fcc60f970309b60c5c53a409f805e527a04ec04714fd025620b85ef03d9021620a955680171cec0054059807200cc23d400b80b206640054065882a0eac9aa400b8dae002cad980650006436c02c86d72ac64bf429d90db0c961bec04f9563167e0bb408884150a5601a4042929d005e0a344c183d680cb000c86d94a1001601640cb87390dc61b7c04a872b053a1bec3ac8b3321b6064c05481c906ce2cfc176839b013a08f4169824500b618f47f2877900c9025600190db167e0bb400586fb00b2064c36b86e30dbe513c8e286170c4a0a9c04a94030eb61a8c3bb93392a560564787409582221054ade852b25420864aa481590d4a0cd41b494ba80171bec0018059032e1b5c08886e30dbe436c3968729012a09d4ab181cb00164bfc16e90eb13d625545a08b750181002e37d8759280609d41578193038e02a459f81cb25fe0b741488297013e18c4181853f08624274017888d04760c4405e83f9136e002c02387ca812b1cb400186d700b22cfc37186df21b60bb40f4864b167e436c37d9563046e500c04a844e846f192c0e386fb02221eaca4486a52b7e0da43cc94bb051a11420f4c059032e072c00190db00b2064c37181c70df61b7c39487590dae2cfc1769403012a0a7ca5080db023207a404e831101522ccc4b581e50f221ee444a834b234240241ff8ffe83d31b8c0e380a9167e436c17694a112d6) (ReplayFast.packedGroup 6 0x185c38892ed08620d9c31282a7253e0ac420e82630bfe08640e2877701c61b0431086fb02221b9492994bf039205e41808531095e008c0518b73019a0cbe7ab832f1da5028e243896b0c7a028a1d9c149028637e2158c01700164bb421881c5253e0b4c14f84910b46149c24580e924a2189430b82a700f21ddc066843f0a5215dc07186c1297e0ecc91880a92b7a091404e82b103da14ec83083f720f114ee20183fd20a1124600583a088f705240a78e36888b11746ec4431853e06921d9d2510c4a185ca5f881b054d0a7e071801700164bb40f981630d822cfc628841d0dd20e6c1a9428f8a52149c14f40e38016005c94f86c125da494428f852301c61bec14786230c2e1a0c4b383d129724ab4374428f8c424d7c1e040e381c6005c00592510c2e1c4428f848725da06cc0e48cef038a12c42438343051d038e00b800b25da494430b8711297a147c1c09253253e1404a5f8395034a06ac0f18377001f18f4007403f8832113200bc01701c606540718017020a057c01f81248743121c042403f8016005c07181cd007d0a661318760807f08ec3728523097a1b040e386fb237a00fc39986170c4a1884352829917aa471ca154299898204149628177297508ee25e84c10d821beca0186e9032e08ec39982990727303c2b6429991fe057c51d8352847723fc310803b0ec21a9211cc23b10ae08e2071c56b01c610649c180e30532436cab1429987261b9407184190d82005c00581cd090e4dd48de873317aa43e414c439381c6002c36086e90a4a005c20c86fb039a121c2479375237a1ccc03393d50c4204441c993a102ea046a1c9c621113a0f0214cc62307a21a0a071c29907661b943608017038e002c28081cd0ae2544c0e591bd007e038c59f9137047a0e8405c839281c71494360800b002e073439986210c2e46f416983b30dca071c01f95130ae20a6420e86fb0a0203b4218935f0e22038c0cc95192572098c3bb863d074110c636086fb0e6618840888623007e46f404981992a32098c3bb820317aa0e842e380190009105e312861729760a9a01fd1bd2d9a00fa158cf211b3a10c473a800d1e210a66360800b002e073439981b5039633bc8de951307661b940e392fd05322cfc86d8799047a0bb420b42998d82002c00b81cd0e66185c38892fd076618940da81cb19de1b940e391bd2a2612c429281770532099c3cc863d051d015e15880570fa90a662588cef083a152c07b82a70532444a20bc39301450a6645d828f0dee0a621d9c4170172105c00b800b039a1b041d942998faa1f2414c826f124224d441b895c882f105c360800b2a26111459f9137010911163609513235e14940768084882f1b040059513082e2cfc86d82ed0109105e00586c1002e073439986170396544c20b871102ee06b41bb84b119de002c00b81c702ce02141489397166e0a3c3ea82b1136e084413786af05e61c2c3e2428f9bba35ac043828e882f06d400bc56b002d025620b81ed012a2ac2218cf2f1cea0c5c788401da65a1ba200bc01721b6558c00e42ad855a3e2a216c9af1bcd007600b86c10016544c86d8b3f05da00741fcc6e501090076005801d002e1b041fc836902be14ac20e86e887f31b046d4955d0e610fd65848ad315ee25f457043e38d421a7c5c6420b81ba402a071d55d0ff61cca05bc64b0551005e00e800b0a46005c05b848f01c6130495a40e3803a002c00b80b9035502de05b81f10351005e29285230d82005c24780e30982082a071ca7d01c607041b4c0b90349038ea8986fb0e66185c31192fd089658640cf8c7726be0f14b06836903ad005e29186c10df6019c05b81f101c6069426084bd0242005c22686a528120f04ae58733072a0c04a5d83d38c9609dc15343c18c2e58da004c3c10011038e03c85250d822f0c0ea80e307674bf43994129828a0d2c3db877b28d604a407f8dfa86df3f9405180d31bb10d96069800c83130c6418b8ffa82db3ad474483131d4900763608189001615aca898487167e436c176801d02be05b200ec1890ad6002c2438b3f21b61b04a8982ed026a00740d34135801604d4628434387020e541ce8342842b4d046b941898a4a148c28f86c1003a002c38986fb2a26121c0c483810382074c0ea83950352069c25e812101da02147ab86e507820d0c10a88c101450d0e15887d50422214c3e240ed81da44dc03580748313147c0058487003a0dbc0c4429f80ea01ac1764189a08e40b477a908506b20ac2051c29f1fc900fe42b8798803b15ac00586c1003a00fc0af80a30a56544c89f40a3803a002c01f84bd0a4621d4360815f0df6048414880a329a246ac42c861d0c4610bc21690f70ba21ccc0c4836524d2230437483ad238d028e43a81a1033a12f40af86c10df60d0c39991bd07a61894311862105a6074409683b301450d0e36086fb07360d0c93487410d490f4e0ce852302be5834150807086871a8437d872f052e0e6c1ca8a470ede484a197c1431ae61e746f34215810a330c9d3403f803a057c005856b090e00fc0b6c52b026b1074042d0851fde19bc84a403f807e002c2b58487210900fe37d801d097a1b04005856b02420684a89815f0faa00fc0e893a9013e04d4081403f8ad60074005819d0d82068404295130faa3fbc1708d731da6413c01f408580163d5a030d1a302d9)) (q (ReplayFast.packedGroup 6 0x3340798433003a071c0e284f100b2111423d81e500ca1e3c8ee80ad19ea0aec6ad40599fe24e1c6a4401d8032121c00e84332ac603cc06680670a324e0c2348197099a0ddc02c81df06ce02a404a82af073e0c4404c82e100c6384c73a834b1095018e03181131d49026674c80631e410256054852700ca36741f78d2c80cb0794347878d04a21d946a98b651b7d016636285190a96138c27481cd015247d42f384330a0205d402c815506722ec421395f9180e19ec4b7864707e9016602c844503ca1e3c8ee80ad1ab6345c18a8d5280b33f4c74c83151f8d007636286e90033006404c81c3039206c40e584cd28521b2cad991c50e6e1c8c06586170c4601e406680e9123a235411e86df02320ebc76287d700c500660c981970a2a1b140cc81f70dbe03dc00c851b0a3200746d381c501520d9c0e6800902ea019435184e52542046402c833b00a2020c11484a880b3016404e8095073a56fc04d877905ad02561cf9289012a036e3a980da812b016404e82d9012901961b381cd0a7a2f1404186a506be2df41cd94288033066428d86df0a3207dc00e8da7038a073407b92fd089a045435184a709ca0194aad85df0b9200641cb96c9067500660e290e7086200641b741158a7a13fc04183a706bd007600e84eb09e6077a00ec51b0dbe14640fb8173033205dc07b801d009e139c04194290df605dc51b835e803b146c36f851923e6002426680a903be02742b984e3046e369c00e9105228a16cc31090fd195651c408a8be10136468200ec0a901ee002400e820500a20c040418311048204641a682a106050d36004834d023108de07b8237271a4bf483d86a5003a01441028b4122b21cfa0fbc51503ed0d7e035817302ea2f1401886a5040a080c13541f783ee15cca14434d80c6044c745434b8f061ef41a58d210922364a0fbc4870866558c0338419270613340b98177178a105c0e281f71c1e34a46cc84af1ce107de26684192706121c21993752ac603340b9817700ce2f1420b81c50a4e02a41c086d70dbe11a40b394290df60e7439c843103ee1394958875b053f192c146845283ef0ddc14f95bf04a20a8452081f703ca19ec3c7879123ba1ee41a682f106be2104056867126da359207ecd7b01f9149e6a28e951b6612bc714441783be04ec27386d728521cdc20b8a78898313042ab855113b913064fb854f13cd12be42584918efa4774a7b40fdac4e2b72030ce591eae3bd407e808f00c24f221f0ce131b3a39d47ac8f51198e3d2214fcea11b7638cc8099005053e404216bcdb31c523a547f58fdf05ae0f82244c08f0e390c4e18a83131d0d11166ce8d2d18363ce2181cdbb0f3a353a162c66f1bc90a861288112853f0ff41f0403d9cb240547f78ed3208e3bd401e8f8a842b08546f3428f902e1702085d0811ade10d482c4091821602420afc15f1dd508ee6b3866f1ae1086e17582e90105057e771866f1de504d60a48e3281db2fd4a6840e184364e5a00ec33529760c041358f94802f328c0518ab8801711148324007802e002c00380ed24a61b040709253227e52fc04f92510c42188c31286170d824a7c169815f0df604d400e8267238e1d3488582ed03b2019c07a819725fa168c155829f10ea08640ba8004803b1b04147810504760072147d25324a2185c3128135227e52fc04f86c102be076402682a0826b0674078937081db001c0058017297e027c36080ed0e46066c0ca81d881db005c0059251000e1884360815f0df6442c07683c109820492076c6fb002e002c9288621000e1b040af80ed2216121c28f812481df082c19740ed81da005c005925125da0e54a5f86210d82001c0af86fb0b4603bc20e852b221612f420b86a481df168c97e83a081db005c0059251000e06741874007800e056400580170df61b0497692512752188408640e1a62644fc07640a399422d5c59d409384321742007c0d501c236da003c0a30172002c00b9253014631dc00580170146001c049800f03b20664b2d801703be002c929829f01de149c14740ef802e002c92894bf2a32447c24480850dca0d0c1b7400f801e436a049c0170146002c075800724a650fc0f98b3f05da04d2007c0ef0b45001e00b800b24a2188436086fb01461c8c00781d90222024c29292530a464bb4076851f2706188c3128617253e0b4c1ca84b1297e1c440cc80070dca002431e91091ca6403c1829024800f148c36092310dd2489c2e692d304c201ac4018006801f002c3608525002e494c051852325da03b494f82d30a3e4e0c1ca8381096252fc28081e3192a03ac0d9819f297a12443728a43001e18f41628e531d923ecc181900e8923005c00592510d8252fc374922704c25462218c643053a109cb68429d82e605d414e411b8236085c1e9429d93060f4c018428f8916168a071c1f318a1028e05180e30016005c92883c1082a0a7492993130a56188c360929d01ea0a3a158d35b0dd10a7600b800b24a20a7405180e3056206b214ec00b002e494405183c1002e002c92886250c2e028c97680e3056206941b382a70d821beca5f8431053a556a105c20b1c5910c62e392308563188c30b82b121b636a42c342b18b2e4bf2051c017001610c405180e324a2189430b9253053e03c4176819326dd0a7e89f93132d4e168c29540a3853e06b400b800b24a2) (ReplayFast.packedGroup 6 0xfe20a803e81cf017c20183f7197502b65718b0f07722b1a054c05f007200446018047028a03fc92b405980022c1c1bf805881330e1453340598a2a000457195e500020ddc58d8afd224a56d456c4057a43218ec4c38862808b45ac383885b2312429c5a9401d95260e1c4e840018002007414881550c4e186402f83b5089616c42d98519238e07a200ec37f003900a67218fa51ff63dec1068ee6804b10ac065401d8a2a00740aa8029008a0004073804d099a4c4c148913f019604745cb837b004a05d4aa98a3f036e06f405683350422015c6214045ab1a1cfc04a4029803a05540008291052a025439f86e30dbe4e5c37d95bd08720ebc44690091bb2359c7c2908320a6393c02280cf0806052c1838c56803b0554000801d0052563439f8155000202e4073804d089a1054362851b00e900a607380cb05da0a5c03980290856556c225401d82aa0004054801d01e2067c0ce8967089a4e3420a805912aa07bc4a6809880b3058c20a86c501e2047426681b9038206c4aac911900b102a600086df0a320a4494e8295272e109cac0401d82aa133405491f3003a06640cb810709da0162083d2a701462b4a054c155017241ec05484eb039a04aa054c155254e10cc00084cd19de4bf422680a9058e1b140af81c5032e06c4aac911907c20ecc083415f8d8a41ec095cbe3034902a6226841525fa466467792a7086600042668297052204ac228813b0da6109c0ec81b126aa065c86186e5223202a41f08107820e079a02ccde720ea421422c805882ab5a74000414985860b3431841318c6e542c489412b86f60e7a094c4c113bd04666e382b7057636aa08ac8db2dee3722089c3a307ee0f92083c78d0f1e1dec8ee811329ee041c6c541139a0a212c68b41098a9e4f62083c78d0f1e1dec8ee934d0255040e3288a3881ef06f45de40ef8c7641ca070c6372c99026e1219344812f05246fa40918b2a231a039c5fd01c1019612b877680c701345df40618ae225c202ec41900e5007e1cb8130801f1964413400d8d9e2eca004c62f1731000600086e30dca021448c800900021454aa98109020e0094016801f22421b7437181a1033a065c0b2801d04164dd42438c7906a601741888b77064630e46048c6917a2050c0064009801e0004372808512320022007c6e30001002600080090dc61b947ce80848013002400086e307f1002620c938300021b8c007820b208e35cc72c8f571fde00246f3400f834a000437181c501dd00260a488c88003003c0d0800f033e000400780630012146428d90991eae021472c901500ca11ec13182ad03c900665858ad30aba2bda004c0630012006400080910a020ddc7ab8085210a379c72c8fef1dea11ec2f3866d011e025c4a5842d00c225f447040918002003c28c91f5282e0252000c00f03421b14007800102061c8c089400180c6040c1bf800f033e006426681d9001204ec27984f10e7e1b7cad995bf013602e407b811901220ebc84190651bb20ff422e8001135d044e1bf873e82070dfc2b9873e80cb037406f8fe480c71e6c007c51500c6337c031800f0d8a33845f14063801e1b7c03194431b4e10e2031c4870a2a003c8908919001e1b1402e819d00c62f8c1058c09192205140324063801e0064031819d12321cfc89095c281d3186c315845280c7145437c86c517c601766578326801f1454007403d8d9656ea007c00f009a017400c851900c60e840d281bd036e07bc131803c80c7146c28c800f01d2017400c844d022606f40df81b700c62932007c0e900ba0254074805d003210cc842938b1cb240547f78d731dea0854007846f11de00d4128814b16d503a600c80e880c71b1437485fd120a018a074cf9d034902b619580e880bb044c36f80191f3a01740df81bd036e02b4365873725fa040a056c11300ba03940db81bd009a3e7436f80190e7e1c3c28c81ef015a040e0af83af1d8a40e4841900901fe5072056d38d25fa02b4109917505aa032a02ec1131f3a369c36f8019022a017402781bb027613cc273813717061a9409495b3238a1cdc59292fd02061f5481c90091b9e3eba094c73f0e1e454428c94bb060207bc102826a80bb044c08a8f9d0dbe0064266812920be149c337805c825340e47f28ec52106402412983150251045608981c102c61b7c7ce81b902e61cfc36584cd01ee07c428c8155068604547f28ec52106393c804905301b60e3c0a28fd082ab10cc2268527013208ec5dc81552dc20b120d8d55b2562129c27f4099a53a038404c417382263254a1441559bb23b1483290830c22393a08ad2a129b613fa089c019034903de8408feb0cde4242074ce4f2dd63b12056c919123a113404cc3a92ab500760eb84ed03b900660cc8515003a246400c809512324e3422686c5253a192c15383a9056102561d7908480cb2ebc61c879d17a1007628a81990032007439a81c50366146428d8065090e0e8407b8a43075e0dba032c57323321cd40e286cb253e259c1e0807900ce446437484ff0bfe129c14e401d82f20072031d2b109fd01766b88ed11bca395c80990450922017202ccd731cb2379c76987db1095007628d85190032007402c804f038e06bc278819901ee020c0318433194602142fe93c280c7028c10a40598326007400c819900120cba00ec519032e0064ab184872706))) (q (q (ReplayFast.packedGroup 6 0x1a7c02f83b523fa163c095816b18fe30140ca8bc4833317742bd86e100be0ed434a869f0d3616c40cc81d784c21d6a0ccc0790332175a0cac05f0b62246c4a483b912c101e6038805f076a189c30c819503ae32e4286841b090201e413185d70342114c24541d7832a01c434d857b0b1e0d2c89081d701ea099486582ec83af17742bd86e100e2065460785770342169c113816b18fe039c0eb457b80e21a542d885b30dce475493641958aee15ea054c58300bd01c60ca8cb9281e02a403884fb820a1a6c2d24071832a01c402f83b50d3e47f465c942d187a017c1da85b1027e5102054c195197250b405485ee832b1a6c27d815d032a04142d2c34b0249065603881a900e213ec2008577032a169437081d68b9b15a404f41d78d360d2c607815d0c52186489081d724d20a920ebc6290c32173419181d718d60a922e6c5c70022314c2f544fb89f601c40d644fb981e17bc97585d50b9a01c420085770bfa13ec0288bc489f74bac62984fb00a631f407c861118962fa46008bc718c1184602f910f17d513ee66984fb19b517f6008805f076a327c5ef8c3f17f6176c12787cc8bdf01c40d345d78c52186415245d58dc21692288c8bb11120de4484433d8b9a017c01c919f03da2004616833d0a2101c62ea81970baa01c465c942d01531a6c1a59121015101c62eb85d50b4a10042bb869b0b6e1b84607834b224217742f78c6b222a01c22f7c5c7002248242f5c5bb0bd5171ea3a85c68bd7017c01c81ed18611776607955e8baf06842eac4010aee1752200c05f07fe100465f45d5802615dc0cc857a8ba31a5434d805118d64ff41f145cda8ca51ba009c05f19a6330c5f580131751172634a869b064a512c1f1433d80be0ed4a13424d84c6575a07fd3750a1902a6008805f0b6616d46698c19189a322c6018401049a0cf407f87810152527426694e3196d13ee02f8039286e1004008919f1002144427d94f88b3b166c373859d0dd5171e616814717e516ee024804717ed13ee2598bd28137307c5f9801100be00e4a1b874f0f3e5c0c04d414589f6308c0a28bf289f7050c0a78bf8862b40fc2bf904082db05b418a84fa8b0f2cf4262440f861e0a8c2079147043906267d281891d690b1e8fa82c68b070fdc2008cb485af101c2029054858f489493b423b85ae0b1c11d8f288823000400343bb85460eec154406f95361fb446e841100dd13ee18c8f9e82530ae409444c182323f4c7cb82bf1b6d0c4e27d82250985052e3dd83131d4104a609484c113e615744ff41358296053c09a414b9e56052c707436f893a13ea04bc09706dd116eb12839e81ab035422d932a8afb2b3455d8ae715be45bc572457b80be2fac60c944719a513be09d813306a5115e27792108017002c22b845b1ba50dbe7d5836f028e37b22b6c0fb125d009688c8025089e01ec91c42d782a20b5a012c025089d14fe60a82a68a370eac93340fd8a361464041401981fa00621d5c5f707550d9e1b383af160d143e202850e8a77127c2624531a052135c757452b80f22f9a100c64b0401149e0b2852a89ff153423c88f089e744f43028c7489e34a5c2c144ed8aaa3044b4644eb8bce0382250c2d3094113a624c854d0fed139e1c6919689cb107478444e38aa21356859868723350f362fd83cc89a7134c26d8eaa851f18d414743cf8bf60f3ca01421589320852263cad108da2afa257c4af0aba156c56744afabee2b42253c6bf0e8512868e183f2892308c4128421f8ab21bd432c821e88f7147c85c83d117d911be332951e88a34c4c050422b845617e4933444b82ae043a222c6b70d762c6210fc3df0b5612648d8899b07ea202405d826d1052087c16e4441870a297a21cd01f203a135475344318cca08c42f244178d5618dc3288416885b1aa43558a188167192c05940578b52015a20bc55f27c107ae0f5880887f313542698ebe87eb109489a966a87c31284965435f871a0bdc5d3835f0d8e48720f5c63903d5003e1ef800e86971a541a5421f843e44ea1edc6ab188d0f6636193c087671afc17a884e87530f445c743a18ab22d3a1c7c1dd064a0762102c20517b10dfe34c86e886eb2644849436f812e3eac7064367875e2b642358ac686bf4f4417b8b9106e90d36091835286971a8434f8bee868701fc03b848e86732bcc544837914350cbe2638b7e86571c5439f4327842e081a049c64501250c1e31d86a708810c0e1ed83d901025252180c6ab05e61c2a16bc14705ad0b66015812485af054c73342c7829e050c74f42c59bbe37642bf8d9885871a5c26142b182a24682156c64b081e462c229827b04ee322214ec641090d0a5e36a86a484a31b0c1d6420b841634a2046c3fd20c5022e046808b1039090e8268f54847b12cc3fe423b828a39ba11bcb0315c20ee456042158ca2580c29c41e5a6ca0792109c6f711c5084623c8c4483cb07945ca821115d62a345858b09160e2b4c8ae886d0e8e540450f42118e7e459c0f28179090e06a486093830d2e106c373420d8d2e1b9a105c57f1acd07a613b803083cb1cfc0f2873f03d107de989926883d347ac0b941e59eae42342bd817283bf03443b841c9a2d64b8a0e1c177035106c62d48635106905ce2ba909282bf2c245468379143d055623584628257017c1da80b9064d046e83b90970baa3eea083d4730235) (ReplayFast.packedGroup 6 0x1682200c517000d0ffe26c84cf1d990fde83784d11d850f961e8927887c71bdc89743d581a2037c23242a98a2e07cc15443a58aa213c21d1c73b0ad64bb21c9c6c5093a03fa084c47102110e2631b899e82d30bcc355837902d2540213dc6530e9507a613d81e88697111c2218100867b07640ed839d01950cae1ef8012863b0de450e42f585ea2132186c44115150aa62b4885f0d461b4c09d83972c3a0aa2182c38713910c061c396350d0a4532154c4a9045e0cfa150c55913010a5e40391ca852705ec3a24289a152202c43996b084e31944b40425d8b56196c30a42478872134c298423d8d76003a037c7ed245609a403740118022115a11bc011089508ae0088296844f0044144421580224fba0a4c0110291043e008810e83db00445f1412d802204b20ebc0112dc906660088b76832b00448754187802212fa088c011022105ae008831c82ab0044a75410d802204320a2c011260d04fe00889ea826b00449e8412b80224d7a082c01122150406008863081ff004435240f995ca576c56d40f7a2825ac2073c3a307c9038e4e4838914bd036e35586a71441030635586a7146102b6129941a81534554abf406f80de48aa053c55b0429026e1bc83008123192c23d407d8842055203cc0cf0ecd01c628c8c2680c71994115405f882a0f5202ac6bf103100e606e82a08027156426e4011802600e4033806d00c65acc00840398072004402a807900fa063c03884b10026014c07c804d00be32dc5e58cc317520e8c3d1407180c6004c029804d00da0044038805e80fb018c009806d00221a5434f8a7d035631440da853c80f3017c031801300a6013403680110336064453e807198a2306465b8bcb19861334224403980c60164009806d00720042031c01300a6013c008805f0152018c0cd8cd3196e300c11e8bea80c71a7c02f83b50986004c313861908a648d4029804f28f60652009c0630022405c009406380c6075c00940638026004434a85910b39004e03c945b0022018c03c894d00e2004c02f83b50b62326c6458cdb189a5b9c3ba407980aa004c031801119be1b7c2eb805f076a1a5434f869b0b621d6c25d80af0336064459680a714fa04dc59f407181fe018e009805f076a1a5430c80630dd632e409f8bbb00e257a489f80550656326c6618bc5073a2a6460c8359194901c602f83b5027e186434d834b19720044314807103360aa2038cc8b00be16c45f5942d1ee65102031c01300221a6c1a58cdf0dc2018c6698c9b19b60e4c02f85b10526066c626890d17d5018e370805f076a04fc34d834b00f101560f980108027004c02c80110d2a188402a80710dd216640cf8193033a061c07b80630e6e264466c40638d2a1a6c031407181fe004a02ac01300b2004420e8039833a29f407140138022017c1da86270c32004c01c92370b36067c03e40398022004c07986950836245c67286ea802700440ce80390026004402f83b5027e1a6c1a582910b62067c6698cdb19862ea45f596e7086a12cc59540138022067401c869500aa1bacaf48011227e0a5495e869b00261cfcad98bc500c706fc0dd83e280ab00440ce8039002221140b0913f052a099c3108629032617242e8941328a20b7201cc0550d2a1bb40cc8038802710042bb801280ab50b401cd55f033e004606d812b00c6337c36f805500a202b4029804f028a516c00880e7015a0514611809b1839004602980e700be00e4021804f0022468202ac06300e2036cb4e80552802036c048806328b6337c36f812b0b6e16d40608121015e00c2060c05f076a32ac01c9121002230c4601888d29d902b6056825504923152056cc8f048e319a048c06319be036c02a862928b602b441c8090815b04ac06d945b00aa30f4350806319be1b7c02f83b50d2a18a430c85b30b6e32ac0d381ad25d643ec626813518c600444c9407180c6337c36f812b01b601542bb85170a3e165439d858d00e202b41498bc5035102b62d985b52c56554c8908105002205148bb83a5241202b406040718c4e1a7c2a0810100be0ed409f945b00e104ae03180ff8dc6337a06dc12b01b629f402a85b101fe01542eb40ffa43e12ec09080af1659036e0318cdf0dc61b7c07f805f00720ed406d9121002230c466d8c03080653b207fc05500c61b8c02f85b12882326c645830517d501e602f85b100f103e602f83f707fe32ca02ac5b30b6a018c02c962b00be00e46188cb700aa012c1fb8cdf0dc61b7c6458cdb04aa053c8d040ada86e017c01c81ed07ee2ff46418c13094a316a03cd4430159016628b805880e3017c2d89441095e313a031c06300f232e407f806328621a6c1a5807080f301e46078cdf0dc21a6c1a5912102ba049407c822702d631fc5ce80a90b8e00446698c4d19b6300c65b830d0f025272113cc310802303c031805f007216c402a8cdf0dc250c46698c4d19b6054412785bd04e101e6031807903af04ac243419980be0ed434a869f0d3616c40eb407d88a6121a03cd43100c65b2c038c05f076a04fc2d8823680c701c403c80631972143403e84fb00c632e4038850d04c6120403c86290c32066497582a68333018c65c80710a1a09741208577002205ac2dd8c7f01520cf2031c06302ba13ec03c406380f201c43108629033203d413282ed044e07149fe806305b9089e2bd807100f2)) (q (ReplayFast.packedGroup 6 0x25d44bd88ad12ee256423d8795065e05141ef889311863af49a881688027174c00989a112ca26141c486ab1135004e47285ab00ce01b435d8499002626244588637065e051444b83db1189004e1ef86bb0cb2109402190272cd6004c404880b0a0e14143f4882910ca117c85f92af08e211cc12488770be5015654e88a10ba6014402787d711b20d6423d805512d211c44ae447b92ea11c44bd4359934211c44c2405591e6014c026966b100e1fe402a88cc86771274878400fa57a0084225854b1352263419d85d3134615c44bf83590ae625044b684250fce24cc35d800f0a06248c2f385e912a648bc4cc435988e2250219dc73f0043112c19d83590e7a240c484854b235a21b401085e70bd223e423d856511d911ee26a925d11a248bc46f40218a9646b44368871105211ec476925d11be24f44728be5004111ee2b088d9217e23921acc44b0ad6244219dc8d911fa112c2e9854b00a6014402789110e7a0d643618909120617942f186370c46179c2fa86e111f21a9c23d88a1153a0cec1c082f70a22040a23dc87b22fa21c4406929d2afe234222bc5d311f9112e46c8053009a002a010c65100425764b008937125221b448a8747111e540466b88bf06ee02e413c844d07a24cea1acc6c320d90c6e8fd8708853b194cb20428f8a9e46c2005c00b16b909460d4962103590886b278706832b196c0ca41d58d7e13a20cac6bd04420c6a0bec1790ac615142a186230d2e4f12052c47b014a0ddc2bb890902fa06520e9c5e9051d06562bb8487032a15c42bb8487032a02940e98bf115c9074e0528adb1592263caf28338832b0294b798195257e15dc2968adb0aae09440bc873f1de2421c1ac856f207e074c0ea81c11d9237747a8829d0912422c1cf878b055e1daca4143378ec208aa128c46b014a2b220caca95014b09441bc8a9308ae32342888377014a06545e440a584a20de40528a84832b05f40ca82771749029631b8457191a0944355837906ee112c0af924910c61f7c40690cf129e55fc8ca80a5076a179c16f82a3061e120419b86c928064fe219bc5e728060cda240c5e703fe0864aba8336832b065424044858ca610842368464890302e495f848523164bcc9f9445784a20de43558a8508ae2f2415e847b8896057a15ec63f0cba1bc42ab924910c6216c3ef87e9214e433c91691850e320fbc15e86852b51115e288837702fa112e1bb856503e655f4ac481792c5206a40d384ad024a554c03f8bdb0b3d0d8e79b81911aad09460568a1d144a289c128888906c6024c0af436386ee15dc39f817d07fa2f22128c251143602b4af28a1c84a3024c0af8a25015a28744448377142e05f43358553090e15c484040ad942e283451380ad2c8e4bbc51240ad944e024c0af854f015a286c2b986fb11120ddc51282510c6e260450c851515360e4c4a283e1026e52ec0f48838815b28344418887084a1564049815f107620248c487e9101a203c51286370ca619ac070836308ca19dc2c08585081209bc06885070159104e1bb871302bd0ff6243885482fb4afca9a841301724dd4a04817d04010d8e31b86f507ea19fc1c443218a425a5a18ac3151e710c4e24e831286330c8427c41398a2a001a006c6d3236e08d484f8665276e0a041f4800d176204e498740c386c6030a14ec31107360a7418c415782ae53321e3c15d10350c660a1932e853b1df43c485750a5a1222149c0cf063109ce36286ea81c7038c58041f9895e2c042ac8af482f707cc2d04009801205261bd847a801305241fe800882930bfc0bd926a80130dec004918d0c961bfc0fc90af0292112a0fcc0b906f609e499d81f900124634325817f00620f1c14e844e83f30dec004914704f220e48c6825f017209cc0fc83c103520f1c149444b86f602e413c933b1072463412f864b2cda0bfc004931305da049407893f103460f1c3a243fd84f20dec05c8bb7267509460498a15144a11b4329863f0846220c4438a1f0a9e27bc55b87e51022210444f84650b0a5934b1f83fd01a205440d8c2532341024e95e8a27144a06c4514809304a22872049d2bd036228a45138a250c6e024c21695e5018e286c1c086b7142e157c9784251a5de285a0d8ca25014f10046054093ad062874225849d1436115c514855b036228540498a23235a21c451280a71052288c51096ad142d029e91785e717ca285a049c1b1142a4af451380a71362024c31b8a2483635a0c50e844b093a286c22b8a290ab64af451384d51449029e332844b093a128c34e8889027e09441188b408127112c24e8a1b08ae28a42519683143a222432f87bf126e21b450a87470362024c053447b82ee4e7a053ca250896127450d845714525a0c50e8a17084a029c0b3847a8127464c1e88093168111ee95e8a27144248641bb953e8363197c3df8871101a1fa42ad8469144a285c33884252246179c0d8922f1441112e2258a2908af1cec2b59683143a07cc94f90df2c5a168c5118501143611a43f38a168897147c26183b52d06287495e8a270de2289431b8651089621c4436881f0e8e285c212916f142a0f4451086a7243257c42e2837704da082441c444bac02286c42f8a030d72549450b44498d7258e2223c5170d8a15a427c4443941228145059179140d11063338732887347242a1431986323204a5544358ace) (q (ReplayFast.packedGroup 6 0x89c4208747055a11e46658ccf0c720abc073903f05961084855835706b640947788295032611640e592a685972b6ca808a16855b19443298adc844f0b7c15640e788f2334415782df05960b346ee845907de089c20f80e710820ab68ca963f0ca22b72073c4790c721f7421e402188e64af417582df2b1a1e840108ac915b60abc16f8b1b08d618e4329829d108220fc42487dd0fc61d24073854f077a5682073c653000e18e4210846b16d25a844359691245a227c5c08b6307de0f7421d95bf076a5a5c15640218f425634b3982af01ce18dc23d81eb09020a74420883f109220143ee87e30e92433c1f784850042154c5744481959e2b445aa8379142d11eeac69673157a2ae431b829d10821d1c5e4892519ae28b2073cac703d62b6431f80e708c34eb451240e78c7e0abc431885b10ca1f7c3f491890e92433c1f78afd004318fcb2a90cf084211ac597883b0a9e0084b3384650b0a1184a2f86590ec6039a239cb07158259cc22e815f15a60b7c329846d0261117695e8b0882bf4af40af44599ad60fbc6ee43e98da20bec07f42dd84de1eb2054c639015249c215ac4210ca618e43ef87e9101a207421e922d056a0a7211ac665046a427c1c282dd07d2032406844578d8a5bb222ac5170b3d045e08b8509096d114637a888084f71bd4212827a88974af458f440584de265210fd2bd14a503960f081db01ca032a0f5c1eb0e72112a0f5ca95080a1b042258a930c7e199c228854b0e5a1e845458a85043e59ac0f58a9088a31b04ad9444b880a5974929839d237a2a442b88a8d151624cc5424405ab1a2a22193c51d008508a611483268257034409541a3820a04440d143ff8aa2157459143f791fe0a8c12b833487eb15c48da43bd87de48b21d5c10502490ea60bc89788713082488b88a52a750e1609d958a86c71014204906686b30f240184345809e04fa19dc26f0b5218ec850400f820a4cb2006c00f0019002600780088553003c15441e9801e07a2197c00f122d0b6e0078586858f003c28d42ad801e0eaa07ec00f01f9024600780908527003c2284223801e0ea210dc00f2c1d079600781e483eb003c1564107801e041a0f7c00f043503b600780ec83cf003caa34005801e00120ccc00f03e902ce00780b280eb003c03a405d801e01720b4c00f03dd050e00781988203003c5da40d1801e2ec2067c00f1755007e007801e8187003c5d040bf801e2e7a051c00f173502860078b948107003c050406d801e2e4a035c00f234d01a60078b7e80cf003c5a64053801e2112027c00f168101360078b3c8063003c0184043801e020a011ce750afe3b22010d4250a6a108c55e40139d123eb426b8fb4801f008401188e50ad2013400780210026014c02784f70b2e0762011c02100ce010c46c855f00464574436880511be159490a88ec80cf013c009804d03b2010c46c855f0042003c2cb859b00a6013c84796e320ed008e01180210026010c03483551212240c31b8651065e22242888c0d00ce228447286d30a260cea034c93d0042147c01180130086003c234806900d6242445d890311ca18dc32886b724d642bc34c82f707020d4c8a686ed2cca21c2033c6b725164f841c0854b27d9008e010851f0e7a008a02ad0d30e3101461ff83f680270154028854b02ce010c007846900a605e40bb856911b223b445d88e50cba54a4212883d10120e141c387e9114221ec22f909f00250156028854b02ce010c0bc8177117623b44798067101621cc02991ad0446205447e83871142427c43d405180aa078c0c780510366014c026804f06c639048218eb32066371404380cf01f6050426d845d266e02fa028c055031e06440218051009a013c0f9817911e623b42a88fb71d9e378c6b78e55010e0a4a02ac177117605e40b3805480cf54a446c4055a6ba0e04007806700da23b4247857700aa010c026804f1bce3d5c8498ed301a215740a181e70f1a1d9406182da80ab010c0078053009e165427b88e50d6e4aca021c91100861cec0104043804205a4488402380a60144011806b00da1c4491282c70c2e11541064021801e019c036848e801f003c01089031222010cb2d890900aa2344abe88ed25de236202ac053009a015447688d90aca028a02ad16f11b1010e0108911001e240c02a8043244a2422021c0211222240c31b832f00860404476432f8d562222080c8f30042244495f88d1057a236202ac8f311f218d4b2d8909008623b495f885511a1010e8b688d88043236400781690202014c0268de70086240c02680530146015401088f308e2014c834804d1bce019c0358573073a001c1768fef10fa41fa0b4c90302d2001c86f416980a6013c2b3951c820304040a2c38123810406481810110f6051445d826f0caa18dc1c087350d8253f447288ed08ae16ac46c86f107e9051648483810d82222a080c3810df60ef41a2866704ea040202ac04d1bce014c02796951d85010e81f8459206900860268de700a601447d684591f65004e1ef88fc801f008400787010e7e112c2b8844b0e5a00842a5806900d615cc02a801306220d4a009c44b0a960084007872d0ae6015439285d300ce01b4009893f114e24c449d892d0c6e0cbc0a285ab0d76126444783db117d004e225854b0042003c396857300aa0d0439285d300ce014c027806d0026) (ReplayFast.packedGroup 6 0x422146ca7314f629c45318a772e120a3229ec6f125c9115e95e84568a774af4b7940a5a57a0292056d2bd0159110e95e844281f34af407c4531a57a15f2294d2bd23cd0ce695e83388a434af43e3451da57a19ea28dd2bd0f890df695e837c8a234af4b03450da57a477a282d2bd170913ee95e8b1089f34af456444f1a57a29a2270d2bd13e9137695e8a0089b34af44e944d3a57a26ea268d2bd1545133e95e8b44897f4af45c444bba57a2dea259d2bd155112be95e8a12895b4af455644a9a57a27a2252d2bd1495127e95e8b1688734af45c3442fa57a2aca1c7d2bd16dd0cf695e8a9486074af45a842ffa57a27f217cd2bd15b50b1e95e89e4851b4af45404285a57a2c6a12dd2bd1695091e95e8a5083434af45134161a57a293a082d2bd15c9031e95e8aa4801f003c95e958902f21cfc2b88542801f068425580c7095a07a435186d90dfa1b8c082800f02f202fc0b081a50536081c12d8157071e076c1678c7682c34af40d081790a8a188c05f84ab095a07a4351816103e605c4ae6873e83434af42b885650e7d057606c8b70820b127c29d819703420574082854701da49a414641ff85f202fa0b8c81b2996081a018c2ff0061031e37080c702e207fc3d0824702f202fc2a184390a8a46d435195bf0c5e0e6c1634247ab4e5c2a0ffc57102e34af40b896830e7d05c695e86d90dfa003c39f817903e6069a063c1790db2031c082857102e1041637e83c7020a03b49964171a57a1cfc2c981a6818f1b6437081710a861514a5e93eb095a0a14311932d03fe178484e833d04324af439f82610142029437183030bb6031c95e8381064a091c57a8b5f16b245e45ad433d8a8a10bc8da8261064a0e6c295819106790236203840901190ec695e80a101490a161d884ad0509122e95e8afe84530be4114448985e61bc4437886d109e1d1c301417d8e7605f2240d61510c620343f486370a9e11c49ed91230d16257a0e5c1cb2e0111ee95e8af288e705fc935404b88fa17b433840478096011c270446b820a52ec07f43ef84be1d8205ec0bd07de0b1205ecd291ada15fc05e4383a1021cb481c410f82b2043a17dca85138a0e0c52c4137861a2c02037c1f1037604dc099806f0249075e91587ed04d20d32076c1d705f60be407644518b56196422843d782762a6a1e4c6f3214e4b443aa43b3860a2a2a13dc65304f60eca118d623278e08c45d1412f83b60774890812e86571aec19543278c6e1c0c432874910c620342388553053a5934b43858504a6102428396328077199c979803a805b00b409083d6820301340808123024200c402683c909864fdc193443b834e06a489095ce881f05d4ab843e78a26001a1b6c369253a02e4226842b084e0db21d2c62500ca521c15343858caa194c4d942c7a5a6081a03fc6c30bc501ee2fb807f00f6199423782c707ce08c4018437f853a3164b264373806a15b2142c42f00610a0e24c83a485034a7405c828c8457275411589bf0d72452c32e89c4845708ac140855713890a064e5822b0502271c2af89c4850308ac09d89c50aba4cd44e4422ba30a271210ac2150d8e08ac37640058c5e0a141418004846b08d41c2909f04fa0a0417d8ba286db03440c343378d6a254218cc86110de4a6214cc7ef0fe6429c4309298844f343c68685791a25079635183188253505419f40b7816e09e41b981f3257a0bdc0f28395072206f4ab2873f1fde1a6410290931bce04a47dc419182c2206a05bc191016d079605b8191263d02de05b822703ca16640e141e584f202dc113852923064f3c151881b03c9089e05b9517087609e495e9183279e0a8c40d873f03cb05dc1b9829906fd02de13c93cf05460cdca0a836d06e606cc13c93cf05460cdca0a837306da02dc21d81c5044e167c54d81e4866f05dc1518279273e0dcc20782632b5902de21d92bd016e0cdc23586ef0b361cfa235c2a3279e09e419b941506da06cc1b94337816e0cdc13c95ad08e50cde8c1846a844f24040d640b784f202dc24382a304f202dc9e782270b420cdc3518472866f098c37f8336844f106c131822688e705dc1b9443b861e0e5421d446b91fe49d40d6446182162b1a22cc0ff097a1bb221dd5e125710f461e88b490a9a2d0a1e8c5530a9e2d9a1ded22f07a2190c8c9845308364e0a047c08f02a22f021d9c83f0ce9088e21482230a4a49821c4c6c10dcd0d8e2f294df0bc10266549809916390d6e2dc838886af1bdc1d941178d62045a107c6f717b90096107802483eb02e40fa4235872e08d218bc3fb06c508a613b8228852b09dc29f402598ee00920c4c5230a4a010a0b6c16d0311052e0a58294859b297c52c855d14d50b2e349869d09f10a567d1814b1d660c5c7fc415582aa4cb212ac4af15b9089e0cc94b282a7054c20482552846089a033c25f00cd099e20c859718a10966133806a844f16ac2d48255081217c2073c25900cd008624392bd2ce611cc010873f01ce2b1c11391ef1541089e95e8b1b15b2089c43187e90fbe18fc157846b0842433c1f78b1d0cba155c23242278c7e1182073d2bd05be039c1138863101a2b2431b829d1571089e0739673257a2a0c56495011429039eb398227108220fc3f180e7150a1f7423c8639055e0a546ee83ef219d0a56b3980bb090a153c2ab8553155e579455540e7a57a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1ef801b206a0e242f390bf104a20ac89e88050fd6210c03a8fef0ce61804302863508ea119c28282bf0b963eb4375805329fa4ccc1948f4909760c4476191ed27cd01d630b82b705763eb46eb806998ee0e9200dc735074612fc00386c10e66185c22091bd29260fcc1f89379005e0b64377954f0a0a17a400d405f807e1cd436087330c9a11048de83a3208e01a42f3805f07be41d4a4983f305a6379c01786ef057e553c7dc40698d7642549bc907507be2d3c03485d9056e455c3558a3280d320943a388b31465017e2f38b4f000e0e2201fc7350d821ccc30b92ed0a9611048de83a3007e001c03489f913be0f7c02f90bf10561fac44f89d900ea4de483a4075a14a41e2038d29300e101a603486c108821cd401f800725da152c8de86e70bce273c038c471047a13cc85f40698d821104adb89c1007e4bb48de89e100d226ca036d265206901a635d82c705e6540435584e90ae2277202fc5e7071100fe360844113a100d6b0f81a480430be4b49848a802f011450b400583e6405c002851900d2005c37180050a321cd40108053238201d404c9046800b00fc0028ac1007e001455e80350a02017a034c34f02d1017e0f18ac715961adc2aa83af217500163718163000a2cfc628841500e202dc3718035000a314420a8071205a021c29d4005807e1b7400286e30042058c8d7805301a607c40b4806904c24e5c03682a3026602bc02f88030992013413b817080db1b8c0cf807100be186c316806c81a7005c8e040878dc6058c59f8c51082a01c48168087016f460c1a9408783c6021c19c841309da25cc5714087850a0216082847b04221172038c19f19450166294833c807f016462880b9007d016602c86dd0dc600848d786e300a6008404240598dc61b7495f8059004201c4390805302d20984140407182c6436c59f8c5117721054aae85de80b300d428081e315e22c745838afd088a0a0a024caf107be2b6201ac6e3002e46f400386dd0e6253f431280350092557420a8053231501265788ad9160e2c5457e8933158d00d60f886e30dba1cc43128617002e4bb40dd8441033e1b74371801700da172c89f970b054e445c094402184d207c4024401783e200d4371902d00b200140dc819f037a058c0e08193002e099459f8fef096252f40108de91daa396c6ba808701a632c200bc0431772106420a803f002d00d6371803500e203c47f740718dc600d40b1807124d23fba038c6e3006a0e5c9be8fee806b07c416f81bd02c607040dc86dd006a001403880a5016e0c441cd832302be396c6f48ed51f7605041b240b78322532c075407185be0ddc05b4035838206e40b186dd0dca0ddc0de84cd0a2a01c407e8a9f00d2098407586ff072a56741d58019006903ae1bb95190e62116a01ac053037a4e2c7f78e5b212e37a401a81b900d20644184403584a600d407980eb0372421c6ba8ed5080e021c0a0815c8613396c76a8f8d06125baa080c0b5015e0402187c54f061d0cd6236842110c6216c3ef87e9101a429ca86843d090a227c8ca9185235a0aec5b293a502250cbea149086862f1c7cb40914f157505ee39d85670a2605ea0ebc1d70f4d0c3e1c1908485b317ec1e190c681ef03dcb4f42518e76437c0f983e704a10b5e40287472cf60a3a15ac9b3136a134c02289bc854b02b450e42999bc215fc6ee428d8c720eda139c6a9053212da133c67f25b9095e39d819b8a2e066a120c92b249108c6303886d06f21a248dc90b6830b09e43228073227254ba064c665030a0e448a480c9046108a634582b4807700ec187408d85ae023418b907c836f05dc984419b83e610d2076c17901d9063e2a8864882b71e9c1f541558d52155c324414d8ad258420a5c0f126fd042e376800f0dcd019e0338ecb07f23b3a033c0672112136c835406787f24b32010c991000e0592002c1f103e60012005cbc909f10016005800518a221d40cd8267089a008489f400b800a06740058067285206da033c0050016314420e88750336099c0c7806702161134a14814d2126328c1b58b388217314420e826700eb50a4042406790ea1b8c0428ca3089a2cd46c7815480171b0437d81ec800b066c0c7819d001621d425e81210a46062403a86d70dc61b7c11486fb000e2fc480b816500ce042c0dd83f70546095c235957506e20b4c002406782b621d40cd800b202e1134003819d00ce039c2e7814b066a06ec01d8476829704f40a5828c845350a403ac15b097a066c0c7819d001601d4114854306e908a60ad800b033a066c03a81b7a05a0ec42ba40758a461b043998075061d057e6e0815e8017056c0d981c1001606bea5e82d9017d002e0cd81c110ea002ca1480072ac6042c0b2c3d116f20e845b6410b889a1182005c19b037a070443a8375000e4a7cab182d3160e11341e8810b00162ca20a6d4bd0a86139462841338c3618b415240dd8a3e15a493c88dd081601cc11240d58ca6207c40685c10ce2564c104846905be0a02037c64b0172114c226804f0452030a024c41d02ca010a01bc27300de3d5c84681511da604ec099881b299649a4a0984ef1f163ee47f79095048200dc02480dd08124682037ced3037606bc0db832f099a42348498ef51bce42142bc80d50ed201bc3ff8e59029a143a197c6c50dd60cbc37341d39482074a29fc45d0a06) (ReplayFast.packedGroup 6 0x7a4021878503de19a414a834b03cd010e28f83e126ee04840f482c307961b14363809f032e048c36184a10d821a4c02784b10172192c88b82911036016c11d804304c6041c10b86ef03ce0d2c2c7866905a2076a021c43f0aee10cc02185ff01860334122808d225a446c6a140d3801200ec0499429024d00ee02780b90d8204e401d80d30546080413086ec807704b409c83e10d8202e4078803b026606ac0d981b5289d04ce05c80f10076013c325812103d20aac88b825f19f60bb2096c13907c21b0437d804f0172192c0d681a9034607d40f482ab222e0fbc0c383c1089a09449b581cb2b6504a60278a20824f01a48164119848e17a40b040fd84c617fa011c1d90046077207dc56908a903ce5468a87124e2a22075ca55152e2a2c5428a870d724a5206fc637053a21043a382d72d3e2b7a069c64b01720eec90740c58756069205bc2db009a04841ac84c281672c045458c0d14bd02be31f8704815b001c605409982ee42bcadb801d07021364115886d0e8e22cc4d8403185fa00c2048c20b1ad9021e31b84710a9e217203ac54f05ae461a038c2f92d3e2b32036c14106e500fe0f9803e80d30294152405f8d320792024c6990409007656c805f15c6012400e965f00d215ac0388b1c80d3012400e965f212601b42ac8af0803b0074024873b00da0a1458e916f010d0076024806900e201b42ae873b00ea5adc8d6801d162a08d404c407580e215a4036865d0aba109402f88710fd207cc22a846908be0f7446e8ae280e301b4142916f0cba1574212807510da1d1c03840758cba01b43df8af080e3017c5638071009e2b8a038caf100da0a143df886d100a4f9c0b3953f06ee486458740698e762c72024c07100ea56344e8807100ea01a4ac6806d050a1bc4024839507360244331928715b210943308a9306762c3a048c06900920e6c0488127070215cc37d839311ba0bbc1ee8a67032a2c52048c0690ae62a6a024c49d0ae652d4024407580ea01a2043c009158d020636990cc80eb01c428a927900e201d4a14922a80eb01c428a86c5093a50a43f6826909de0dbc1d383ed098a0d345e7807519c2050a03ac175018a51ca038c06d0a5a017c142816515c62bc456c966b101621949578b0f009e2b1c91186ab144901b657e806917e25a0c8d29429160e2b6424391ef158d01a602f8ae280c30c6437883c9109e216c133405f80d201841aa828500be2bf456c95b5101621940368379015901b6981828480d301b458e80690ade017c14286a92af62b6415e8ac680db01a403082850f4227440bc95c927ae2b1c51283812bbd01a6142805f0d522bc42818069163a2b642a992812b922b1a034c05f00c20a1456c85030aaa125435b82730d520c643fc84df01f625cc94d90c901be457424494dc80c30184034806515f901a61428069163a2a4c02f86a9092e254435c8e0514cd01a6adb8a9280c301a4038806d050a1aa43d0806113821c1c43187e90fbe01845508661030614b4142805f0aee05bcae4878b15062a643af863f245a108447a843c80e32a4c02f857728520dec816406d80be15dc034806d28522a4c0c68ef480db01a40c1828500be15dc35480610e0e21943a4806d154e4324ae48a9880db017c0308571030615dc0bc9605090e2a64776406995fa125c142805f0d521c1c42d9189051e2b62032c3770761017e583805f163a01941428ad900d22bc4af28e0515fa2a4c0228379144901a658e828500d2576457e406995b22c7414286a92afa01a2032c0652bca55f414286a9163a2b645788069ac162b1a032cafd163a299c35c806515b2125c0a2933c80cb299c58e86b915fa0a14549809905e9017e0be873b21be14042b5929f15fa2b6458a819b06562bc2028c64b045a3c14229404f809e42e410c80b31059013e04881212172086402783bc807f159401f404991ba145488c84c2807f05e40ee4023865a0ccc096401b8d561202009c0130e6a2b3c00d800715e1006e009873515e2004c39a86c125da0e8c575857108f618dc57482d7108213ac37340138d824bb42a5801b004601a402480710d8211043998735007e0204034804900461aec2d5801b0c4a4bb41d1801300a2017c032806d26d602ba036d143090e215455c405185f2285c31b83db03a20142009c013036e2a1202fc069003600fc3608441074613049b5814b00be0c5415f8086802701a400986c1088200fc39a8080809301b4011873500921b042208735007e020481a801b00d200fc39a86c10e6611048de83a3010201d47f7814b26d63d242bf9068810346f4a4983f307e200bc040913f04721302036d08d00d31b04a7e8735000e14040118ad906562bf2011d1bd0e6a008c0038b148047006c360844107461b9c01180b71fdd017e14c8d9c8047017c00986c10dce1bac00d803f08821ccc97691bd00d201b415b82bb0046034a034c32903a20462011c06909ae362c74481bf2dde008c01390dc80d3185c6f080691f69034e36084410e6646f403a40138d821bac00d803f0e6a11048de83a30df629bc11b806d01a63fbc15b801281a71b9c05bd40b015f052c8b340879f6a3ecc2bf8f1080bf00fc39a86c1088246f4a4983f307e24de401786ef2a9e44fc260401b874646f4582803f0e6a1b04399864d0c2e4bb42a58441237a0e8c02f84bf0606)) (q (ReplayFast.packedGroup 6 0x1cc0a481010385028e27c8637007e033c7028ac1157e285452b86ab0891011602280a18a9613e4354803f01422afc273959d06ee060452b40a189f21aa401f855d2c123814536404589f21aa401f827102060ddc0508abe807f00740228a8309f218dc02e803e808b028c0228023157d028e55c84250cba028c02282a924e62af2030c3ff1662155c5904045817a002c55d8a83014e0e1c05184f9142a2b044e182f300c22af411a83a90089018635486b7092a155403040bd814603b4005804589f22afc0228ab8814f13e454180a704622852053c54b014e2af40518a8309f22b042ab83d7157602f4593823513ae214c51540bd89f21aa42a48ac6814f029c05e8555164502f627c8a83046228ac053c4f91506028c2af8231003a2b0435b84f90392055455d80ed1459028e52b8a8309f2303450a409d814e007204bc6fb0cce04fa046c7290e5e004a041c06b093d01eeae48366803f158400f4077a85240b2015ca9713aa548c51440238aca007e0f995e5004602fc013801f02f2076463b80cb034a01dc0d74023817e09f4015801f0dfa5a0cabd81792b12076c0ec86a30d2e0b3c1038023024a07b4b29859e804705e4173401f8dfa008cabd80a302f256243518697003e020c2cf807b021d020e051802b00f6594c09e407b801e256a00fc5a30b4210640878397003e08bc4744023ad0605e4011812e807f22bc4e14023ab121a5c37e80230b3e043c05181790a8a18bc3519683039e0cc4103843b053600d2011c6fd014601ec013802b02b2437409e81ff02f200fc2a283310c5e081c01182e680f7028c2d0802721ba00fc0e285450c5e150c35194bd01461cec03d8331040e4484173407b819e0e7a037c3b9086d00b61f080b9009e450c1a3829f07a607a41e5802d05b501ae23886530fd2203422f92912c9901a631b82d70a9e11c4b28405d86f201a202dc6c906c5012623d849f05f221ac27c4043800e50a2012d58d007a52d430b8024805f15dc00c402983f20952008c2f908da13e2002c0b900520014008802f076a113407480430092016c28f848300d5016ea14969d0dcd012619083428087020c190940a805f034c1bb8129005e179c07781a0805f00140088029005e0ba4175818901ae1b9a017c005005202e43259313008600bc00186e900ba07dc94e844d2c3241ec213812a8087004400282df01a60ddc00481290bce0a4c94e841f12de010a017c3e1000a4c4c89f801101a60a440148377025202e432586ed0dce09940fb805328525b0c061859f2c3241ec1b680d1032e07340e3804905b6255c19f81fb005d00460698005050e0b7c0148377001204a405c864b0df604e4008913f26260e1403583b500b612743d382572e0e065c9b5836d253a07dc20f86ed0bce010a02dc3850c6a016c33988410e8e48640d0406b889a317426580f50106086c22c405b8bce17a41258a22808718d42d480ef0ce612bc269820f107d00be989913f023a03c406686ed011a055c04e809703420c1c077824f23a100460698005050e04e437d82910052013c05c82e905d6199c09f842b2a261cec00886ed005e048493a9591068900be15784cb05b6463c1e5834b040e014c16480bd143d004621587d9089a0f2c12c91c702461e9c24882da800b010c01480d306ee04a431a804f0172192c002827500c61994153821d0ec2082488b802f004e00ac21885e100f6179c00883b5060e170c3e8884300921bec83d850b043d01261c983ea802302e4074839306c50016021802901a60ddc094804f0172192c002911700920f0422980e927f217941d68203002249e2024c209076a016a002c0b9053e1e141e98281068e0f1431681e9009a04841f4811101fe13141b4800326c6001402485f904d5010e01480d306ee002402780b900860a7c3c283d3068e0f14316827503d20134090810d022203fc3d384c5023e0da411f8007000604541cf800502da110a021c02901a60024094804f0172192c1049117051601ac02180e70782114c226953501d2107c215842708d2034407f8393094603f400186ed06a201bca14810707320b52083c385020e134c9fd81d31371041e1bb8a0d080a0682001c0030a3e50a207ec37725ee1b9c7f78411123215d44fd96251bd23eec15c82b481cf0ed4069820906ee04a402dc3070341010e05c804f00d6034c104802906ee04a402192f902721bb4b85852b078e064424784cb076a0c1c25281190485010e01480b9009e01ac02d8043041a035e049942880d7098c956940d01fa01ac20d844c80b7016c131824d255a503403584c280b7010c26283c70dd9010e28f85252852206c3744029a34a024c01482df0d861b04363804f0172192ca14804307c24ddc161812302420f2c0f482a7103603f437740438d8a1b04004942900520b7c36186c7009e1b6c0218115073e0d24824404393f6013c05c864b04ea0a9c2ba84a1222e046c51140298d821b1c34b80d30012010c0c9819d2e0e058c00289e30dae3fbc14881ef01ce04541cf802880871b0c36086c701a60024094804f0172010ca148fef0522016c29285230dba1b6c0f78115073e438c7d28d5b1ff63ce48248f7b029e035c2f6899280b71b0c36393770586048c1e59269238e1bba021c6c30d821b1c34c86930172192c28f937707c20b0c09181210796) (ReplayFast.packedGroup 6 0x14e40b38034807f007c24580210896154432b96b1101621c401980f8803f0084225801f2c0a15bc22e82f90aae00fa019c0310a2a0084225880d2772002c1f28052804300cc200845d0a02008408280550916042417c403380660682024c5e7009100ce019825708ba56dc19e82f30042041435880550916125c37b82f90ca610942a795b508e2202440387e908be0f74ac6857309b213dc137813b2be213c427d92df251e127a019cc0b05f211ec010810500aa14fc245402182721c5cadb803300ae0f9427d80210a3a06843579279076a16fc3e8884302f6012422e4057ab6e015424581390e2e00cc23d804f0a3a13ec2d481a11816117424c83e1067a1bdc17c8653084a15640088471047a127c331805b222e00b416f827b0cea09bc42184d9094e54b427840558e2e56dcae4803280a71474024404b8046122a018c0310d8a179c28a80210fda49e4a148457093a012c02991192e19014e24e805302ae111a029d5590c2e5234277814c809700842f3851524f2115c36284fb062608942f4815700fe127a018c0210bce14543f692cf2852115cb3f812324d20f1c01640218bce1becadb8031245e13ec2f4849f0f4e14541c9866325c20484903831f280d00462f384cd0022112cadb8007006648bc27d85e9093e1b041f095bf2aea1bb41f59489222e1034b85861f098608cc22680b10099004617c804b05f2179c010810b0d86127c2f484fb245e002c00886328097140428f845d0d6e11c432980548093593417c4047a45e4a8c2f3849f0a42211a01dc577285214b400c803b02e500fe24383af065d00ee296857700320ab431b803b22da109423882d700ea01a448587e5108205441ea845f06fe52a201dc03b0a5a15dc00c942915ba285c26a86ab0016063c00086b503ae08d456b403b8a5a15dc00c82ad0c6e00ec0388acd15ba218c35480f72552125c19b880d07021ae456b8a59001a01144e28387007d00ee31b916d13022b9a017c91310c6203431b885b2312593400d867108fa11fc234867321aa21843f980010866011454289c5159a482c17086a9092e02e43258a59005e0ed4974844f2b8a107c01bc83b159d00be52c88d72d6a12d425c8acf0a0214240368573027644b4113401b8caa2712000c0450c6e15dc027800501721aac459886310c220343d9802f06ee0004208803d05e6006c52080370bce1b0437683410616082401682df26d644fc1328053053a5b0c1628079012100de31b964d0ce619c456a82df08d259a41048280800300bc00288b3017210cc000402f800a1aac0228577007601dc1bc803e8003216c8c488630c6e15dc37a852d285225bc6b98cdd011602ac3ae877f005e424c2ba8001211a133401b81470566439424d8532808b011402380090015011e27185772b6e50a4296863715ce275435486ad258219541208b131b82179c3228e050d8a48c2022c0990caa05dc2bb95b7285218dc1af8009238249ac005838105de262c5358a290d5622cc12081d50bce1fb457a403d941a1aac01f401b807a2734510801b15a900f6353803f00ba1a9c01f803d1362015c50b403f93821204542403da55e216c43185a90cc61b2431b803d041e27142a7806a807b0bcc957885b21aa184c20f860b277e10941b089c511ae14bc01e8469253900f631b804b255e218c40f8bcd10ca1d2433b831b0b0a0b8417182b0802b16bc2d68c17002a30ba019c44b007e11740058031007e00cc28d8487008a15c4245800b006200fc019851b090e011417c86cd08f615c401e854b0c7224cc9278809011a020a022c39b213655a432682f9238a001c023804909662a44022893309590126003847b238a26942a98503198a40ec02484a909ba2fc449984e080931bdc210863904de22dc30a87eb0909011e2108639085e0e3c17f84390dee09bc2d583df04ba561c85587eb107e20942319195057244ea019c03f00661172022c57117e213440638503134900ce0198031000e15c45f8804508f6002c4d282f8808b11ec28181048067122c01f8031006601142ac854d060501161c7854f099d00ce018847b001600cc211803f00621b0422e924f10121fa4005863909b20be4024866700d500ce005803f09e21afc22e86550932108c31c8479249e13fc4048807231244043ef880d0ff2203c01984370ce219dc023858108060b84283963a807f02b4018c2572b1a136419e845d04de00c40058639073652d41d484cd05f22514288848b08a20412018c03109e100f6210842304b500c601f803d0c4646a4ac6833d06fa00c201fc3112b1a002c31c8381067a0be422e84d90dee1084329826f00622fc408280a521b20f8c27d85ab2aaa127a018c45d05f2121c28d830f0915002e27c803f0062232c4678ac1142a1aac00e8ab9001656341938abc801700c400e8ab90c6e00fc56095b700162854355870510b6435454182f313865b5424095f307022afc0b383f4806300c4565403f806202745654031803a00fc067803f02ee13e402280c10ca21bcc018806103e602841c0838d157e040cb58831706ee21bc5618a57142a06a40d386b90e8602d4091849901ba2af2050d1c1007d018601f8145014500c6030803f0a9607cc0a2837b2cda103c55f80a10062156c55d8abd0a3e470c46e4045807e051401f80451576028c0f9837b0c8a))) (q (q (ReplayFast.packedGroup 6 0x218c2a589872b66272a009c00d00061c5c005803f1599003600180ad04ae000e007800b0022000c0098b01152e017451486ab001a2bd4b318adc801b000c009800d15ce002c0088a9700ba28a435586370e0a218c3ef851515ba49ec4a740138006003400780110c6e004c56f8a1d151602cc43f89c904ea00560088637275a216c8538863101a21fc4e486512a7a2bec8d6854b07ae00a2009c0110ca2002c8b78937159e0044007800d0006002c298916f09aa00645428a172cfe303416640039c0a59cc0098a6b001600440078b0100062c4c514800d15ce1bc4b3680450d462c2c28f8c5d231e089400a8af5013e126403384a70a960a5a00ac51f1272173446e40138022000c06d827906f6002c00984d502ee550c13f80990022003c005871b0599004e0bb837b04fe09e4aa18011001e002c50e8a5f0d56004a001d6730022003c0018e05002a1aac50e80450126287a00ac011001e002c0098a5f059a1352009c71b0131000e1bd800d001e002c5808ae700060bdc09a838b08e6061410c804c8007004451486ab079e108c039864506f61bc4535814905e200540099429000604040cc80b702fe06a200ac6990d661b0c362926b16322bd40b385ab09321a4429b401386f605240088a290d560f3c03986452462179c2fa8b190c9e004c08081992d320d340d64013802218dc1208b0a801b0054702801303e6005400580110c6e1ed442d9189001a55840b384232582429c431800f005256141c083970456007c8b783011509007e00886370055005600580110c6e1ed442d9189001a55840b388630fbe007c85a92c12b36429c40680130aee12c400782ad059a19c433b825303e6008407593e5121e2b7400a80308043004431b801f00161ed4431880d055a19dc16f86710bce0034960800f059a00a43ef9515076a108c037849710c2004c35480930a7a00848b7871b15ae03244e2402183e62c4c07d85cf08ae594c40d400d802218dc3da885b214e003c580800d15d200a4b45400d802218dc3da8863003e003c580802110b6429c00986a90072003457d917b0702010c0f982a9027641c2021c51707022c0418680e302ee56bc0f981dd220e0b9407d400d901a004431b800f160258f4328867704a60b7c2f387df00162b44210843d00864534006830d0192038a006c3810ca2004431b800d1c0a0eca021c00f16022b44328800b00221a1435c896300620b341369545151500e6266800f0016004431b833515a10086008863700161ed442d90a70026003c2a592c116025a2c2b48ae8803f003c263800b08da2b7400580112582152c236846900261aa4b6781f308aa2b3a009c0110016003c0098af716164b042ae96268027002ca1483fc801f0084021800f2b6e2b72007c04300422b74021801f159a02940218a850046121c01180430016004431b807b0e1a218c3ef959b101a004c30786091996326421e81310ce2003c20880d9190a32f446b81528027008c021800b00221c3403d80470702004c0078ad32bd621943a488610fe6218c40680110d522b3c003849524b64324281835715aa152c2c4900714b200e41ec9569148258fa023c0230086002c008870d00f62b4c024804702ce162c50b404990c200443548acf000e12542818357206e0e6c52c404780221c34431880d0fbe18dcaf18a17083e162c4cb9523087a1834098867104a60222021c021003e008c005803f002218dcb5287b50152218c2f387df129e0ed402195b728062c4a021c03f002202a431b87b510c61f7c4a783b50bce5a9402194031605010e00880a90c6e1ed4431880d232a094c3ef894f076a11b4210843d051a1fa42f396a50f2a010c0189403151d010e06c82530ca616ac2f8882f10621f4c8ee8113184a01f201fc653002218dc5708ae72b6e00fc2168240807f2a1c008803f10c620340199194807f10b4924403384a611b421080110c6e1f7c4a7843d080600c42d485ab0b5a0efc3d887ce8063194c31b86f112c6022c16e402180461c5ca1484870129007e01195e500ca002c0088637003e2bac50d8cd710c61f7c0108043251a324c567402187fa002a00fc01f0016121c0108bf11615008642a8bf12851007e032871728521adc008800b090e215450f841715a50046010844b003e11ec018845d0aaa5a34438880d0066002c0428011277100ce00f847b0042112c018845d2d1a21c4414886f0d6e00cc2458499007e011c0d084fb0426002419e403f8916007c23d8021089600c422e968d10da201407c4033803e11ec010844b00621174b46886f0ff2155435b8033020a00fc290818a8067007c23d8021089600c422e968d10e21554019403f88525914010844b003e11ec018845d2d1a50a401f851d10e2203402484ab28520834aad9534807f1b0c11183cd0bea204c29386e6806300c4025403385f220a400f847b0042112c0088047034213ec28e86af01a900c6010844b003e11ecb4982f8803f0084225801f091600c41c091c100b2143411a82a905f2006424f845d235a1ad4438848d00660412018c01f091600842258651007e11740f980fb08d2014c00580310aba0be2018c6390042112c32896b1051221c4082880d006219c2029c1f301f611a42b485170d8a02e417c84250aba4614438886d0fd22014232845f01760f7446e84f50926) (ReplayFast.packedGroup 5 0x2a340048a97003e00440008007150e00145468009152e2a1431b82a104ae2a22004c001000e00449778a84800f00240014005800a0044adb803a800b00140008a84800b004400086370ca61094238854f00d201d416b803b02a21f9442095b708be0f54070829d116a22e41fd81b08003004431b800d000a1c24431885b0fd246240008653084a11c4147854f010e01a423286810a6a12040474001801a004431b80050e12002c0018013001e002c0028011001a285c00386ab11ae234c31b870910c21fcc1aa8003000200bc4e2801b05f62b34137809b092e045c0b38017159e15cca5a813b23662b5c07281e10bd2009c0128ad52a9213f200bc6370e1221943a488610fe6218c3d4854d2d6a4adc864840303be19bc96c82490581004e42d91892b1a2b3c41d841f012d003e50b82f3001a004431b80050e12216c86a918900165b541ae89c50c26563401b400780220e041ce96d513890016005800f0026003400580030022001404e804f1606001c0fe89ca800f002c04e8003009e2c0c2d480110c6e563404b8aeb0856109c24c800714c21afc1ed4007ab1a001c33386fb123e572c068804d0429001600280028027002c00886c1085a003431b809d15c21c144be886310b6152c86a95b31396261c90585ab0fc22982007c09d15a50036008835500b9002e1aa801100ba002c007800d0022002c31b88af138a00ec56988692dae296442d90a72c020aa4567400f80221aac00b400d80224bbc005c3550a762b742128003002200ec58580b9055a14b431b800b15ce1ed44be804110c6152c0fc816703e61fa422a803506d211a405d912108c60f74a8e400b8006004401d8b0b15ba18dc002804f0a3e1aac66b8b1307c2218c2d480d5130e179c2f489d516321b0c237936900c61bb4b85834d02b5000e00195b700260044010805d001e0034005809d143e2b4c35580af2cc6216c57590d52b1a25144e5920b14c100860078013000656dc546801f87ce302a007c00b0022003400195b7001e07ac01e400f8022002c0068013000656dc378805d16aa244c431885b2312003c567958d128a271417d96d5142d003e23c828f0a9e08a2006c0130962000cadb800f0016004431b8a1d15160c743558ad1098e194c0068af70e0a090443180330261004e007801315be00440068af72d3e218c40687df10b6002c23c80032b6e2a2c31b86f1090e2b44660865301be433c07091f90116592a009c00d000656dc00580110c6e108c24383af1982004c00f969f2582216c2a5854f0d8256cc542820f1389007e0098011001a0ebc2438cc10016000cadb8637151a2b4c36087b52582)) (q (ReplayFast.packedGroup 4 0x2ba2009c86d0e8e4eb450e400f80520aa400c400d801200045808651000a004431b800d026e0c1450e82f3275a09d4431886110b6005440690a715be54f457d85ab0d6a46b434683db0a962ba42498080801b004c0008009160200140088ca7001a2b7c354800f0022000400280091602004c653800d15be1aa4328863700ba2874457928b0cfa181c4e486b504da21048db8afa801b00040068ae90d8a004450e86eb0726075c118854b00bd004e0008009160200140088381001a2ba4362801315be2874375849d0fda08c40598269064a05ac2a582ca8027000400280091602004431b801300ba22bc1cb89c880270044354838100120004580800fac12297a006c00100221adc8a6800b90da181c50e4009802218dc00280090002002c50e93ad10c62b44406881f0022000450e86ab000618dc0278af901aa179c2f492f902722bec57b835b053a0b7c016400b8012000456f800b15a20004008809d2b1a2bdc3ca8ae88017000400489c900222b7c35488e711d6001400186370172027457b8ad12d3e0c9c42d8ae921aa15cc02e8a1d2bea0884a91816714be0e04ae2813b03b6188c0284009ab92000a002c00100062a2cae48005001200045458011152e008c079400980060004b028a8a800b000454591a5000500060008005000e) (q (ReplayFast.packedGroup 2 0x1bf40bc80232d121a5c028834301890006004800500020044580800b285200340598a1c801b00040088637143a21fc9d689c910b6429c568915d05522ba2005c00900020014008800d001e002c0008b012d62453435b8ae90a2e0062007c00900022c0400280110c6e04dc182800f002646b4b458afb046a) (ReplayFast.packedGroup 0 0x7400380030002469495f80b90852)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31345 : (runProg 6 (evenMask 217) (s31345,get4 s31345 0) p31345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h90 h96 h103 h110 h120 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31345 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,Z7710,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),Z6214,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),Z7070,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4258 u90 90),(R (R Z7837 u46 46) u110 110),(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),(R Z5504 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2052,Z6502,Z2052,Z2052⟩,⟨(R u57 Z2917 57),Z7213,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1282 u90 90),(R (R Z5631 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2242,(R (R Z6744 u46 46) u110 110),Z2242,Z2242⟩,⟨Z3158,Z7404,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z634 78),Z4646,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,Z5830,Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z6902,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3427,Z7546,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,(R (R Z7755 u46 46) u110 110),(R u65 Z26 65)⟩,⟨Z935,(R (R (R Z5346 u32 32) u90 90) u96 96),Z935,Z935⟩,⟨(R u53 Z1874 53),Z6302,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),Z7096,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4320 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1122 86),(R (R Z5538 u103 103) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u121 Z2117 121),Z6577,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2943 121),(R (R Z7244 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4488,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1370,(R Z5655 u103 103),Z1370,Z1370⟩,⟨Z2281,Z6782,Z2281,Z2281⟩,⟨Z3237,(R Z7433 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z695 78),(R Z4696 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,⟨(R Z2503 u110 110),Z6953,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3500,Z7599,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R Z7790 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R Z5389 u90 90),Z970,Z970⟩,⟨(R Z1950 u46 46),Z6366,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2784 117),(R (R Z7141 u46 46) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z304,Z4382,Z304,Z304⟩,⟨Z1152,(R (R Z5591 u32 32) u96 96),Z1152,Z1152⟩,⟨Z2177,(R (R Z6657 u46 46) u110 110),Z2177,Z2177⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7276,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4548 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R Z5719 u103 103),Z1394,Z1394⟩,⟨(R Z2342 u110 110),Z6823,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3317,Z7466,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z5222 u32 32) u96 96),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1738,Z6062,Z1738,Z1738⟩,⟨Z2582,Z6995,Z2582,Z2582⟩,⟨Z3591,(R (R Z7639 u46 46) u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,(R Z7817 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R (R Z5436 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1999,Z6430,Z1999,Z1999⟩,⟨(R u53 Z2822 53),Z7188,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4433 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1189,(R (R Z5610 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2215,(R (R (R Z6700 u46 46) u64 64) u110 110),Z2215,Z2215⟩,⟨(R u124 Z3096 124),Z7337,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4600,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1472,Z5760,Z1472,Z1472⟩,⟨Z2428,Z6861,Z2428,Z2428⟩,⟨Z3378,Z7504,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),(R Z5263 u103 103),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1787,Z6138,Z1787,Z1787⟩,⟨Z2661,(R Z7030 u64 64),Z2661,Z2661⟩,⟨Z3677,Z7671,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R (R Z7719 u46 46) u110 110),(R u1 Z11 1)⟩,⟨Z864,(R Z5325 u90 90),Z864,Z864⟩,⟨(R u4 Z1838 4),(R Z6232 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),Z7075,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4264 u32 32) u90 90) u96 96),(R (R Z7843 u46 46) u110 110),(R u1 Z180 1)⟩,⟨(R u86 Z1105 86),(R (R Z5512 u32 32) u96 96),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2078 u103 103),Z6514,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2922 57),(R Z7226 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4464 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1305,(R (R Z5636 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2255,Z6752,Z2255,Z2255⟩,⟨(R (R Z3182 u46 46) u64 64),Z7412,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4660 u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1571,(R Z5848 u120 120),Z1571,Z1571⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6913 u46 46) u110 110),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3443,(R (R Z7562 u46 46) u110 110),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z7760,(R u65 Z30 65)⟩,⟨Z945,(R (R (R Z5351 u32 32) u90 90) u96 96),Z945,Z945⟩,⟨(R u117 Z1905 117),Z6322,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R (R Z7114 u46 46) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4334,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1126 86),Z5557,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 Z2125 121),Z6602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),Z7251,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4516 u103 103),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,(R (R Z5659 u103 103) u120 120),Z1375,Z1375⟩,⟨(R u124 Z2287 124),(R (R Z6789 u46 46) u110 110),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3245,Z7439,Z3245,Z3245⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4716 u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1692 65),(R (R Z6014 u46 46) u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6967 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,(R (R Z7608 u46 46) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3831,(R Z7796 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R Z5398 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,Z6378,Z1963,Z1963⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7150,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4420,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1161,(R (R Z5596 u32 32) u96 96),Z1161,Z1161⟩,⟨(R (R Z2187 u110 110) u122 122),Z6666,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3036 121),(R Z7282 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4556,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1418 u60 60),(R (R Z5728 u103 103) u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2347,(R Z6828 u64 64),Z2347,Z2347⟩,⟨Z3337,(R Z7473 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5239 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1746,Z6082,Z1746,Z1746⟩,⟨Z2605,Z7009,Z2605,Z2605⟩,⟨Z3620,Z7646,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,(R Z7822 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R (R Z5441 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,(R Z6448 u64 64),Z2030,Z2030⟩,⟨(R (R Z2857 u103 103) u120 120),Z7192,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4438 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u86 Z1209 86),(R (R Z5617 u32 32) u96 96),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2220,Z6716,Z2220,Z2220⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7371,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨Z618,(R Z4608 u120 120),Z618,Z618⟩,⟨Z1479,Z5794,Z1479,Z1479⟩,⟨(R u79 Z2434 79),Z6872,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3385,Z7514,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z5275,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1805,Z6150,Z1805,Z1805⟩,⟨Z2667,(R Z7035 u64 64),Z2667,Z2667⟩,⟨Z3684,(R Z7677 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R (R Z7727 u46 46) u110 110),(R u1 Z15 1)⟩,⟨Z888,(R Z5334 u90 90),Z888,Z888⟩,⟨(R u68 Z1854 68),Z6254,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z7080,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4274 u90 90),(R (R Z7849 u46 46) u110 110),(R u65 Z202 65)⟩,⟨(R u86 Z1113 86),(R (R Z5516 u32 32) u96 96),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2082 u120 120),(R Z6532 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2929 57),Z7231,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4468 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5641 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2268 u60 60),(R (R Z6760 u46 46) u110 110),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7422 u64 64),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z680 78),Z4672,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u79 Z1593 79),Z5958,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2489,Z6934,Z2489,Z2489⟩,⟨Z3471,Z7572,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7776,(R u65 Z34 65)⟩,⟨Z956,(R Z5357 u90 90),Z956,Z956⟩,⟨(R Z1919 u103 103),(R (R Z6334 u46 46) u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2752 117),Z7122,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4344,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1130,(R Z5568 u120 120),Z1130,Z1130⟩,⟨Z2136,Z6622,Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z7259,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4524 u103 103),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1384,Z5680,Z1384,Z1384⟩,⟨(R Z2316 u46 46),Z6800,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3258,Z7447,Z3258,Z3258⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1703 65),Z6030,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6976,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,Z7621,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3840,(R Z7802 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R Z5410 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1974 u110 110),Z6394,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2808 53),Z7161,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4424 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1175,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1175,Z1175⟩,⟨Z2193,(R Z6672 u64 64),Z2193,Z2193⟩,⟨(R u121 Z3040 121),(R (R Z7288 u46 46) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4582,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1430 124),(R Z5736 u103 103),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2404,Z6837,Z2404,Z2404⟩,⟨Z3353,(R Z7478 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1755,(R Z6100 u64 64),Z1755,Z1755⟩,⟨(R Z2611 u122 122),Z7014,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3641,Z7658,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,(R (R Z7827 u46 46) u110 110),(R u68 Z165 68)⟩,⟨(R u53 Z1041 53),(R Z5450 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2038,Z6470,Z2038,Z2038⟩,⟨(R Z2880 u64 64),(R (R Z7198 u46 46) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4442 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R (R Z6727 u46 46) u110 110),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7387 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4620,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1497,Z5801,Z1497,Z1497⟩,⟨(R u79 Z2443 79),(R (R Z6879 u46 46) u110 110),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3413,Z7525,Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5283,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1816 u103 103),Z6170,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2690 u60 60),Z7042,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3708,(R Z7686 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,Z7742,(R u65 Z21 65)⟩,⟨(R u86 Z897 86),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1862 68),(R (R Z6278 u46 46) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z7087,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4291 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1118 86),(R Z5521 u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u57 Z2095 57),(R (R Z6553 u46 46) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7237 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4478,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,(R (R Z5646 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u124 Z2276 124),Z6773,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3232 u64 64),Z7427,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4688,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1597,Z5974,Z1597,Z1597⟩,⟨Z2499,(R (R Z6942 u46 46) u110 110),Z2499,Z2499⟩,⟨Z3489,Z7582,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R (R Z7783 u46 46) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R Z5376 u90 90),Z966,Z966⟩,⟨(R Z1946 u46 46),(R Z6348 u64 64),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2756 53),Z7131,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z4371 u32 32) u96 96),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1135,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1135,Z1135⟩,⟨(R Z2161 u46 46),Z6642,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3012 57),(R (R Z7268 u46 46) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z535,(R Z4534 u103 103),Z535,Z535⟩,⟨Z1390,(R Z5704 u120 120),Z1390,Z1390⟩,⟨Z2321,Z6816,Z2321,Z2321⟩,⟨(R u124 Z3291 124),(R Z7460 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u79 Z737 79),(R Z5203 u90 90),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1729,Z6046,Z1729,Z1729⟩,⟨Z2560,Z6986,Z2560,Z2560⟩,⟨Z3583,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R (R Z7812 u46 46) u110 110),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z6414,Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1179,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1179,Z1179⟩,⟨Z2204,(R (R Z6690 u46 46) u110 110),Z2204,Z2204⟩,⟨(R u124 Z3085 124),Z7301,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4592,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1450,Z5755,Z1450,Z1450⟩,⟨Z2412,Z6854,Z2412,Z2412⟩,⟨Z3372,(R Z7487 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),Z5251,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1763,Z6114,Z1763,Z1763⟩,⟨Z2635,(R (R Z7023 u46 46) u110 110),Z2635,Z2635⟩,⟨Z3651,(R (R Z7663 u46 46) u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4202 u32 32) u96 96),(R Z7832 u64 64),(R u68 Z169 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5483,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2044,(R Z6490 u64 64),Z2044,Z2044⟩,⟨(R Z2884 u64 64),Z7204,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4448 u32 32) u96 96),Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5626 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z6734,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7399,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4634 u120 120),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1507,(R Z5819 u120 120),Z1507,Z1507⟩,⟨Z2459,Z6890,Z2459,Z2459⟩,⟨Z3420,(R (R Z7535 u46 46) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z797 78),Z5293,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1825 4),Z6190,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2701 124),(R Z7052 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3719,(R (R Z7701 u46 46) u110 110),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7712,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1834 4),(R (R Z6218 u46 46) u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),Z7071,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4261 u32 32) u90 90) u96 96),(R (R Z7838 u46 46) u110 110),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R (R Z5509 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2067,Z6506,Z2067,Z2067⟩,⟨(R u57 Z2918 57),Z7220,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,(R (R Z5632 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2243,Z6746,Z2243,Z2243⟩,⟨(R (R Z3179 u46 46) u64 64),Z7405,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4651,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1564,Z5831,Z1564,Z1564⟩,⟨(R (R Z2477 u46 46) u64 64),Z6905,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3428,Z7550,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,Z7757,(R u65 Z27 65)⟩,⟨Z938,(R (R (R Z5347 u32 32) u90 90) u96 96),Z938,Z938⟩,⟨(R u53 Z1879 53),Z6306,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),Z7101,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,Z4322,Z225,Z225⟩,⟨(R u86 Z1123 86),(R Z5540 u103 103),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 Z2119 121),Z6578,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2944 121),Z7246,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4508,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1372,(R Z5656 u103 103),Z1372,Z1372⟩,⟨(R u124 Z2282 124),Z6785,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3242,Z7434,Z3242,Z3242⟩⟩,⟨⟨(R u78 Z699 78),Z4704,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u110 110),Z6957,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3501,(R (R Z7601 u46 46) u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R (R Z7791 u46 46) u110 110),Z88⟩,⟨(R u4 Z973 4),(R Z5390 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1951,Z6370,Z1951,Z1951⟩,⟨(R u117 Z2785 117),(R Z7144 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4392,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1157,(R (R Z5592 u32 32) u96 96),Z1157,Z1157⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6658 u46 46) u110 110),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7277 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4550 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1396,(R (R Z5721 u103 103) u120 120),Z1396,Z1396⟩,⟨(R Z2344 u110 110),Z6824,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3319,Z7468,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5235 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1741,Z6074,Z1741,Z1741⟩,⟨Z2583,Z7003,Z2583,Z2583⟩,⟨Z3594,Z7640,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,Z7818,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R (R Z5437 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2000,(R (R Z6434 u46 46) u110 110),Z2000,Z2000⟩,⟨(R u117 Z2843 117),Z7189,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4434 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1192,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1192,Z1192⟩,⟨Z2216,Z6702,Z2216,Z2216⟩,⟨(R u124 Z3097 124),(R (R Z7339 u46 46) u110 110),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4602,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,Z5766,Z1473,Z1473⟩,⟨Z2430,Z6863,Z2430,Z2430⟩,⟨Z3380,Z7506,Z3380,Z3380⟩⟩,⟨⟨Z758,(R (R Z5264 u103 103) u120 120),Z758,Z758⟩,⟨Z1788,Z6142,Z1788,Z1788⟩,⟨Z2663,(R (R Z7031 u46 46) u110 110),Z2663,Z2663⟩,⟨Z3680,(R Z7672 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7720,(R u1 Z12 1)⟩,⟨Z873,(R Z5326 u90 90),Z873,Z873⟩,⟨(R u68 Z1848 68),Z6238,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z7076,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4266 u90 90),(R (R Z7844 u46 46) u110 110),(R u1 Z181 1)⟩,⟨(R u86 Z1107 86),(R (R Z5513 u32 32) u96 96),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6518 u46 46) u110 110),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2926 57),Z7227,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4465 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1310,(R (R Z5637 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2264,Z6756,Z2264,Z2264⟩,⟨(R Z3183 u46 46),Z7417,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z640 79),Z4666,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1590,Z5855,Z1590,Z1590⟩,⟨Z2485,(R Z6916 u64 64),Z2485,Z2485⟩,⟨Z3446,(R (R (R Z7563 u46 46) u64 64) u110 110),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3791,(R (R Z7764 u46 46) u110 110),(R u65 Z31 65)⟩,⟨Z950,(R (R Z5352 u90 90) u103 103),Z950,Z950⟩,⟨(R u117 Z1907 117),Z6326,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),Z7116,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4338,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1127 86),Z5558,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 Z2126 121),Z6606,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),Z7252,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4518 u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1378,Z5666,Z1378,Z1378⟩,⟨Z2290,Z6791,Z2290,Z2290⟩,⟨Z3246,(R (R Z7440 u46 46) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4718 u120 120),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1694 65),Z6018,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3545,Z7615,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,Z7797,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R Z5401 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1971 u110 110),Z6382,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7152,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4421 u32 32) u96 96),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1163,(R (R Z5597 u32 32) u96 96),Z1163,Z1163⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6669 u64 64),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z3037 121),(R (R Z7283 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4558,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5730 u103 103),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2401,Z6831,Z2401,Z2401⟩,⟨Z3341,(R (R Z7475 u46 46) u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5240 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1749,(R (R Z6086 u46 46) u110 110),Z1749,Z1749⟩,⟨(R Z2607 u122 122),Z7010,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3635,Z7650,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R (R Z7823 u46 46) u110 110),(R u68 Z162 68)⟩,⟨Z1018,(R (R Z5442 u32 32) u96 96),Z1018,Z1018⟩,⟨Z2032,Z6454,Z2032,Z2032⟩,⟨Z2871,Z7194,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4439 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u86 Z1211 86),(R (R Z5618 u32 32) u96 96),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2221,Z6719,Z2221,Z2221⟩,⟨(R u124 (R Z3101 u122 122) 124),(R (R Z7384 u46 46) u110 110),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z619,Z4614,Z619,Z619⟩,⟨Z1487,Z5795,Z1487,Z1487⟩,⟨(R u79 Z2437 79),(R Z6873 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3386,Z7516,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z5277,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1813 u103 103),(R (R Z6154 u46 46) u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2672,(R Z7036 u64 64),Z2672,Z2672⟩,⟨Z3686,(R (R Z7682 u46 46) u110 110),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R (R Z7728 u46 46) u110 110),(R u1 Z16 1)⟩,⟨(R Z889 u22 22),(R Z5338 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u68 Z1857 68),Z6266,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R Z7081 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4284 u90 90),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u65 Z206 65)⟩,⟨(R u86 Z1114 86),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2083,Z6534,Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z7232,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4470 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,(R (R Z5642 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2269,Z6761,Z2269,Z2269⟩,⟨(R (R Z3207 u110 110) u122 122),Z7423,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z681 78),Z4674,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1594,Z5962,Z1594,Z1594⟩,⟨Z2490,Z6935,Z2490,Z2490⟩,⟨Z3472,(R (R Z7574 u46 46) u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,(R (R Z7778 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R (R Z5366 u90 90) u103 103),Z958,Z958⟩,⟨Z1924,Z6338,Z1924,Z1924⟩,⟨Z2753,(R (R Z7124 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u86 Z264 86),(R Z4354 u120 120),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1131,Z5570,Z1131,Z1131⟩,⟨Z2151,Z6630,Z2151,Z2151⟩,⟨Z2999,(R (R Z7261 u46 46) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z526 79),(R Z4526 u103 103),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1386,Z5687,Z1386,Z1386⟩,⟨(R Z2318 u46 46),(R (R Z6802 u46 46) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3259,(R (R Z7449 u46 46) u110 110),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z5197 u90 90) u103 103),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1706,Z6034,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6978 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3566,(R Z7622 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R (R Z7804 u46 46) u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R Z5417 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1975 u110 110),Z6402,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2809 53),(R Z7162 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1176,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1176,Z1176⟩,⟨Z2194,(R (R Z6674 u46 46) u110 110),Z2194,Z2194⟩,⟨(R u121 Z3041 121),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4584,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5737 u103 103),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2406,(R Z6838 u64 64),Z2406,Z2406⟩,⟨Z3355,(R (R Z7483 u46 46) u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5245 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1760,Z6102,Z1760,Z1760⟩,⟨Z2613,(R (R Z7018 u46 46) u110 110),Z2613,Z2613⟩,⟨Z3642,(R Z7659 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3885,(R (R Z7828 u46 46) u110 110),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),(R (R Z5460 u103 103) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2039,Z6474,Z2039,Z2039⟩,⟨(R Z2881 u64 64),Z7200,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4444 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R (R Z5623 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6728,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7393 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4622,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1498,Z5802,Z1498,Z1498⟩,⟨(R u79 Z2446 79),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3415,(R (R Z7527 u46 46) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5285,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1817 u103 103),Z6174,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2692 u60 60),Z7047,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3710,Z7691,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R (R Z7744 u46 46) u110 110),(R u65 Z22 65)⟩,⟨(R u86 Z903 86),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1863 68),Z6286,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),Z7089,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4296 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1119 86),Z5525,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2102 57),(R (R Z6554 u46 46) u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2939 121),Z7240,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4480,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1367,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1367,Z1367⟩,⟨(R u124 Z2278 124),Z6779,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3233 u64 64),Z7428,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4690,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u79 Z1598 79),Z5978,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2500,Z6944,Z2500,Z2500⟩,⟨Z3493,(R (R Z7584 u46 46) u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3808,Z7784,(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,(R Z5382 u90 90),Z967,Z967⟩,⟨Z1947,Z6350,Z1947,Z1947⟩,⟨(R u53 Z2758 53),(R (R Z7133 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R (R Z4372 u32 32) u96 96),Z281,Z281⟩,⟨Z1137,(R (R Z5588 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2164,Z6646,Z2164,Z2164⟩,⟨(R u57 Z3013 57),Z7270,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4536 u103 103),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1391,(R (R Z5713 u103 103) u120 120),Z1391,Z1391⟩,⟨Z2332,Z6818,Z2332,Z2332⟩,⟨(R u124 Z3296 124),Z7461,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 Z738 79),(R Z5206 u90 90),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1734,Z6050,Z1734,Z1734⟩,⟨Z2575,(R (R Z6988 u46 46) u110 110),Z2575,Z2575⟩,⟨Z3585,(R Z7631 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R (R Z7813 u46 46) u110 110),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z5433 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1986,Z6422,Z1986,Z1986⟩,⟨(R u53 Z2819 53),(R Z7171 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4429 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1180,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1180,Z1180⟩,⟨Z2207,(R (R Z6694 u46 46) u110 110),Z2207,Z2207⟩,⟨(R u124 Z3086 124),Z7312,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4594,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1461,Z5756,Z1461,Z1461⟩,⟨Z2413,(R Z6855 u64 64),Z2413,Z2413⟩,⟨Z3373,Z7493,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z754 79),(R Z5259 u103 103),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1764,Z6118,Z1764,Z1764⟩,⟨Z2639,Z7025,Z2639,Z2639⟩,⟨Z3671,Z7665,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4204 u32 32) u96 96),Z7834,(R u68 Z170 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5484 u120 120),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2046,(R Z6492 u64 64),Z2046,Z2046⟩,⟨(R Z2885 u64 64),Z7205,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4449 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z6736,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7400,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4636 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5821,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2461,Z6895,Z2461,Z2461⟩,⟨Z3422,(R Z7538 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z811,(R Z5294 u120 120),Z811,Z811⟩,⟨(R u4 Z1827 4),Z6194,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2706 124),Z7062,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3725,(R Z7704 u64 64),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R (R Z7714 u46 46) u110 110),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5321 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),Z6222,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z7072,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z175,(R (R (R Z4262 u32 32) u90 90) u96 96),(R (R (R Z7839 u46 46) u64 64) u110 110),Z175⟩,⟨(R u117 Z1069 117),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2071,Z6509,Z2071,Z2071⟩,⟨(R u57 Z2920 57),Z7221,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4461 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1300,(R (R Z5633 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2247,(R Z6747 u64 64),Z2247,Z2247⟩,⟨(R Z3180 u64 64),(R (R Z7407 u46 46) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4656,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1566,Z5841,Z1566,Z1566⟩,⟨(R (R Z2478 u46 46) u64 64),Z6910,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3430,(R (R Z7553 u46 46) u110 110),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,(R Z7758 u64 64),(R u65 Z28 65)⟩,⟨Z940,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),Z940,Z940⟩,⟨(R u53 Z1885 53),Z6310,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z7107,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,(R Z4326 u103 103),Z228,Z228⟩,⟨(R u86 Z1124 86),Z5549,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 Z2121 121),(R (R Z6586 u46 46) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7247 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z490 u90 90),Z4510,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1373,(R Z5657 u103 103),Z1373,Z1373⟩,⟨(R u124 Z2284 124),Z6786,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3243,Z7436,Z3243,Z3243⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4706,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u1 Z1668 1),Z6006,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2506 u110 110),Z6964,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3503,(R Z7604 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R (R Z7792 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R Z5395 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1954,Z6374,Z1954,Z1954⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7146,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u79 Z309 79),Z4396,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1158,(R (R Z5593 u32 32) u96 96),Z1158,Z1158⟩,⟨(R (R Z2185 u110 110) u122 122),Z6661,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7279 u46 46) u110 110),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4552 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1397,(R Z5723 u103 103),Z1397,Z1397⟩,⟨(R Z2345 u110 110),(R (R Z6825 u46 46) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3323,Z7471,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1743,Z6077,Z1743,Z1743⟩,⟨Z2585,(R (R Z7005 u46 46) u110 110),Z2585,Z2585⟩,⟨Z3596,Z7641,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,(R (R Z7819 u46 46) u110 110),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R (R Z5438 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2001,Z6438,Z2001,Z2001⟩,⟨(R u117 Z2845 117),Z7190,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4436 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5615 u32 32) u96 96),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2217,(R Z6706 u64 64),Z2217,Z2217⟩,⟨(R u124 Z3098 124),Z7341,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4604,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1474,Z5767,Z1474,Z1474⟩,⟨(R u79 Z2431 79),(R (R Z6865 u46 46) u110 110),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3382,(R (R Z7508 u46 46) u110 110),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5266 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1789,Z6145,Z1789,Z1789⟩,⟨Z2665,(R (R Z7032 u46 46) u110 110),Z2665,Z2665⟩,⟨Z3682,(R (R Z7674 u46 46) u110 110),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7721,(R u1 Z13 1)⟩,⟨(R Z885 u22 22),(R (R (R Z5327 u32 32) u90 90) u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1851 68),Z6242,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z7077,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4268 u90 90),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u1 Z182 1)⟩,⟨(R u86 Z1108 86),(R (R Z5514 u32 32) u96 96),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6522,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z2927 57),Z7228,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4466 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,(R (R Z5638 u32 32) u96 96),Z1311,Z1311⟩,⟨(R Z2266 u60 60),Z6758,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7419 u46 46) u110 110),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z641 79),Z4668,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u79 Z1591 79),(R Z5871 u120 120),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2486,Z6920,Z2486,Z2486⟩,⟨Z3469,(R Z7565 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,(R (R (R Z7765 u46 46) u64 64) u110 110),(R u65 Z32 65)⟩,⟨Z952,(R Z5355 u90 90),Z952,Z952⟩,⟨(R u117 Z1914 117),Z6330,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),(R Z7117 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4340,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1128 86),Z5564,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2128 121),(R (R Z6614 u46 46) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2954 57),(R (R Z7253 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z517,(R Z4520 u103 103),Z517,Z517⟩,⟨Z1379,Z5675,Z1379,Z1379⟩,⟨Z2295,(R Z6792 u64 64),Z2295,Z2295⟩,⟨Z3247,Z7442,Z3247,Z3247⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4720 u120 120),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1698 65),Z6022,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6971,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3546,(R Z7617 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,Z7800,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R Z5402 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1972 u110 110),(R (R Z6386 u46 46) u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2806,Z7156,Z2806,Z2806⟩⟩,⟨⟨Z334,(R (R Z4422 u32 32) u96 96),Z334,Z334⟩,⟨Z1164,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1164,Z1164⟩,⟨Z2189,(R Z6670 u64 64),Z2189,Z2189⟩,⟨(R u121 Z3038 121),(R Z7286 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4570,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5731 u103 103),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2402,Z6833,Z2402,Z2402⟩,⟨Z3351,Z7476,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5241 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1750,Z6094,Z1750,Z1750⟩,⟨(R Z2608 u122 122),(R (R Z7012 u46 46) u110 110),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3637,Z7653,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,Z7825,(R u68 Z163 68)⟩,⟨Z1023,(R Z5443 u103 103),Z1023,Z1023⟩,⟨Z2033,Z6466,Z2033,Z2033⟩,⟨Z2875,Z7196,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4440 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5619 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2222,Z6724,Z2222,Z2222⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7385,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4616,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1495,(R Z5798 u120 120),Z1495,Z1495⟩,⟨Z2439,(R (R Z6874 u46 46) u110 110),Z2439,Z2439⟩,⟨Z3390,(R (R Z7518 u46 46) u110 110),Z3390,Z3390⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5278,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1814 u103 103),Z6158,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2678,Z7038,Z2678,Z2678⟩,⟨Z3696,(R (R Z7683 u46 46) u110 110),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u1 Z18 1)⟩,⟨(R Z890 u22 22),(R (R (R Z5340 u32 32) u90 90) u96 96),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1859 68),Z6270,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z7083,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4287 u90 90),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u65 Z207 65)⟩,⟨(R u86 Z1116 86),(R (R Z5519 u32 32) u96 96),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2086 57),Z6542,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),(R (R Z7234 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,(R Z4472 u103 103),Z436,Z436⟩,⟨Z1347,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1347,Z1347⟩,⟨(R u124 Z2271 124),Z6762,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3209 u110 110) u122 122),Z7424,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u78 Z683 78),Z4676,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u79 Z1595 79),Z5966,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2497,Z6936,Z2497,Z2497⟩,⟨Z3475,Z7576,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R Z7781 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z961,(R (R Z5368 u90 90) u103 103),Z961,Z961⟩,⟨Z1937,Z6342,Z1937,Z1937⟩,⟨(R u53 Z2754 53),Z7126,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z4369 u32 32) u96 96),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1132,Z5575,Z1132,Z1132⟩,⟨(R Z2157 u46 46),Z6634,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3010 57),(R Z7264 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4528 u103 103),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1388,(R Z5689 u120 120),Z1388,Z1388⟩,⟨(R Z2319 u46 46),Z6804,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3260,Z7455,Z3260,Z3260⟩⟩,⟨⟨(R u79 Z735 79),(R Z5200 u90 90),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6980,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3579,(R Z7626 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3861,Z7805,(R u4 Z144 4)⟩,⟨(R u4 Z990 4),(R (R Z5418 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1976 u110 110),Z6406,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2810 53),(R (R Z7167 u46 46) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1177,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1177,Z1177⟩,⟨Z2196,Z6678,Z2196,Z2196⟩,⟨(R u124 Z3083 124),(R Z7291 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4586,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,(R Z5746 u103 103),Z1447,Z1447⟩,⟨Z2407,Z6846,Z2407,Z2407⟩,⟨Z3357,(R (R Z7484 u46 46) u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5246 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1761,Z6106,Z1761,Z1761⟩,⟨Z2623,Z7020,Z2623,Z2623⟩,⟨Z3647,Z7660,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3922 u32 32) u96 96),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u68 Z167 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5476,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2040,(R (R Z6478 u46 46) u110 110),Z2040,Z2040⟩,⟨Z2882,(R Z7201 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4445 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R (R Z5624 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,(R Z6730 u64 64),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4624,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1499,Z5810,Z1499,Z1499⟩,⟨(R Z2448 u103 103),(R Z6882 u64 64),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3417,Z7529,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z791 79),Z5290,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1818,Z6178,Z1818,Z1818⟩,⟨(R u124 Z2694 124),Z7048,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3713,Z7695,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,Z7749,(R u65 Z23 65)⟩,⟨(R Z914 u90 90),(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1864 68),Z6294,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R (R Z7091 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4312 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1120 86),(R Z5528 u120 120),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u121 Z2112 121),Z6558,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2940 121),Z7242,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4482,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1368,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1368,Z1368⟩,⟨Z2279,Z6780,Z2279,Z2279⟩,⟨(R Z3234 u64 64),(R (R Z7430 u46 46) u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4692,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u79 Z1599 79),Z5982,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2501 u110 110),(R Z6945 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3495,Z7586,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,Z7785,(R u68 (R u65 Z63 65) 68)⟩,⟨Z968,(R Z5383 u90 90),Z968,Z968⟩,⟨(R Z1948 u46 46),Z6358,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2759 53),Z7135,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4374,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1143,(R (R Z5589 u32 32) u96 96),Z1143,Z1143⟩,⟨Z2166,Z6653,Z2166,Z2166⟩,⟨(R u57 Z3014 57),Z7272,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z543,(R (R Z4538 u103 103) u120 120),Z543,Z543⟩,⟨Z1392,(R Z5716 u103 103),Z1392,Z1392⟩,⟨Z2334,Z6821,Z2334,Z2334⟩,⟨(R u124 Z3302 124),Z7462,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z739 79),(R Z5207 u90 90),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1735,Z6054,Z1735,Z1735⟩,⟨Z2576,Z6990,Z2576,Z2576⟩,⟨Z3586,(R Z7632 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R (R (R Z7814 u46 46) u64 64) u110 110),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z5434 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1995,Z6425,Z1995,Z1995⟩,⟨(R u53 Z2820 53),Z7179,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4430 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1181,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1181,Z1181⟩,⟨Z2210,(R (R (R Z6697 u46 46) u64 64) u110 110),Z2210,Z2210⟩,⟨(R u124 Z3088 124),Z7314,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4596,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,(R Z5757 u120 120),Z1469,Z1469⟩,⟨Z2415,Z6857,Z2415,Z2415⟩,⟨Z3375,Z7495,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),(R Z5260 u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z6126,Z1765,Z1765⟩,⟨Z2658,(R Z7026 u64 64),Z2658,Z2658⟩,⟨Z3672,Z7667,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4220,Z7835,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),Z5494,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2047,Z6494,Z2047,Z2047⟩,⟨(R u57 Z2914 57),Z7209,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4452 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z6740,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7401,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4642,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1536 78),Z5822,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2463,(R (R Z6897 u46 46) u110 110),Z2463,Z2463⟩,⟨Z3424,Z7540,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),Z5296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z6206,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2707 124),Z7068,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3726,Z7706,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,Z7718,(R u1 Z8 1)⟩,⟨Z859,(R Z5322 u90 90),Z859,Z859⟩,⟨(R u4 Z1837 4),Z6226,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z7074,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z7841 u64 64),(R u1 Z176 1)⟩,⟨(R u86 Z1104 86),(R (R Z5511 u32 32) u96 96),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6510,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2921 57),(R (R Z7223 u46 46) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4462 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1302,Z1302⟩,⟨Z2249,Z6749,Z2249,Z2249⟩,⟨(R (R Z3181 u46 46) u64 64),Z7409,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4658 u120 120),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1568,Z5845,Z1568,Z1568⟩,⟨(R Z2479 u64 64),Z6911,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3441,Z7555,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R (R Z7759 u46 46) u110 110),(R u65 Z29 65)⟩,⟨Z941,(R (R (R Z5350 u32 32) u90 90) u96 96),Z941,Z941⟩,⟨(R u117 Z1903 117),Z6318,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z7112,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4328 u103 103),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1125 86),(R Z5555 u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2123 121),(R Z6600 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z7250,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,(R Z4514 u103 103),Z493,Z493⟩,⟨Z1374,(R Z5658 u103 103),Z1374,Z1374⟩,⟨(R u124 Z2285 124),Z6787,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3244,Z7438,Z3244,Z3244⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4714 u120 120),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1689 65),Z6010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z6965,Z2507,Z2507⟩,⟨Z3505,Z7606,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R Z5396 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1962,Z6377,Z1962,Z1962⟩,⟨(R u117 Z2787 117),(R (R Z7148 u46 46) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4406 u120 120),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1160,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1160,Z1160⟩,⟨(R Z2186 u122 122),Z6662,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7281,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4554,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R Z5724 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2346 u110 110),Z6827,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3331,Z7472,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5238 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1744,Z6078,Z1744,Z1744⟩,⟨Z2602,(R Z7008 u64 64),Z2602,Z2602⟩,⟨Z3613,(R Z7642 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,Z7821,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2003,Z6442,Z2003,Z2003⟩,⟨(R u117 Z2847 117),Z7191,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4437 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R (R Z5616 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2219,(R Z6710 u64 64),Z2219,Z2219⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7369 u64 64),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z599,(R Z4606 u120 120),Z599,Z599⟩,⟨Z1476,(R Z5792 u120 120),Z1476,Z1476⟩,⟨Z2433,(R (R Z6870 u46 46) u110 110),Z2433,Z2433⟩,⟨Z3384,Z7510,Z3384,Z3384⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5267 u103 103),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1794,Z6146,Z1794,Z1794⟩,⟨Z2666,(R (R (R Z7033 u46 46) u64 64) u110 110),Z2666,Z2666⟩,⟨Z3683,Z7676,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R Z7722 u64 64),(R u1 Z14 1)⟩,⟨(R Z887 u22 22),(R Z5331 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1853 68),Z6250,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),(R (R Z7078 u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4272 u90 90) u103 103),(R Z7847 u64 64),(R u1 Z186 1)⟩,⟨(R u86 Z1110 86),(R (R Z5515 u32 32) u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6526,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2928 57),Z7230,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4467 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1313,Z1313⟩,⟨(R Z2267 u60 60),Z6759,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3199,Z7421,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z679 78),Z4670,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1592,Z5954,Z1592,Z1592⟩,⟨Z2488,Z6933,Z2488,Z2488⟩,⟨Z3470,Z7567,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3793,Z7770,(R u65 Z33 65)⟩,⟨Z954,(R Z5356 u90 90),Z954,Z954⟩,⟨(R u117 Z1917 117),(R (R Z6333 u46 46) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z7119,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4342,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1129,Z5565,Z1129,Z1129⟩,⟨Z2131,Z6618,Z2131,Z2131⟩,⟨(R u57 Z2955 57),Z7254,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4522 u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1381,(R Z5676 u120 120),Z1381,Z1381⟩,⟨Z2310,Z6798,Z2310,Z2310⟩,⟨Z3257,(R Z7443 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u79 Z732 79),Z4732,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1700 65),(R Z6028 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6973,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3548,(R (R Z7619 u46 46) u110 110),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,Z7801,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R Z5406 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z6390,Z1973,Z1973⟩,⟨(R u53 Z2807 53),(R (R Z7159 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4423 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1172,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1172,Z1172⟩,⟨Z2191,(R Z6671 u64 64),Z2191,Z2191⟩,⟨(R u121 Z3039 121),(R (R Z7287 u46 46) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4574 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1429 124),(R (R Z5734 u103 103) u120 120),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2403,(R (R Z6835 u46 46) u110 110),Z2403,Z2403⟩,⟨Z3352,Z7477,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5242 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1752,(R Z6098 u64 64),Z1752,Z1752⟩,⟨(R Z2610 u122 122),Z7013,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3639,(R (R Z7656 u46 46) u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,(R Z7826 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),Z5449,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2036,Z6469,Z2036,Z2036⟩,⟨Z2878,Z7197,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4441 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,(R (R Z5620 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2223,Z6725,Z2223,Z2223⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7386,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4618,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1496,Z5800,Z1496,Z1496⟩,⟨(R u79 Z2440 79),(R (R Z6878 u46 46) u110 110),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3412,Z7520,Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5281 u120 120),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1815,Z6162,Z1815,Z1815⟩,⟨Z2679,Z7041,Z2679,Z2679⟩,⟨Z3707,(R (R (R Z7684 u46 46) u64 64) u110 110),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7730,(R u65 Z20 65)⟩,⟨(R u86 Z891 86),(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u68 Z1860 68),(R (R Z6277 u46 46) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z7084,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4288 u90 90),(R Z7852 u64 64),(R u65 Z208 65)⟩,⟨(R u86 Z1117 86),(R (R Z5520 u32 32) u96 96),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u57 Z2089 57),Z6546,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),Z7236,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z456,Z4474,Z456,Z456⟩,⟨Z1349,(R (R Z5645 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u124 Z2274 124),(R Z6763 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3211,Z7426,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z684 78),(R Z4678 u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u79 Z1596 79),Z5970,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2498,Z6940,Z2498,Z2498⟩,⟨Z3488,(R Z7577 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,Z7782,(R u4 (R u1 Z38 1) 4)⟩,⟨Z964,(R (R Z5371 u90 90) u103 103),Z964,Z964⟩,⟨(R Z1945 u46 46),(R Z6346 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2755 53),(R Z7127 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4370 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1134,(R Z5583 u120 120),Z1134,Z1134⟩,⟨(R Z2159 u46 46),(R (R Z6638 u46 46) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3011 57),Z7266,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4530 u103 103),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1389,Z5696,Z1389,Z1389⟩,⟨(R Z2320 u46 46),Z6812,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3263,(R (R Z7457 u46 46) u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u79 Z736 79),(R Z5202 u90 90),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1723,Z6042,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3581,(R (R Z7627 u46 46) u110 110),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3866,Z7806,(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R (R Z5431 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,Z6410,Z1982,Z1982⟩,⟨(R u53 Z2817 53),(R (R Z7168 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1178,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1178,Z1178⟩,⟨Z2198,Z6682,Z2198,Z2198⟩,⟨(R u124 Z3084 124),Z7293,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4590,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1449,(R (R Z5748 u103 103) u120 120),Z1449,Z1449⟩,⟨Z2409,(R (R Z6852 u46 46) u110 110),Z2409,Z2409⟩,⟨Z3359,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),(R Z5247 u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1762,Z6110,Z1762,Z1762⟩,⟨Z2634,(R Z7021 u64 64),Z2634,Z2634⟩,⟨Z3649,Z7661,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3958 u120 120),(R Z7831 u64 64),(R u68 Z168 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5477 u120 120),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2042,Z6486,Z2042,Z2042⟩,⟨(R Z2883 u64 64),Z7203,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z384,(R (R Z4446 u32 32) u96 96),Z384,Z384⟩,⟨(R u121 Z1274 121),(R (R Z5625 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,Z6733,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7398,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4632,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1500,(R Z5812 u120 120),Z1500,Z1500⟩,⟨Z2454,Z6886,Z2454,Z2454⟩,⟨Z3418,Z7533,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z793 79),Z5291,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1822 4),Z6182,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2700 124),(R (R Z7049 u46 46) u110 110),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3718,Z7699,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,Z7751,(R u65 Z25 65)⟩,⟨Z917,(R (R (R Z5345 u32 32) u90 90) u96 96),Z917,Z917⟩,⟨Z1871,Z6298,Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z7093,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4318 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1121 86),(R Z5535 u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2115 121),Z6562,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2942 121),Z7243,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4486,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1369,(R (R Z5652 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u124 Z2280 124),Z6781,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3235 u64 64),Z7432,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4694 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1601 u96 96),Z5990,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2502 u110 110),Z6948,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3498,(R Z7587 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R Z7786 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z969,(R Z5388 u90 90),Z969,Z969⟩,⟨(R Z1949 u46 46),Z6362,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),Z7139,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4380 u103 103),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1146,(R (R Z5590 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2171,Z6654,Z2171,Z2171⟩,⟨(R u57 Z3015 57),(R (R Z7274 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z546,(R (R Z4540 u103 103) u120 120),Z546,Z546⟩,⟨Z1393,(R Z5717 u103 103),Z1393,Z1393⟩,⟨Z2336,Z6822,Z2336,Z2336⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7464 u46 46) u110 110),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z5209 u32 32) u96 96),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1736,Z6058,Z1736,Z1736⟩,⟨Z2581,(R Z6991 u64 64),Z2581,Z2581⟩,⟨Z3589,Z7637,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,(R Z7816 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R (R Z5435 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1998,Z6426,Z1998,Z1998⟩,⟨(R u53 Z2821 53),Z7182,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4432 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1182,(R (R Z5609 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2212,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2212,Z2212⟩,⟨(R u124 Z3095 124),Z7334,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4598,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,Z5759,Z1470,Z1470⟩,⟨Z2418,(R (R Z6859 u46 46) u110 110),Z2418,Z2418⟩,⟨Z3376,Z7501,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z756 79),(R Z5261 u103 103),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1782,Z6130,Z1782,Z1782⟩,⟨Z2660,(R (R Z7027 u46 46) u110 110),Z2660,Z2660⟩,⟨Z3675,(R (R Z7669 u46 46) u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4254 u90 90),(R Z7836 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),Z5497,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2050,Z6498,Z2050,Z2050⟩,⟨(R u57 Z2916 57),(R (R Z7211 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z6742,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7403,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4644,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5823,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2472,Z6899,Z2472,Z2472⟩,⟨Z3425,Z7544,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),Z5297,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z6210,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2715 u120 120),Z7069,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3727,(R (R Z7708 u46 46) u110 110),Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31345 ok31345)
