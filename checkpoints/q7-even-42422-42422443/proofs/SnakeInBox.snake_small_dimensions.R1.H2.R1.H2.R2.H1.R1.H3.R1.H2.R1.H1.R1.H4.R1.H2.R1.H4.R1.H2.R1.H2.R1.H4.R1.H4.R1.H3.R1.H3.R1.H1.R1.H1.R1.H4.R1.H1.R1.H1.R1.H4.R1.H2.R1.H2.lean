import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s37784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 12752191582) (lf 90117)) (node (lf 127005338427555) (lf 1134993975837704220) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 9298185936127558189114) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 972855591146553358) (lf 909421) (lf 909421))) (node (node (lf 1812045835) (lf 3252619) (lf 8560262142076933308496) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 1135039055815114780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 101164465807372) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 936831191234068502) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1144001175697211422) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 6862972516317008347180) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 6051198665889813790732) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719037) (lf 792724797103849498) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302559) (lf 1080966172666970119) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 7896134300734210031662) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876195) (lf 1153042460281896972) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 140748226543648) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3178833) (lf 140752253812828) (lf 1335435)) (node (lf 15637749927) (lf 963865983540641820) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 9298122895628379537484) (lf 1663115) (lf 1663115)) (node (lf 1958059) (lf 972858889278275604) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017453136398098436) (lf 3539325) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015240155307) (lf 7895990176750040891422) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178595533) (lf 103365099675684) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419314353) (lf 1153009475603660822) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 1035922481221517356) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8486340038001930223660) (lf 101716973625493) (lf 101716973625493)) (node (lf 729113) (lf 720652908340920332) (lf 729113) (lf 729113)) (node (lf 141304358887615) (lf 127555697704986) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014031999119) (lf 1144026464598868044) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624729795) (lf 9372026949020989390894) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 8559964868217642598414) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178789) (lf 846773498109362214) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3277151) (lf 120958896291932) (lf 188423)) (node (lf 12550774955) (lf 927843783054671900) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 8486529207877977800782) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 828759098391920660) (lf 16980517101) (lf 16980517101))) (node (node (lf 113811198828687) (lf 102263641554972) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 8486340030305348829214) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761491) (lf 120958628094044) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 1044936278686892054) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 963865986829303854) (lf 2214797333) (lf 2214797333)) (node (lf 101716906541208) (lf 8855401020266358947884) (lf 101716906541208) (lf 101716906541208)) (node (lf 2072797) (lf 720652912501719052) (lf 2072797) (lf 2072797)) (node (lf 3293443) (lf 17180639258) (lf 3293443) (lf 3293443))) (node (node (lf 2617548835) (lf 1035953265466703877) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 8855401024664405458996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 8117288046444081840142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359023) (lf 140749837828144) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253511) (lf 3342697) (lf 990899676470018116) (lf 1253511)) (node (lf 11068532859376786292748) (lf 1035941170838618140) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898083468) (lf 9372081014206750490710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 990896381559013396) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 138547525812252) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849681) (lf 9371873817837565493278) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531274456747098132) (lf 120959030550620) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 3080296) (lf 972859989193064470) (lf 3080296) (lf 3080296))) (node (node (lf 85231410240267290920763402) (lf 1026919680013271092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466222637226) (lf 8855247898978539700270) (lf 104466222637226) (lf 104466222637226)) (node (lf 14832771233) (lf 990895281510514700) (lf 14832771233) (lf 14832771233)) (node (lf 3260685) (lf 104466222415904) (lf 3260685) (lf 3260685))) (node (node (lf 125905692565667) (lf 1144046255204073479) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 8855355991966666555450) (lf 5436416071) (lf 5436416071)) (node (lf 7047258153) (lf 972878684111962126) (lf 7047258153) (lf 7047258153)) (node (lf 3473719) (lf 936845485825196080) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 107764488323140) (lf 155659)) (node (lf 1035923583082487942) (lf 837764092583575580) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663051) (lf 9371981919621785370682) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 1153049057485979662) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 3449251) (lf 1153042464845299792) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 6641602572536254922782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416656526) (lf 140747018821646) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488510795824) (lf 1044917583901573142) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 810742499852582956) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8486285994806401679404) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 7231790286609372577804) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104127525053) (lf 882802288551657498) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18144022421519) (lf 1135009369000722439) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650795946142) (lf 9298086850338686091310) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876069) (lf 828743704826249230) (lf 1876069) (lf 1876069)) (node (lf 3195163) (lf 7231916400593078714404) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3342673) (lf 114361961513040) (lf 1597603)) (node (lf 12416589993) (lf 1135002771930857500) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140421) (lf 9298185946023162839116) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 6493974571253223391252) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221927) (lf 9297942726354516951070) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432137) (lf 101166881726512) (lf 14027432137) (lf 14027432137)) (node (lf 8892402629997261095088) (lf 1153012774138593302) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118207768879251) (lf 1135001672419213317) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859460773) (lf 7896125292435443646508) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832787659) (lf 972854491231764492) (lf 14832787659) (lf 14832787659)) (node (lf 140754603131070) (lf 17181409306) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 855771900802154638) (lf 1080977169192976462) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 6778626117) (lf 7896044232040197341236) (lf 6778626117) (lf 6778626117)) (node (lf 1892455) (lf 103363622682638) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 140750106181670) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3375461) (lf 107764890976324) (lf 1237127)) (node (lf 11745452171) (lf 1080966172666970140) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 9371981930616901648462) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 103366442254356) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581174406) (lf 117653515763719) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719401) (lf 7600977379558972555294) (lf 3288719401) (lf 3288719401)) (node (lf 1728659) (lf 12752224355) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 990895282181603350) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 1080959575597105157) (lf 10805780631) (lf 10805780631)) (node (lf 12416516248) (lf 8855464070661142249516) (lf 12416516248) (lf 12416516248)) (node (lf 52232641437727) (lf 846773496364531724) (lf 52232641437727) (lf 52232641437727)) (node (lf 3514795) (lf 846773497706709024) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1135032459349426276) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 9298185932829023305780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 738668410522861582) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 936852088397889584) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253509) (lf 3457387) (lf 7969930297422576746566) (lf 1253509)) (node (lf 97318390292621) (lf 1026938369496236060) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784527) (lf 9298240002412830916708) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449731119) (lf 972858889681436692) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 837756401035460638) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026328744) (lf 9298122870339612098590) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 140752253313116) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 140747555454998) (lf 1024123) (lf 1024123))) (node (node (lf 18143888236565) (lf 1135006070465789957) (lf 18143888236565) (lf 18143888236565)) (node (lf 139100906021045) (lf 7896044228741662457902) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248755873) (lf 140750240186380) (lf 17248755873) (lf 17248755873)) (node (lf 3244303) (lf 104464342827040) (lf 3244303) (lf 3244303))) (node (node (lf 125906229469349) (lf 1144052852273938439) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 8412643141396086767674) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 103363623239694) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440955) (lf 1044931877553291312) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 140750777417798) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1026915279751708700) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 7896134317226884448332) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 7305586274501646270484) (lf 811051) (lf 811051))) (node (node (lf 13624270987) (lf 3187075) (lf 1153042465382170712) (lf 13624270987)) (node (lf 26941189316623) (lf 7895981169550786134046) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 140747421278228) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 846764700942467094) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1946361877) (lf 918828890909671468) (lf 1946361877) (lf 1946361877)) (node (lf 1387137825643986964) (lf 6862999537914772619308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108004270019068054) (lf 666609716973174796) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060608667254972) (lf 96763331870746) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 52228882915351) (lf 963882479503720524) (lf 52228882915351) (lf 52228882915351)) (node (lf 21475229728) (lf 9298122879135705120814) (lf 21475229728) (lf 21475229728)) (node (lf 13134568224772871192612) (lf 5903633721598635327502) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3490077) (lf 882806693040783396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 172037) (lf 3490133) (lf 972886383780364358) (lf 172037)) (node (lf 3154485291) (lf 927840484519739420) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 9371981929517390020684) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194605) (lf 8117288049742616723476) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863667727) (lf 86863432089605) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904783) (lf 7600869293167915466782) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178579089) (lf 990888681689284656) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 792716004097916950) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 837765192095219717) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 9371864818334892130348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14765670602) (lf 6051252709085342334988) (lf 14765670602) (lf 14765670602)) (node (lf 17249067261) (lf 140750776483866) (lf 17249067261) (lf 17249067261))) (node (node (lf 2214846489) (lf 1135020364855738446) (lf 2214846489) (lf 2214846489)) (node (lf 125907840344261) (lf 9371783757939645825076) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208364209366475784230) (lf 78071634018318) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3309863) (lf 140748629196838) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204817) (lf 3506533) (lf 140753059168360) (lf 204817)) (node (lf 1417261) (lf 963882476215304220) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 8855464093750886432854) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 972878684514615316) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 126450682527751) (lf 2214731791) (lf 2214731791)) (node (lf 3288702993) (lf 8855355976573503766558) (lf 3288702993) (lf 3288702993)) (node (lf 6241804357) (lf 118759873077336) (lf 6241804357) (lf 6241804357)) (node (lf 16980549813) (lf 140750240268310) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393365) (lf 1135002771930857477) (lf 12416393365) (lf 12416393365)) (node (lf 1414197357163462698) (lf 9298194935630231552044) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1576312102153994270) (lf 1153018271025725452) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211529) (lf 1153018272367902752) (lf 3211529) (lf 3211529))) (node (node (lf 55528357404707) (lf 1080990363332509798) (lf 55528357404707) (lf 55528357404707)) (node (lf 127008023109831) (lf 9371981916323250487348) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243913) (lf 846773496498749454) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391797) (lf 1044938479454978096) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1384593) (lf 3441009) (lf 1153035867104346182) (lf 1384593)) (node (lf 97318390243469) (lf 1144031961552699420) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 9372026979807314968678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 1153049057888632852) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879587985) (lf 963857190736281630) (lf 11879587985) (lf 11879587985)) (node (lf 1080961228892078224) (lf 9298185920734395400222) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106488855) (lf 6493893502061884063756) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065690716) (lf 103364830691354) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 51129237069845) (lf 918836587491065914) (lf 51129237069845) (lf 51129237069845)) (node (lf 1135011022429913260) (lf 9297996778346138517550) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140752254075040) (lf 1153029266142167052) (lf 140752254075040) (lf 140752254075040)) (node (lf 3178773) (lf 1153030366995988512) (lf 3178773) (lf 3178773))) (node (node (lf 8412526037914533249156) (lf 810734797835190300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 9371873833230728282170) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 140750240202766) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375425) (lf 107764757495876) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 140751448506448) (lf 1138823)) (node (lf 7046832169) (lf 810743593928343580) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 9371873843126332932172) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 720657306387431444) (lf 1958125) (lf 1958125))) (node (node (lf 42334217805837) (lf 3416479) (lf 1044956066809102428) (lf 42334217805837)) (node (lf 11142328842871013457934) (lf 9371720695450234617886) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12396716465226540220432) (lf 12348842010) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 141303419347153) (lf 7969714098252183502870) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 83572884127876) (lf 1026915281966759980) (lf 83572884127876) (lf 83572884127876)) (node (lf 99517816152213) (lf 7527109346167288709164) (lf 99517816152213) (lf 99517816152213)) (node (lf 729175) (lf 7969669056758351577100) (lf 729175) (lf 729175)) (node (lf 210015244730462) (lf 114361557975066) (lf 210015244730462) (lf 210015244730462))) (node (node (lf 10551960966121102950414) (lf 1080976069681348684) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 4765294659) (lf 9298185929530488422446) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 7231799294908138962958) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211553) (lf 140750106165284) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1220741) (lf 3473751) (lf 140751448539216) (lf 1220741)) (node (lf 3959775243) (lf 1080962874132037660) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947084) (lf 8486466157483194499150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 828752501322055700) (lf 8389501005) (lf 8389501005))) (node (node (lf 96217938927759) (lf 95666437472284) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 7527109338470707314718) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 12617973859) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 936849887629803542) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 918829990421299246) (lf 1253401) (lf 1253401)) (node (lf 20804157462) (lf 9298086849239174463532) (lf 20804157462) (lf 20804157462)) (node (lf 6241755165) (lf 7231844329804901122060) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 140751984590874) (lf 3162371) (lf 3162371))) (node (node (lf 10805829785) (lf 1080981567239487574) (lf 10805829785) (lf 10805829785)) (node (lf 1026932878448541828) (lf 9371864822732938641460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 846764700405596174) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391789) (lf 972878686393663536) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598041) (lf 3424615) (lf 8560226106682844512324) (lf 598041)) (node (lf 26941055082509) (lf 1135019264605519900) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 9298194958719975735382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751535) (lf 140749837598740) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 131950455947292) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 8412643126002923978782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241853461) (lf 127555966140515) (lf 6241853461) (lf 6241853461)) (node (lf 17114783959) (lf 891795195900248086) (lf 17114783959) (lf 17114783959))) (node (node (lf 14564139161) (lf 1144009971790233646) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559987) (lf 9372080991117006307372) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832836817) (lf 990893082487259148) (lf 14832836817) (lf 14832836817)) (node (lf 3326217) (lf 972878685319921696) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414891845003001860) (lf 1135039056419192944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 7600977394952135344186) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584161893) (lf 103366442205198) (lf 7584161893) (lf 7584161893)) (node (lf 3522869) (lf 1153029268558086192) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646761) (lf 3391859) (lf 1153042464174211142) (lf 1646761)) (node (lf 103915460010125) (lf 1144039658134208540) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 124803965206540) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 103364159553558) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 1134993975837704197) (lf 1204243) (lf 1204243)) (node (lf 483379) (lf 9371981904228622581790) (lf 483379) (lf 483379)) (node (lf 12617996333166656897046) (lf 1152999579327774732) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1711436586065690716) (lf 990879885126008858) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 51129505521677) (lf 963872583764852794) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015911243935) (lf 8412634127599762243630) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 8117540246923703418892) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 1153040262600785952) (lf 3326229) (lf 3326229))) (node (node (lf 3154452519) (lf 963857187447488540) (lf 3154452519) (lf 3154452519)) (node (lf 15638012103) (lf 9298122885732774887482) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 1153030365788028942) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522881) (lf 17181409464) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 17181425848) (lf 548869)) (node (lf 783718705347707014) (lf 1144001175226662940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 9371972912422530613306) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 990869989656068110) (lf 893027) (lf 893027))) (node (node (lf 2885787659) (lf 3375481) (lf 1153040265822011472) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 1144046255204073500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074416656582) (lf 103363489062924) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129454063665) (lf 972859988789903382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 1144001175831429150) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7600842279266732589100) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 6493920523659648335884) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653501) (lf 140748628738074) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18144022454295) (lf 1080966174210916410) (lf 18144022454295) (lf 18144022454295)) (node (lf 139650796044462) (lf 8412643134799017001006) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 140746884366348) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 1153049058693939232) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3211601) (lf 17181376606) (lf 1597579)) (node (lf 11879653541) (lf 1026916379263352860) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 990873288056193044) (lf 1859787) (lf 1859787))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510351) (lf 8412499010814847860766) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948559) (lf 103365233893414) (lf 16174948559) (lf 16174948559)) (node (lf 141303419117745) (lf 738672808569372694) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080563219) (lf 1080958477495304236) (lf 2080563219) (lf 2080563219)) (node (lf 134702591025317) (lf 8855274919476792344620) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 792710503452590092) (lf 14564384969) (lf 14564384969)) (node (lf 140204310388927) (lf 17181376538) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 87971601760398) (lf 963883579015348302) (lf 87971601760398) (lf 87971601760398)) (node (lf 14161600707) (lf 9372080992216517935150) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 1153003977508569102) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195173) (lf 104465954029606) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3318163) (lf 140752253845596) (lf 319495)) (node (lf 11611234443) (lf 963872580610506780) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 9298185947122674466894) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 846773496901402644) (lf 16175177933) (lf 16175177933))) (node (node (lf 6420178585566483398790) (lf 112159112134684) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 8855274911780210950174) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 12348842078) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 140749837615126) (lf 2023635) (lf 2023635))) (node (node (lf 5972893717) (lf 1026916381478387758) (lf 5972893717) (lf 5972893717)) (node (lf 12416614568) (lf 9298122878036193493036) (lf 12416614568) (lf 12416614568)) (node (lf 16980353229) (lf 1153009474932572172) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 140753058463770) (lf 3326211) (lf 3326211))) (node (node (lf 2885984291) (lf 1080989263820882020) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 9298122882434240004148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 720654012013346830) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408175) (lf 104466222546992) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384583) (lf 3359083) (lf 1153042464039993412) (lf 1384583)) (node (lf 11068532857727317475340) (lf 1080977167783411740) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 8855473108646722584676) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 140750240251924) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 139647037456412) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833321) (lf 8412679154799943008286) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531272257321074708) (lf 140750642700356) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3080280) (lf 1153040261929697302) (lf 3080280) (lf 3080280))) (node (node (lf 10404098780955983101962) (lf 1035926877187244037) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 103366643826858) (lf 9297969756748374245422) (lf 103366643826858) (lf 103366643826858)) (node (lf 17248788641) (lf 103363489021964) (lf 17248788641) (lf 17248788641)) (node (lf 3326221) (lf 990895282852692000) (lf 3326221) (lf 3326221))) (node (node (lf 125906229436579) (lf 1144046255808168048) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 9298077849736501100602) (lf 5973286983) (lf 5973286983)) (node (lf 7584161865) (lf 990893082621476878) (lf 7584161865) (lf 7584161865)) (node (lf 3522871) (lf 1153035865627951152) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 140750643200068) (lf 286731)) (node (lf 1035923583015338118) (lf 918828887084204060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 9298239979323086733370) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 675621309711040532) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3473785) (lf 140751447769168) (lf 11476770955)) (node (lf 1433647) (lf 6862963501421172195358) (lf 1433647) (lf 1433647)) (node (lf 1071971074416623758) (lf 124804502077460) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419363561) (lf 140747554897942) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 945853788350218387) (lf 837764092583575557) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 29140480991253) (lf 8855220876281263800364) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 7674512144379207122956) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609204256988) (lf 936845484885409818) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 52229017165847) (lf 1144016568860000314) (lf 52229017165847) (lf 52229017165847)) (node (lf 21475229728) (lf 8412679163596036030510) (lf 21475229728) (lf 21475229728)) (node (lf 57731139018789) (lf 666610816484802574) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244315) (lf 8117360116132747804708) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 120959031279708) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 1144009971319816220) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 9371972922318135263308) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 828750302298767380) (lf 7584194661) (lf 7584194661))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155279) (lf 9371729702649489375262) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579145) (lf 101166881923120) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107209818288) (lf 828759098526138390) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118208171548823) (lf 1135001673023848492) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 8412634126500250615852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14765670602) (lf 990868890009681932) (lf 14765670602) (lf 14765670602)) (node (lf 140754603065534) (lf 120959030493210) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 104464276177038) (lf 1080977169327194190) (lf 104464276177038) (lf 104464276177038)) (node (lf 97926681079912863791333380) (lf 8486340042399976734772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 104463134310414) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 990896382766972966) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3391845) (lf 140751985426520) (lf 1368199)) (node (lf 12550758563) (lf 1135009369000722460) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 9298239990318203011150) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 104465953882132) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574514024582) (lf 125353251864604) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288719377) (lf 7896125284738862252062) (lf 3288719377) (lf 3288719377)) (node (lf 6241853523) (lf 107764756799556) (lf 6241853523) (lf 6241853523)) (node (lf 1728691) (lf 103364160110614) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 1080959577006932014) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 9298185928430976794668) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364418591) (lf 7231916387398939181068) (lf 69825364418591) (lf 69825364418591)) (node (lf 3547567) (lf 7674638256163890004000) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1144039658604183652) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 9371972909123995729972) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 7305658328797149446158) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260721) (lf 972880885416919088) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384581) (lf 3285391) (lf 8117504250012521594950) (lf 1384581)) (node (lf 95119232770189) (lf 1035945568885194780) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104501263) (lf 9372026978707803340900) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194343) (lf 990873288190951444) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 837756401169678366) (lf 10805715085) (lf 10805715085)) (node (lf 8855234388183685070992) (lf 9371909846634584522782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587159) (lf 140753059471464) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040507) (lf 1153049058022850582) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236557) (lf 1135006071070359604) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021037) (lf 8412553062806469427246) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248690337) (lf 7674728317161321299980) (lf 17248690337) (lf 17248690337)) (node (lf 3260687) (lf 140750240350240) (lf 3260687) (lf 3260687))) (node (node (lf 125906229502117) (lf 1144052852877934716) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 8486430117691059191866) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659625) (lf 140750105985038) (lf 128108608659625) (lf 128108608659625)) (node (lf 3473723) (lf 140749300285488) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 972891881070067792) (lf 1138821)) (node (lf 7046766631) (lf 1080958476085461020) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 8486430127586663841868) (lf 13758980291) (lf 13758980291)) (node (lf 1007659) (lf 7969669061156398088212) (lf 1007659) (lf 1007659))) (node (node (lf 909820592747806859) (lf 3219847) (lf 1044953867785846872) (lf 909820592747806859)) (node (lf 61026184060967) (lf 8412490003615593103390) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434573) (lf 103364160151574) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347177) (lf 855771900197208086) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3556974613) (lf 918828887084204039) (lf 3556974613) (lf 3556974613)) (node (lf 169328347742228) (lf 8412526040109193527340) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108004270018969750) (lf 8559955859918876213260) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1139544861982818492) (lf 140749299908634) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 52228882915343) (lf 1026932874152804428) (lf 52228882915343) (lf 52228882915343)) (node (lf 21475229728) (lf 9371909855430677545006) (lf 21475229728) (lf 21475229728)) (node (lf 130307766132933) (lf 828744804337893390) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359007) (lf 990893084097871908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 303109) (lf 3359063) (lf 108864268386374) (lf 303109)) (node (lf 3959791659) (lf 963869282075574300) (lf 3959791659) (lf 3959791659)) (node (lf 51132458639373) (lf 9298239989218691383372) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501029) (lf 720657310548230164) (lf 8389501029) (lf 8389501029))) (node (node (lf 81604190059559036492267526) (lf 86863432089607) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 8412526032412612132894) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948553) (lf 140749300326448) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 1153018271696814102) (lf 811059) (lf 811059))) (node (node (lf 963853893275631750) (lf 837765197128482862) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 7896134299634698403884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1720522) (lf 6493974566855176880140) (lf 1720522) (lf 1720522)) (node (lf 17249067249) (lf 114355518177306) (lf 17249067249) (lf 17249067249))) (node (node (lf 2214830105) (lf 1026938371710943318) (lf 2214830105) (lf 2214830105)) (node (lf 918844288368394372) (lf 7896125296833490157620) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 140747018027022) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326247) (lf 103366442483760) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335889) (lf 3539301) (lf 7674737355146901635140) (lf 335889)) (node (lf 26941055131685) (lf 1026932871938015260) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 9298185951520720978006) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 990893083024130068) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3288473615) (lf 126452897726492) (lf 3288473615) (lf 3288473615)) (node (lf 7583703085) (lf 9298077834343338311710) (lf 7583703085) (lf 7583703085)) (node (lf 6241804309) (lf 120958896332892) (lf 6241804309) (lf 6241804309)) (node (lf 16443547829) (lf 882787996645490710) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877013) (lf 1135002772535476270) (lf 14563877013) (lf 14563877013)) (node (lf 1414197357163462682) (lf 9371981911925203976236) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1576329145188270110) (lf 103366442188812) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3227913) (lf 103366442352672) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 1135033558256893957) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 9298239976024551850036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243881) (lf 7674638246268285353998) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424565) (lf 140750106263600) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646737) (lf 3457393) (lf 972886377472131142) (lf 1646737)) (node (lf 103915728511117) (lf 1035953265466703900) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 9372081023002843512934) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 720658405899059222) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 1035914784774340638) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 9371972897029367824414) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 828740406157099020) (lf 52232641470487) (lf 52232641470487)) (node (lf 208915598884972) (lf 104464342319130) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 51129237069837) (lf 918836583665713159) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551150198964) (lf 9371783754641110941742) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752254009504) (lf 1153030365653811212) (lf 140752254009504) (lf 140752254009504)) (node (lf 3195157) (lf 936836689732173856) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113556504708) (lf 837756396002066460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 8412679170193105797178) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 882783598598979598) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408193) (lf 118759873773656) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 990910677626093656) (lf 1204359)) (node (lf 11342766245) (lf 837765192095219740) (lf 11342766245) (lf 11342766245)) (node (lf 1695947) (lf 8412679180088710447180) (lf 1695947) (lf 1695947)) (node (lf 1941707) (lf 792714901499101204) (lf 1941707) (lf 1941707))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 140752253075548) (lf 80999653353768227677749252)) (node (lf 11142328842871013425166) (lf 6862972508620426952734) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12396716465226540187664) (lf 12349038618) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419347121) (lf 8117288050842128351254) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 810731505810817156) (lf 1026915279751708679) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 7600896322462261133356) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 8117243009348296425484) (lf 5973401625) (lf 5973401625)) (node (lf 1720444884832075870) (lf 118759604551706) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 88521357582479) (lf 1080976068271767559) (lf 88521357582479) (lf 88521357582479)) (node (lf 13356277955) (lf 9371972905825460846638) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 7305586271203111387150) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 990882084283973668) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1351813) (lf 3490135) (lf 990910677894529112) (lf 1351813)) (node (lf 90067113590792198824411146) (lf 1135006070465789980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 8855401038958056620110) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 738671709057744916) (lf 8389500973) (lf 8389500973))) (node (node (lf 113810124972175) (lf 95666571690012) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781442908838841073806) (lf 7600896314765679738910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 712787) (lf 15235252408) (lf 712787) (lf 712787)) (node (lf 2007267) (lf 972878684648833046) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 927837189676056622) (lf 1677910037) (lf 1677910037)) (node (lf 170427658059798) (lf 9371873825534146887724) (lf 170427658059798) (lf 170427658059798)) (node (lf 8389369885) (lf 7674566187574735667212) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 120952588042266) (lf 3195139) (lf 3195139))) (node (node (lf 10805829777) (lf 1080981567373705302) (lf 10805829777) (lf 10805829777)) (node (lf 1026932878649892996) (lf 8855364995867386429492) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143297191) (lf 855771899660337166) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440941) (lf 990893084903178288) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598057) (lf 3457383) (lf 1153035866970128452) (lf 598057)) (node (lf 11068262641749675245580) (lf 1144026463994478620) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707800064226900869260) (lf 9371981935014948159574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 990895282047385620) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 138546786828293) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526761) (lf 8486430102297896402974) (lf 97318524526761) (lf 97318524526761)) (node (lf 5973254165) (lf 17181409379) (lf 5973254165) (lf 5973254165)) (node (lf 16577781975) (lf 1153030366324899862) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437673631771) (lf 918833288956182580) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559979) (lf 6862999539014284247086) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248788697) (lf 101164465766412) (lf 17248788697) (lf 17248788697)) (node (lf 3178765) (lf 990893083829436448) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044227608580) (lf 1135039055815114759) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489704943750) (lf 7896125300132025040954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227529) (lf 104465953832974) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359031) (lf 7674737344151785357360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7379454317793767374980) (lf 3424627) (lf 140750776680518) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 1080990361923141660) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 1022405085738827788) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 104463671181334) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 1134993976442454046) (lf 1543675923) (lf 1543675923)) (node (lf 417827) (lf 9298239963929923944478) (lf 417827) (lf 417827)) (node (lf 12617969311018801217558) (lf 5534689831825006821388) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 208915598770268) (lf 87967238717466) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 51129237020685) (lf 1026922978548154426) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551866543) (lf 8855355985369596788782) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 972854491634925580) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 990879885260718112) (lf 3162391) (lf 3162391))) (node (node (lf 6912598055) (lf 1026907583170199580) (lf 6912598055) (lf 6912598055)) (node (lf 14027399365) (lf 9371909862027747311674) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 8117504219226196017166) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3547567) (lf 114361961480272) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 972885284000301124) (lf 90119)) (node (lf 8486285992611741450374) (lf 783720896249823260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 8855473085556978401338) (lf 15638143177) (lf 15638143177)) (node (lf 1007725) (lf 1044913185855619086) (lf 1007725) (lf 1007725))) (node (node (lf 1812062219) (lf 3408249) (lf 990906273539784784) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 1144052852273938460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936862535504150670) (lf 103363623280654) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488510992464) (lf 990874387567820822) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 783720902088310828) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 7895990184446622285868) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 828743704692031500) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224522429) (lf 101166881308698) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18144022454287) (lf 1135009369000722437) (lf 18144022454287) (lf 18144022454287)) (node (lf 139650796044446) (lf 8486430111093989425198) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859779) (lf 1153049057351761932) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 828759099465662500) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3244369) (lf 140753059119208) (lf 1335443)) (node (lf 12416524453) (lf 1035923578652311580) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921869) (lf 8486529206778466173004) (lf 44535388921869) (lf 44535388921869)) (node (lf 1663147) (lf 81370168901652) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155303) (lf 8486285987109820284958) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448465) (lf 140748629237798) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464107210014928) (lf 7305658333195195957270) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838725143) (lf 1080958476085460999) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025301) (lf 9297996777246626889772) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 101164465209356) (lf 14564384921) (lf 14564384921)) (node (lf 140754603131118) (lf 120958896275482) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 104464343359638) (lf 1035941170838618117) (lf 104464343359638) (lf 104464343359638)) (node (lf 8338874188302428700867) (lf 7527109350565335220276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 720654007852548110) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227941) (lf 1044936279760633894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3342687) (lf 17181409374) (lf 581639)) (node (lf 11745452195) (lf 1026922976333217820) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 8855473096552094679118) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 8117360107336654782484) (lf 16175177901) (lf 16175177901))) (node (node (lf 7600770206283894702214) (lf 113254932381703) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 9297996769550045495326) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 17181376611) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 891816090379272214) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 1035923578652311557) (lf 5972959257) (lf 5972959257)) (node (lf 12416614552) (lf 9371909854331165917228) (lf 12416614552) (lf 12416614552)) (node (lf 16980353229) (lf 7231862344203410636812) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 1153012774809681952) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1080989262411497479) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 9371909858729212428340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 8560009904213916385294) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440943) (lf 882808892869345328) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646727) (lf 3391851) (lf 140750642462788) (lf 1646727)) (node (lf 11068532859376786243596) (lf 1135020364117164060) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232238784583) (lf 9298194966416557129828) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735119) (lf 1153035863748902932) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 774706006386376734) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833297) (lf 8486466131094915432478) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531274456344330260) (lf 140752723771472) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 25233784920) (lf 990874387702579222) (lf 25233784920) (lf 25233784920))) (node (node (lf 10404224882845128286226) (lf 1035926879268028468) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104466155454634) (lf 7527109347266800336942) (lf 104466155454634) (lf 104466155454634)) (node (lf 17248755921) (lf 140750105968652) (lf 17248755921) (lf 17248755921)) (node (lf 3162383) (lf 103364831199264) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 1144052852273938437) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 9371864826031473524794) (lf 7047028807) (lf 7047028807)) (node (lf 7584161833) (lf 101164599984142) (lf 7584161833) (lf 7584161833)) (node (lf 3359035) (lf 1153040263674527792) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 936857586492899398) (lf 548875)) (node (lf 1384489) (lf 927836086473162780) (lf 1384489) (lf 1384489)) (node (lf 5167996995) (lf 9372026955618059157562) (lf 5167996995) (lf 5167996995)) (node (lf 909387) (lf 828744804740546580) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 3506553) (lf 1153049061915164752) (lf 13624254603)) (node (lf 26941189349415) (lf 7527046288075924013086) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071970524325265550) (lf 1022405086275698708) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419363537) (lf 6493974572352735019030) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 837764097616855084) (lf 1220629) (lf 1220629)) (node (lf 169328347856932) (lf 9297942734051098345516) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108004270019068102) (lf 7969660049559096819724) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609204256956) (lf 972874282441244698) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 52229017165839) (lf 1144016568389681159) (lf 52229017165839) (lf 52229017165839)) (node (lf 2621488) (lf 8486466139891008454702) (lf 2621488) (lf 2621488)) (node (lf 13134568226422340206660) (lf 1153002877996924942) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277083) (lf 1153018272636338212) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3391829) (lf 17181425852) (lf 1089541)) (node (lf 15637881001) (lf 837768490630152220) (lf 15637881001) (lf 15637881001)) (node (lf 59929625501773) (lf 8855473095452583051340) (lf 59929625501773) (lf 59929625501773)) (node (lf 8389533805) (lf 846764700808249364) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 6862999530218191224862) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174948557) (lf 103365904982064) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464106941382832) (lf 846773497035620374) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118208171532435) (lf 1144008872278605868) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 8855355984270085161004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1802450) (lf 76972122390540) (lf 1802450) (lf 1802450)) (node (lf 140204243271870) (lf 12751454234) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1318945) (lf 1135020364721520718) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 8855274923874838855732) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208364209916567371846) (lf 882783596853805070) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3227943) (lf 891803991993270310) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3424613) (lf 140752253861980) (lf 1630343)) (node (lf 12550758539) (lf 1144016568389681180) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301325) (lf 9372026966613175435342) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 882806691967041556) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 125353386082332) (lf 1187857) (lf 1187857)) (node (lf 7583703087) (lf 8412634118803669221406) (lf 7583703087) (lf 7583703087)) (node (lf 5973368901) (lf 108864268427334) (lf 5973368901) (lf 5973368901)) (node (lf 1108019663920054450) (lf 140750106050582) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563877015) (lf 1080959575597105159) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 9371972904725949218860) (lf 1531963) (lf 1531963)) (node (lf 69825364353055) (lf 7674638245168773726220) (lf 69825364353055) (lf 69825364353055)) (node (lf 3383707) (lf 8117360113933724549152) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 1144039658738401380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 8855473082258443518004) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274597) (lf 747675609777618958) (lf 7047274597) (lf 7047274597)) (node (lf 3309873) (lf 990895283926433840) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646725) (lf 3375473) (lf 936857580453101638) (lf 1646725)) (node (lf 103915460059277) (lf 1080981565829988380) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465414) (lf 9372081021903331885156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114734831) (lf 1153042460818767892) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 918821194462494750) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 8486529181489698734110) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 5460875833932270125068) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 792721498568917018) (lf 1007675) (lf 1007675))) (node (node (lf 51129505521691) (lf 1144013270325116980) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100905971885) (lf 8486340039101441851438) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752254075088) (lf 7969876222341210996748) (lf 140752254075088) (lf 140752254075088)) (node (lf 3293455) (lf 8117450185926272122912) (lf 3293455) (lf 3293455))) (node (node (lf 6641602578041397330052) (lf 774706000279355420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 8855364999165921312826) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404873) (lf 990896381156360206) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522875) (lf 1153049059767681072) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 990906279579582544) (lf 1204357)) (node (lf 3288670245) (lf 1135001672419213340) (lf 3288670245) (lf 3288670245)) (node (lf 1679563) (lf 8855365009061525962828) (lf 1679563) (lf 1679563)) (node (lf 614443) (lf 675621314274443284) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3375485) (lf 140751984640088) (lf 1155085)) (node (lf 61026184060943) (lf 8855211861385427648542) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396716465226540220488) (lf 124804636852246) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057856721) (lf 7231844335302459260950) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3557007381) (lf 927836090164428844) (lf 3557007381) (lf 3557007381)) (node (lf 101716973740197) (lf 8855247897879028072492) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108003719927611542) (lf 1153002877862707212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 12617973786) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 1026932871938015239) (lf 52228882882575) (lf 52228882882575)) (node (lf 21475229728) (lf 8486529190285791756334) (lf 21475229728) (lf 21475229728)) (node (lf 130307766132901) (lf 846759202847375374) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408159) (lf 101166076379172) (lf 3408159) (lf 3408159)))) (node (node (node (lf 565253) (lf 3408215) (lf 140750777450566) (lf 565253)) (node (lf 3959808043) (lf 1026919677798285340) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947140) (lf 9372026965513663807564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 1153009475469443092) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370651179753903570950) (lf 86870478536732) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131404458745999) (lf 8855247890182446678046) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948497) (lf 140752723509296) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 103366442270742) (lf 679987) (lf 679987))) (node (node (lf 963857191877664902) (lf 837765192095219719) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424645268) (lf 8412643133699505373228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 828750301761896460) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 140751447654426) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830097) (lf 1035945568885194757) (lf 2214830097) (lf 2214830097)) (node (lf 8412634141899923931268) (lf 8855355988668131672116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288199) (lf 6493974567954688507918) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244331) (lf 104465954111536) (lf 3244331) (lf 3244331)))) (node (node (node (lf 598033) (lf 3359079) (lf 8560181070686570725444) (lf 598033)) (node (lf 26941055131661) (lf 1035940071326973980) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629901) (lf 9371972927815693402198) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 101165002637332) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 131950321729564) (lf 5435957263) (lf 5435957263)) (node (lf 7583703081) (lf 9371864810638310735902) (lf 7583703081) (lf 7583703081)) (node (lf 5570600981) (lf 124809335242844) (lf 5570600981) (lf 5570600981)) (node (lf 138554908639412) (lf 1153029266813255702) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12416458905) (lf 1135002771930857479) (lf 12416458905) (lf 12416458905)) (node (lf 1414197357163397146) (lf 9298239971626505338924) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1576329145188204574) (lf 104465953816588) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3260681) (lf 104465953980448) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 1144040757645852677) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 9372026952319524274228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274569) (lf 8560081961807954444302) (lf 7047274569) (lf 7047274569)) (node (lf 3473717) (lf 990896383438061616) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384601) (lf 3482023) (lf 1153040265150922822) (lf 1384601)) (node (lf 130304812916909) (lf 1080989262411497500) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300615) (lf 9372081028500401651824) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 792716001010728982) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 1080950780913909790) (lf 14027202705) (lf 14027202705)) (node (lf 434227) (lf 8855473070163815612446) (lf 434227) (lf 434227)) (node (lf 52232641372183) (lf 7674485122781442850828) (lf 52232641372183) (lf 52232641372183)) (node (lf 208915598884956) (lf 882793492458504218) (lf 208915598884956) (lf 208915598884956))) (node (node (lf 18143888187405) (lf 927843783054671877) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150198956) (lf 7600977388355065577518) (lf 138551150198956) (lf 138551150198956)) (node (lf 140751985574048) (lf 8117504218126684389388) (lf 140751985574048) (lf 140751985574048)) (node (lf 3227925) (lf 1153035864554209312) (lf 3227925) (lf 3227925))) (node (node (lf 8412526040113757855876) (lf 918821190502694940) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399367) (lf 8486466146488078221370) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461640) (lf 7969885230639977381902) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440961) (lf 120958897029212) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 140751985377368) (lf 1597575)) (node (lf 11879653543) (lf 918829986595848220) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 8486466156383682871372) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 101165002080276) (lf 1941675) (lf 1941675))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 1153049062720471132) (lf 81000833945388945089052676)) (node (lf 11142328842320922066958) (lf 7527055295275178770462) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12396716465226405969936) (lf 12617277466) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057660081) (lf 720658410059857942) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 98966046916740) (lf 1026915282100977708) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447573) (lf 7896044227642150830124) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401673) (lf 675616916227932172) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884832075870) (lf 120958627840026) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 105014166282391) (lf 1135019265209892940) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624713411) (lf 8855473078959908634670) (lf 13624713411) (lf 13624713411)) (node (lf 134705543946405) (lf 8117243010447808053262) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277089) (lf 1153042461892509732) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1613957) (lf 3162463) (lf 118759873036376) (lf 1613957)) (node (lf 11745468587) (lf 1144013269854748700) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 9298122896727891165262) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 1153011674492731412) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 98964972404764) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 7896044219945569435678) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 680003) (lf 12752191587) (lf 680003) (lf 680003)) (node (lf 2007251) (lf 990893083158347798) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 927837189810274350) (lf 2214797335) (lf 2214797335)) (node (lf 20804059158) (lf 8412679162496524402732) (lf 20804059158) (lf 20804059158)) (node (lf 68725718491165) (lf 7969714092754625363980) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227907) (lf 140752253059098) (lf 3227907) (lf 3227907))) (node (node (lf 88521290481808) (lf 1135024762163740677) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 9298086853637220974644) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 7231844330904412749838) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 101166881685552) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 972885277960503364) (lf 79791760605869320014184452)) (node (lf 11068532859376786292772) (lf 963883575726948380) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898132620) (lf 9298239994716249522262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 103364025892884) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 138547391594524) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 8855364983772758523934) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241689621) (lf 17181728956) (lf 6241689621) (lf 6241689621)) (node (lf 139654554501334) (lf 936831192174034966) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 32437539397651) (lf 927840488210939956) (lf 32437539397651) (lf 32437539397651)) (node (lf 855787295844221098) (lf 7600869301964008489006) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832836769) (lf 140749837533196) (lf 14832836769) (lf 14832836769)) (node (lf 3195149) (lf 101165807943712) (lf 3195149) (lf 3195149))) (node (node (lf 99517145063587) (lf 1135039056553410672) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646665) (lf 8412634134196832010298) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 891813890819145742) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408183) (lf 8560181059691454447664) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138699) (lf 3473779) (lf 1153049061244076102) (lf 1138699)) (node (lf 130304812884109) (lf 1135033558256893980) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 720652914447876108) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 882787994900316182) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 1134993975837704199) (lf 1812111379) (lf 1812111379)) (node (lf 417811) (lf 9372026940224896368670) (lf 417811) (lf 417811)) (node (lf 12617996332616565440534) (lf 666609712409772044) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141304224719085) (lf 1044923081459761178) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164982626875818004) (lf 1080966172666970117) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140200551866527) (lf 9298077843139431333934) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 1153040261258608652) (lf 811075) (lf 811075)) (node (lf 3211543) (lf 1153042461624074272) (lf 3211543) (lf 3211543))) (node (node (lf 88859811084653856798556166) (lf 1035914782559158300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 8486529196882861523002) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110232232) (lf 936826794127523854) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178821) (lf 118760007991384) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286727) (lf 3162439) (lf 990899682509815876) (lf 286727)) (node (lf 1035920284480454790) (lf 810742494416699420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769540) (lf 9298194943326812946490) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893003) (lf 140747018584078) (lf 893003) (lf 893003))) (node (node (lf 2885804043) (lf 3424633) (lf 8560280156475442823248) (lf 2885804043)) (node (lf 8707709974640019669132) (lf 6420241643651337650206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 140747018625038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992432) (lf 82469680529430) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 783720902222528556) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 8412499018511429255212) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 846758103201513484) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664395965) (lf 103365904564250) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52229017165851) (lf 1135009369605242938) (lf 52229017165851) (lf 52229017165851)) (node (lf 1144019321196232862) (lf 8855364992568851546158) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 666610811921399822) (lf 1859747) (lf 1859747)) (node (lf 3162395) (lf 846773497975144484) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3260753) (lf 107764891746372) (lf 1597587)) (node (lf 15637749925) (lf 1080959575597105180) (lf 15637749925) (lf 15637749925)) (node (lf 51132458688525) (lf 8855464088253328293964) (lf 51132458688525) (lf 51132458688525)) (node (lf 1071986468854513834) (lf 140747420680212) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 8855220868584682405918) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595473) (lf 140748629434406) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014896) (lf 747680007824130070) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84023517438318590189256710) (lf 1080958477629521964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 9371783753541599313964) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311374549144) (lf 103363488464908) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061708850118846) (lf 12617236506) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 104464343359630) (lf 1035941173053407310) (lf 104464343359630) (lf 104464343359630)) (node (lf 1613893) (lf 7600896326860307644468) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 101164599427086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 140749837746214) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171591) (lf 3514795) (lf 140753059151976) (lf 1171591)) (node (lf 12550791339) (lf 1035930175722176540) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 9298194954321929224270) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 1153018271562596372) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 113258757996572) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 9371783745845017919518) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 17181376635) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 972880883672088598) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 1035923580733145134) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 8486529189186280128556) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364418639) (lf 828759097855049740) (lf 69825364418639) (lf 69825364418639)) (node (lf 3449251) (lf 828759099197227040) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 1135032458745249797) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 8855464075059188760628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1153009475066789902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 891816092124102704) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3441003) (lf 1153049061109858372) (lf 1187973)) (node (lf 103915728511147) (lf 1144027563506122780) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523106831) (lf 9371981942711529554020) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 8117540251321749930004) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 783713205641134110) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 8855401012569777553438) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1531274456746983444) (lf 140751984681048) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 25233784920) (lf 1044917583902130198) (lf 25233784920) (lf 25233784920))) (node (node (lf 10404224882845128286218) (lf 1080962875541815348) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 103916399665325) (lf 7600896323561772761134) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564335777) (lf 990896381022142476) (lf 14564335777) (lf 14564335777)) (node (lf 3211535) (lf 140750106132512) (lf 3211535) (lf 3211535))) (node (node (lf 125905692598437) (lf 1144052852743716988) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416069) (lf 7896134307331279798330) (lf 5436416069) (lf 5436416069)) (node (lf 108807456308923179341512744) (lf 140749837549582) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391803) (lf 1153042462697816112) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 108863999950918) (lf 548899)) (node (lf 2751782949) (lf 963864884028997660) (lf 2751782949) (lf 2751782949)) (node (lf 5167996939) (lf 9372080998813587701818) (lf 5167996939) (lf 5167996939)) (node (lf 909355) (lf 846759203250028564) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 3539321) (lf 990910671586295896) (lf 11476787339)) (node (lf 26941189349391) (lf 7600833264370896437278) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 103364025933844) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 828750302432985110) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677893651) (lf 837764092583575559) (lf 1677893651) (lf 1677893651)) (node (lf 169328347856916) (lf 9371729710346070769708) (lf 169328347856916) (lf 169328347856916)) (node (lf 972895731106496662) (lf 8117234002149041668108) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609204125884) (lf 990888681219162138) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 17044242358287) (lf 963882476215304197) (lf 17044242358287) (lf 17044242358287)) (node (lf 2621472) (lf 8855401021365870575662) (lf 2621472) (lf 2621472)) (node (lf 13134568226422340206628) (lf 675618011176157198) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391773) (lf 103366442385444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 106501) (lf 3424597) (lf 140750643232836) (lf 106501)) (node (lf 1400875) (lf 918833285130780700) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 9298194953222417596492) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 7969714097152671875092) (lf 7584194637) (lf 7584194637))) (node (node (lf 43433863553039) (lf 3539327) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221903) (lf 7527082316872943042590) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 124807187660848) (lf 14027432081) (lf 14027432081)) (node (lf 9445818463007429755056) (lf 7674638250666331865110) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 711652314142883974) (lf 810743599364210734) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424759956) (lf 9298077842039919706156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1802442) (lf 140746883809292) (lf 1802442) (lf 1802442)) (node (lf 141304359002353) (lf 17181425690) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 2214846493) (lf 1135020364117164039) (lf 2214846493) (lf 2214846493)) (node (lf 125907840311491) (lf 9297996781644673400884) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208364209916567371814) (lf 990869989521309710) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3260711) (lf 1153030367398641702) (lf 3260711) (lf 3260711)))) (node (node (node (lf 139269) (lf 3457381) (lf 17181425758) (lf 139269)) (node (lf 6862972516324592599178) (lf 927853678659469340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 9372081009808703979598) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 936849887495585812) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 126450682527749) (lf 1140973581) (lf 1140973581)) (node (lf 3288703017) (lf 8486421095098641645598) (lf 3288703017) (lf 3288703017)) (node (lf 5973368853) (lf 114361826566224) (lf 5973368853) (lf 5973368853)) (node (lf 16980549861) (lf 104463671738390) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 1080959577141149742) (lf 10805780629) (lf 10805780629)) (node (lf 32439015923739) (lf 8855473077860397006892) (lf 32439015923739) (lf 32439015923739)) (node (lf 1576329145188270158) (lf 8117360102938608271372) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3178761) (lf 792721501656055840) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1080990361923141637) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 9298194940028278063156) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584161895) (lf 1153012773601722382) (lf 7584161895) (lf 7584161895)) (node (lf 3375413) (lf 103365904941104) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253521) (lf 3408241) (lf 8560226107782356140102) (lf 1253521)) (node (lf 103915728511141) (lf 1135024762163740700) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364581849158054887438) (lf 9298240003512342544486) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194319) (lf 140747421237268) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940557) (lf 927828393717252126) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026295952) (lf 8855464062964560855070) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775720983) (lf 5903597691702104670220) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072701) (lf 101165807435802) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 918836583665713157) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332548268) (lf 8855274920576303972398) (lf 103916332548268) (lf 103916332548268)) (node (lf 120960776274080) (lf 8560172032700990390284) (lf 120960776274080) (lf 120960776274080)) (node (lf 3326223) (lf 882793494203629600) (lf 3326223) (lf 3326223))) (node (node (lf 8412490009117514285188) (lf 783713199668314140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 9298086856935755857978) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 104463134867470) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 12752224440) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 114361558089808) (lf 1335429)) (node (lf 7046766629) (lf 1144008871808172060) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 9298086866831360507980) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 1153003977911222292) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42333143965709) (lf 3391869) (lf 1153049062452035672) (lf 42333143965709)) (node (lf 11142328842871013457958) (lf 9297933719155262193694) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12396576851988690042896) (lf 124805307432986) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507057856689) (lf 7305631311597431685142) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83417800140907063963435012) (lf 963864887183458348) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 9371756731943835041836) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 846759202713157644) (lf 1777753) (lf 1777753)) (node (lf 210015244730478) (lf 12752191514) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10551960966121102983182) (lf 1035940071326973957) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1597507) (lf 8855464071760653877294) (lf 1597507) (lf 1597507)) (node (lf 134705812644037) (lf 855766402102116366) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178785) (lf 140749837729828) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155205) (lf 3424599) (lf 114361826525264) (lf 1155205)) (node (lf 3959775267) (lf 1035926877187244060) (lf 3959775267) (lf 3959775267)) (node (lf 100344237589254090412032012) (lf 9372081008709192351820) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693613) (lf 6493992585651732906004) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723237347941498886) (lf 94567060045852) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 9297969747952281223198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8855378520966094717072) (lf 140749300523056) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1666398938913718322) (lf 104465953898518) (lf 1666398938913718322) (lf 1666398938913718322))) (node (node (lf 963857191810515078) (lf 918829986595848197) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 20804157478) (lf 8855364991469339918380) (lf 20804157478) (lf 20804157478)) (node (lf 8389369933) (lf 846764700271378444) (lf 8389369933) (lf 8389369933)) (node (lf 141304291885296) (lf 118753564753946) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10625473221738958618640) (lf 1035945571099918422) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1026930679425286276) (lf 9298077846437966217268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805324288167) (lf 828750301896114190) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375405) (lf 882806693846089776) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335897) (lf 3408231) (lf 7969930296323065118788) (lf 335897)) (node (lf 24741897609229) (lf 1080976068271767580) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 8855473100950141190230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 1044936278552674324) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 131948911755271) (lf 2214731789) (lf 2214731789)) (node (lf 7583703057) (lf 7896134291938117009438) (lf 7583703057) (lf 7583703057)) (node (lf 6241853509) (lf 12617277534) (lf 6241853509) (lf 6241853509)) (node (lf 17114783975) (lf 7674737329858134196246) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942553) (lf 1135002772669693998) (lf 14563942553) (lf 14563942553)) (node (lf 11585104749883086422042) (lf 9372026947921477763116) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357382309134366) (lf 882806691430170636) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293449) (lf 936849888300892192) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 1135039055815114757) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 9372080995515052818484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274537) (lf 1153018271159943182) (lf 7047274537) (lf 7047274537)) (node (lf 3506485) (lf 140750240481328) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646745) (lf 3359091) (lf 990900775981645894) (lf 1646745)) (node (lf 130304007577741) (lf 1135032458745249820) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 1022398488668962828) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 101165136298006) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252850316) (lf 1080950781048127518) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 9298194927933650157598) (lf 3959857203) (lf 3959857203)) (node (lf 12617996333166656897094) (lf 639588119208902668) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1711436586065690716) (lf 972865486348091418) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 51129505521685) (lf 927843786880041018) (lf 51129505521685) (lf 51129505521685)) (node (lf 138551150149804) (lf 7896125293534955274286) (lf 138551150149804) (lf 138551150149804)) (node (lf 1153042465383121056) (lf 1153035863212032012) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3277077) (lf 972865486751203360) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 927828389891653660) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 8855401027962940342330) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461608) (lf 8117459183229922230286) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473729) (lf 127555966795880) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 120958627856476) (lf 1204363)) (node (lf 12416524455) (lf 927837185984806940) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 8855401037858544992332) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 103364025335828) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 140753058463838) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 7600842271570151194654) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448525) (lf 103364831240224) (lf 14027448525) (lf 14027448525)) (node (lf 141303419314385) (lf 8560009908611962896406) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 98966248267908) (lf 1035922479140667397) (lf 98966248267908) (lf 98966248267908)) (node (lf 134702859493557) (lf 8412553061706957799468) (lf 134702859493557) (lf 134702859493557)) (node (lf 729161) (lf 1153003977374351372) (lf 729161) (lf 729161)) (node (lf 141304358953151) (lf 12348801050) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014166282383) (lf 1144026464464650316) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161584323) (lf 9298239972726016966702) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 675618015739559950) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326241) (lf 828759099599880230) (lf 3326241) (lf 3326241)))) (node (node (node (lf 122887) (lf 3244383) (lf 140751985410136) (lf 122887)) (node (lf 11611234467) (lf 918836583665713180) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 9371909873022863589454) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177957) (lf 1153012774004375572) (lf 16175177957) (lf 16175177957))) (node (node (lf 113811198697611) (lf 102263507337244) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 8412553054010376405022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 679955) (lf 120958627897436) (lf 679955) (lf 679955)) (node (lf 2007219) (lf 101165136855062) (lf 2007219) (lf 2007219))) (node (node (lf 5972893719) (lf 963865986695086126) (lf 5972893719) (lf 5972893719)) (node (lf 170427658059798) (lf 8486466138791496826924) (lf 170427658059798) (lf 170427658059798)) (node (lf 1810637) (lf 8117288045344570212364) (lf 1810637) (lf 1810637)) (node (lf 3260675) (lf 127550328913946) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 1135024762163740679) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 8412679166894570913844) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 7674566188674247294990) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506477) (lf 1044936280431722544) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1187975) (lf 3309929) (lf 8560262135479863541828) (lf 1187975)) (node (lf 90673421184014633310388236) (lf 1026933971449659420) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 9372026971011221946454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 140750106034196) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 138546786828295) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 9298086841542593069086) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531274456747098180) (lf 17181409403) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 25233784920) (lf 1153035863883120662) (lf 25233784920) (lf 25233784920))) (node (node (lf 32437539397643) (lf 963869285229969460) (lf 32437539397643) (lf 32437539397643)) (node (lf 104466222637234) (lf 7896017207143898185774) (lf 104466222637234) (lf 104466222637234)) (node (lf 17248788689) (lf 104466222252044) (lf 17248788689) (lf 17248788689)) (node (lf 3244301) (lf 140749837697056) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499043) (lf 1144046255673950320) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 8486421110491804434490) (lf 4899528773) (lf 4899528773)) (node (lf 7047258185) (lf 936849887092932622) (lf 7047258185) (lf 7047258185)) (node (lf 3424567) (lf 1153030368069730352) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006739467) (lf 3539315) (lf 972891875030270032) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 1144040757645852700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 792710506875322380) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762097385646) (lf 891795194289274902) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812127763) (lf 1134993976576671774) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 9372080983420424912926) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 5903624713299868942348) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719069) (lf 140748226035738) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164982626875768844) (lf 1080966174076698682) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 140200551768223) (lf 9371864819434403758126) (lf 140200551768223) (lf 140200551768223)) (node (lf 811043) (lf 990868890144440332) (lf 811043) (lf 811043)) (node (lf 3227927) (lf 1044923081460269088) (lf 3227927) (lf 3227927))) (node (node (lf 127005338443943) (lf 1080950779503951900) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 8855464078357723643962) (lf 15638012101) (lf 15638012101)) (node (lf 1080992018976014504) (lf 1153035863346249742) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3195205) (lf 120959031246940) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p37784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48b291bc2f5066d1f1633181fb0f8a0a6a3e0c8a50f8148d633784a30d4948ce08a88dc8fcb0b741bb43518dda08d445287e506a1344e01b803b0d4e18841414d09807200dc01e8d130b163422918c66b0b8148be87187f0a45b08c414b522b90ea213a914c65f0b591d4e440875300b91e7e41481b70fde1e7a903c49b240e0172905c05d24160752913c84d1112226a3bdc8910ef548560aa921490f3226443c86b6a43706dc90d877e8ee7224c3b9522581f6049a898c14d025d1d76898875ca4470f5c2465221896a01ea90fc33911521f7e44487de90f7222443d86b68fa322643e8521d8f2e1d964488764a43722043cd514989ee45242d6482390464866449875ca42f055c90ac0f100f5484e079807aa4231d74449877ca41f0e9c26f520d80ba075c905c7a30ea148263f387dca40f1d4c44088248f4b22043d252059396273403d520381d201ea900d0af071947fe0ac807aa3fb0b7433882bca3f713041d183d2a3f308540ea51f78cf2106c39691f58d8614aa8edc52f0a5a187c8ed46f78c761bda8bfc67b22fd47ce36b86730e4d1c663768718906f222441b51f18a8214aa8f7c0f500f51fb63fd87eca3db1f8442dc87510b547ae11990a6a3d3131c29548a3914645528f3c61b0a6547968718894a3c71a1c8f0c2c30571477e3768350a3bb14cc8edc6c30e59429e37690a6a3b31c3435f835c9037229440d514b8af6452a8ebc6eb0e31475607380c4a3a7188c3638530a3a3049419f51cf877e16b28e6c2290695472e04c83a90875121e2508486a3930b141c851c78822115a8e2c3ff00f545e6852836321560c148bc51c38f2e1e1e44887868eab1d5402e50a58c4a092c12690a4a3830dec39551bf8b7217ea8dec6430d4946ee0b58260a373196487c486990d2185a8dbc66d0e4946d62a090d30e1d46ce0928ee8a3631b6439251af835e04940588198a35b1ba438c51ab8d9646a6182830722ef45dc29950298c4a40a244bc6250a5d1d163a28896a34f124c34451a5848e189a8d1c305060e45d431351a1848e0dec33d872d233f1b141b2519d818212228cdc24706f619ec1ae91998d8a1cb2851c421214609341b1471b8cca1c6a8cbc66d0e55465644b88990fe5464e337911ea3230d94365852ca31f0df4396518d81760b9a176c22b05cd0ba6176807105d1144e30f90b88a1f144c361850ea317199c8aa51898cde189a8c3c41d083200aa378c6eb0de246163e487178dd6197c38b45b18af616c28c1c41122b9460631c86faa2ff0dec39348638442086c2d0474d8e9a218c30b517d8df2185c44a88a510c545ee40b88470f7d45e618391778842107c0155175882e104c0155173892610e28b8c36b0c9e0a028b7c2d30d0d45b642c88a8a2d71d3445190f8a2d3151c87c481590ea20528b3c6310926459620580990871458e3439161912e2264437515fa15a21b28aec651223d456e32c9154a2b30b4c34451578b021b3c32385a0a2ab1bac38b51539ed6398c0ba8d68a2a3030412383790579453e2c0864b223d1f2689d88a28e971d2c3e447c58b5e1f1442cc88910b1453611882c7052d0d161a28616a2970efc2d8514990b621d441c5147891e1a228a2c61f0a650d5e11a8356a28721543a68895228318b489fc6e90de544f62478684a277229444a47c790ea1f1a89cc7c710ea22aa89bc0cb0192007c0378130a26b080c33b82068eab21ac3aa513387360f5219ac03b043607140f8432b86561afc19a42a5809608741528202814700dc13980a2a263224c3cc4167898214b20b2c16700120592897c10502061b32896c2ff06b944ae33880ab0146190c04682490c4d44a636286cb0a19449e01c815100f544962c185bb0c4d448e0e281eea24301341d0841107a5447e1208626a23b05642029118a237104431351198096087c03d5117870219ec1c25115a20a0294889c23d0ca2444620a8626a21f05540de510d809a0fe403d510b9f061a0c7ba51098b061b5c366510781d606f2882c0370145219630b85af10ca226442b47a391261e8a881c21b009607141035101854a43fe025821d041100160068005000201741e0874f100f224440350fd83a61d1a87dc6470d9e1c3287cc6eb0e3943de201807aa1eb43c437c90f3912a1d343f2887706a2184435b50f18c061824877c6b706a221ec44487e8a1db040408e47478a720ea404c85790b2221343a387bb8f76204c875d0c30c2a10ea874c67d0919439e26090bb0a66439620f83d4a1c722943f250e1881610e2851c6cb0a6540a6125824d204f428c2994d5fa04e357c2159028a18718f486150bf8af218dc85f50df85fe0cca86ec1a50556068a2cfc5810b3d436e30e8712a1b31dfc4408768a1af073c161825ca1ab105429850d38d7a14c2868c23306a9433e45783910ff31d2c3fc50cd8982432e20d852aa193106c29950c78c761bca862c8a70fcf22643f350c38132098a860c2f706a142fe0e98590a17b0ffc2fe48218eca224441050bb883642e62608532a16f1bac3338231216b1c5c30b88a7068b22644324343868a01d41a150b38c721bca1abc2f906ad42c61628667071a1c5c857c7f1215b229445147498e9222b2855c5310d960d8a854c4c10a55429e17c8350a14b14c4851c4c7099200aa850c3a107b517de037807505e117d62fa80790bed) (ReplayFast.packedGroup 6 0x7142d052c387360f4a960d1e506a54afe2a29286a57b088410152bb82a20d0295cc4db1cdd4ade0de8574a56b146427b52b38c8e1b3c38552b1a39e4abe36f92ad9066220a955cf791ee213c475048358e8a20d21d8c6490762167a954c85b239d4a9e12382c0a51b191c94652a58e8a2212895c40b22554a8e0a5812ea54312942ba529f86360d0a94ec5cd0dc14a6e11685fc86bb091c1ae52998a82433294bc5cd252b18d488a52938752418a948c73b0ecd4a3e3bd8742a51b1b3c2cf528b8d9e191c944c5410e154a1e326870aa4ff186c3855271893e104424152298cf646c2912c67b0e55485626f883110a147e60d78f78a3e3106c8f8517da3ca0d528a6c0e90191452633c91b0a26f187c392512b8dd208d48be51158752163287ac22b0bf943c607380c8a1cf08c443044858c3e1212868c39b07ad430633c8724a1631ce43a14d2b8a321b7a452c6e921e92266023927e883b006420e48938af64522448c0372255222601b91148c0b181487848878dd642c23e2c57b0f89220602690e68e8f18f43a3471d8af61c7243fc1771a5521f637690c090ef010491248758af648a2439c229242921ae37690d090d300cc8fc46f78dd21bda433c14b0681215632e914c9097012489b411f806e047a1aac6ed06a916362bc858c822f00c408b45ad8af616b20ebc03303ad076601981d883ab00cc0ea43ab806a0eaa04fc02f013d026e017809a813b00bc04e40a1805e0282093c041024d02ce01f80b2816f00fc05b40b5807e02d20fec04303f9076e01981da878701141e143c5808a0f121e0c04507810f2602283c8878f01141e345af8af616ba3dcc8990f711e3e44c878e905b226441648479132212a3abc8a50ead20ce4528854904f229441947db914a1f6a3c9c8a50f251cfe435873e900721ac40147af90d61eba3b0c86b0ec11f2e43587ca8ed721ac3b5480d90d6209a405c86b10191cf6440873c9003220440047ad91021eb23bfc8810efd1dd644087748ff7220440547e38ff61f8a3ecc7fb0fb120ee423883a9063211c4184817908e205a3c8c8470f21218643a886890bf21d4439484d9112221a3e9c8890fa520be444882e908b222442647ef8fde2112402c7ef1009210e3f7886090531fbc414480f8fde203a41ec84310bd1f3642187cc8f63210c3d847a790861e9a39dc8930e751ffe44987fe8f13224c3c4473991221ce23dac89110791ea644887a88d6f21fc35b475990fa1ada3abc8770d6d185e433861684771ed411d405d8eb201723a8c75700b91d3e3a8805c8e871d3c02e40118e86004239fc73f00211d063a080108e7b1cf4008473b8e76004238dc6eb0e350d4e37683528df31ba437c50b38dd242ca2c7c5790b1d16462bc8590a1fb18f487e50e5809a439223ac04d08e949860239270a133191484c43a58b0a0e92898c0492261475602391d4a463160c9184e9589423a528fec64324c147ee02691faa38308f48fe51718cf6470289ac04b2269028e07680a290c716044315133809a44ca8b4c24122e1454633e9150a24719948b450a18436448a101c04b040508160258204840f012c103420b8096082a1ebc04d07ad0f6e02683da87ab01341ea43d3809a0f4a1ecc04d07b1161e02690a08413012c10441ef807607ba054c0370151029601b80a4839b161c0e6411d8072047208cc0390231031e02380c68197011c06545c78b06171a876c03921d904c60248130826701240994137809204da09ac0490269032602380c88187011c06140c5808e0312053c037014d02ae01b80aa823700e408d412f809204ba942c039023d16862c085a08b4b16042d245c58b0617122e1c5830b8517062c185c08b7f160c2df41ed807607b20fac03b03e907c601d81f083e700ec0f943b5807a0ed21d9c03d07650ee601e83b8876f00f41db43bb807a0eea863c6e9218d168e2c085a28b4f16042d35273808e49ca91dc64524754a0e29f852a8e731ce4008528181ba03847ab527f8186023c93ec0910c4d49ee02e81170ee61d4293ccf031e8a06146e752779dd6425c277909ea4eb0494775481f903e0b341698b0c903f2e7c1628b548e93130c262802a8e3b197c2d744718dd61994238871d0e92207a939c0e908ee49c223ac47521c949c604880c4a4df011c02582baa4db49b42a3854d15d149b656f926b8a9630f2934c63703a60972933c04d0a1d497e2bc857b18c94266172925ea0c3067c2ba4f9ba1323e6c2c59060a4cb3c4c0b58d50a44739640b48f22883b008c20e9222a4c7107405e8092874b0fdc1fe83a49a5705a40ba8d2a9d3705641a04e958cde10442444dbd9b7a3a540c78ef49b833be474d818f1b81498633784a10d55497e33784a70d5549768568848a4b715ec33181fb0b5d4966319913ea4af090414147bd90ea1ef264bc16f192d49561df8faea4a73bb4714816f1a65494633784a3091542be857838ea49f18cc379524d846a429a37ac6e90de9430611a90c0a497099c31352499c6a350c0b78efea48f19bc25186aaa27719ac35348a3a276228a40ec875103949169228d3702de3bc2922c16902ea349a8c2c8a10ff20e32379c6e9230a1bca91fc1d3247d490e17b830ca48347b491b523f8c6e15e417a858f247b0c34427c84f10ea1f5291dc03700760b7411e8282a4731f3c186522d858a)) (q (ReplayFast.packedGroup 6 0x18a43278647140a288c169944f8bb21a1c9df886ca88f513c1b69446a89f513c8ef863105ee28141b68a18869f18441a78878a8cf073c0e985a11445109e2138a270c824a22a31c5e90cd61a92a2ec1b90a4a15d2a2dc66d2361109e21385410e1d109e95f8a1d2512193c3238709140a516c50d86ed0466288c2ec8579140a18bc34082e928c60b4c2fa8fe728ba1a1c43787b9068a109c13054658e9a1edaa31ca050d020ba41698feca8c321843ac545fa70e4552a2ec65925aa28aaa2dc2510d020da417482d306863f02950c1bb25414c0e9dd82f52605516621d881710a1515e1ff83baa8ab0bd43ab54538e6a4afaa28c7352511513e32c90b4a89b47ac917d22f0719512e169838ca89308cc8ef544784662812a22c22d069150a632c85d9285245528e3c49f238d510e0928ea0a8831b14196543f8a761bea867c1af219e4552a1ec62d0df550ee0f5864b050150e6423886ea86f4ec445454358bb250ce2c7942f0dc150c62ec858ca85f211c44252cfa59e222a9a4d22b269150b62e4885f0d0d50ae8af90f8a637192c98d5429a2be1a129f0d3e107654e4e0b9818f279d04a6012801f02524e4a9b5d12f282d44861eb83d322424daaa13c109020e1b32a12c08901c6441405293c30186508e208867d267150861e0941f901e1dbaa0ec6770571118630c861f08b51166230861b08b1506e22a84450c4d1e7e06f879f092d5066182824b06c5505e0a78118a82b052c10f83468f6716ac0fe83c7101e1eca88dc3b70766192488d5413805e036c3a154118b2611241da540f8b6a140c1eb540d8c3a189422e540b82aa03948e254098642046aa03c63f0bf5501636985a68917203c3c24485890a122a3e6c04500823b623d0c6730e59176e3a887cd05b1172e02180330382172c0fe87a90f421d0c2ed81d6a7c74f8c3d0535780ea4d5a9ffd3ff20e9500e33d837f0e55500630c861f08b94ce63289338a7ff13d477153c781fa4f1a9fed0e3241b1fc41c745d18d06427a2e5c0330ba2172c90653fb82b20d229fcc4c10a194fde0808118a2c718b48b153f587ca1d4a9f9c07905dd4fc61c7919522814fbe09293711dc54fb630d862505014fae32786d10e254fa6220844f0c4d4f9e20a845ca7cb0c0c1a353e38f5207f29f0c49f07a516662cc81f0a7bf140c29353dd8436080a004c1170012026a9edc50502654f662cd83b6a7af111c1d953d58ed621029e9c3d527a31b6c28853cf80fe02d404e93cda4321d9a9b6c11726da049a9e5c07f016d4f2607f8163024e1dfc3c545978b2e0eda9e3c08101364f160b187870eb54f0e04480e301894f063f893bfa15a455285ac6ed0d6642d29dec8ab22a91ace35990c5a2aa43148ef5163a2c61be29ddc2f506194ee60c4813d274a03fc3b4877f024d471601e91c4a76f0fb406f9206a76b137c4168884a76747948f553b1909a1b829d7c6e11116220c91590ad0b1a4eb63009154a7571d5c44153a985f222929d3c0d301a23d2a9d2c0850169126606f80d51b69125624a805509314e8e3378488a7430544199539f81ce0aac44c539d80ee01e41a4538d80e24e329cdc4c10a214e66370888b110a216c3a285ad0c0244fa9cbc14b06914e563f78784a7271d2428853918e2e45b443a538f8d8a1b2c288538d80de0d22868c3f321a14e2e3e38298a7131c5c94e9387909a22a29c2c2ab01ce0b9a9c1c4bb10f14e06120937926a14dfe0a99284a6fb09041b0537b97aa31ac87e8b56a6f31afc1b14199824a066423384fca6ef0c1c1b153758f921bd29b9c0eb01554dc60a48134a6df0394064536d8ee61df29b5c6750c4d4da63ed87ce9b77063c6dd53678fa60c3a386c6d106d20bfc386861d06c54d963dc87f2a6c70bd49b0c115061d4d7e10b8754a6bb12ec27c535b8c6a4cca9acc2f706a54d5e03782eea6ab091c1b25353824a4d3a9a8c64f06d61c329a7c2f5067122b645691d6a69b18841b2534b80de04629a4c1cf0b1d4d1e33a86db07a216fa9a2c1d30b1d4d0e17a887aa683199c87c429b81620a6a99fc6d10e194cf630486f8a67708f41425339847a189a99bc1d306192cb631c8b2ca66b19ec1bd872ca6670ea42c8533183ee0cf28c3d1870c4d4cbe37c87c923ad4cb636d86cca657127c20892d98cea4b62994c649264f1b4c2cf532583f60cda991c0b10f8913e6092851909f14c2e17c930aa643146426f531f824a0efc27e531d828e04ba98dc1eb0b414c660fd8296965b18ec596531783f6496c8f6d1ed066d4c562bd887aa6270bfc1af50e78cd2439a988c5c90b814c3e3ab8894a61b1d4c3b4530b85ea2eb2984c62505094c1e17c8352a60b053409a53038fb21ada980c21f04114bfe25b856ea5fb0b141c652fb82aa0d2297cc15b06a54bde36c872ca5eb153438d4f778aca3ddc77081891c013dde2b585651eed4bce0a4812ea56b12ec95a52f183d6192c2d352ef86d21c4a976c67d0c4d4bae42687e8a5d312ec26f52e785fe1b32972c84d0dc54b8e45387450df14b8631986f8a5bf023c06552dd848244b296dc08b22094a0e20a9282a5b30f4424152d7873e0eca96ac6d725a719cc39252d18ff62092967d22b0b194b362e483bd0b7d4b160588df08b8b16fc2e286190cee218c9628202a597145c36f52c98f9244fa963c6770b7d227e418889ea58b) (q (ReplayFast.packedGroup 6 0x462a83c22d044a1682a82c80b0eaa000c1e05503811e0a8c06350f781ea43daa80c021018d53fe01a83e90ea94f5e1fd93d6a9fb021405954fb864a52eaa7cc6d10d9e07c2a7bc84710ad53d636390c8a77303449dc54f3900e0f0a050c42b01b60282143c03b006e0a1aa78c0d729df020404d53f7828e4fdaa76c37f0e5953ae03a81e525094b461cc92d0a9d3113405253a186864e841a4520b8382482aa73d3870e2d00263b98008a9cb039c15582eea9c7006402f80a4a9c308a41a454dfa98e0462a6ec089018d4a2632786bb2512536e2a08712a9b351ac34354d78f02049aa65c0d70102532aa6ac07100de0d2aa5cc07700f20d2aa14c62b28514a2635d864f29724a22a69c14f25094b4627692d0a9a3173c2ec8a72a99f033c3aa54cd82d6035c04081832997026c3aec75d036d532687187cea98f007c05254c5827a049aa61c0a5003e046aa60c2e50d55490692d81fb248122ee45c88bb00f552fe1fd83b4a97b0b8c11686a6a977054494254b98e0a474aa5bc7a90e8552d616e86a6a967188c3638532a9631fac3e39318a95f1cbc8db54ad8d9e1c4a98dc6d3263546fe1fc91bea93f0104a4f8da2a5a30fb423283c125a2125aa55c64b0b3d4f6e0a693daa953053428294a4a37f08848df54a787360edaa52c3f70a4d528e2de8206a943106c24445098a12142c366549f8086373ca4f93971bcd527e10f8de6a93b1e643b98116a93704040a38132a90b07140f652e581da441295ec5c7257a16fa927c5a7044e167a86ac651050d288e07680f508b51a4634e86910c4d27be0248047035513ee8d589ee89f340a41b1425d84ba28a486a8a2109f2289c25d8ce9143a18e429b84fb227e18fc44d8a23105e0ea49904ce9882a14fc29744fb89f628ac12e8a29249e435451084f9144e22e445d86390a6e1bcc9978a250a8e19ac50f841b2052189a4f7d02906c9209e8eb92e5115113ee27c8a270cda4354510825d0e6628a48db92d5232e1ae436286c30d8228941be8ce913de2814322911f0a32049437188830fb6209c19c86b509f60efc20d8a1ea1ab13e451390d5143e128ca4d8a2b04ba28a426092830836287496c8639144a197ca4250d589824354a4d8a2b0cca097451486f5112a42b4a4d9155145545ae8b58882a93713e451394998e66516aa4bc02503e1493e2c18581144a493c51154958ed61e32a44c641239f0da499f4e9991061b8a357c1d326051ab635786190d59286632184ad0d4920d62bd91ce89f35224515949506fa27bc50c84c11442049426481370d8612e4a4b87251d320974514862d09f220d489f4e998a92287c20d852f0ac6156c28c8e99030e3a0aa4bc6790e42287c2a48ee8a92b286436186cb291228ac9a6872ca927431c8b0916ea91b1be4958d2a50dbd47de2d686df077a145c28645cb842e172a8d4c65b0af6173c9584a1994322884a448a2b04ba4a0c5148a1d0c5a47dc1be89ef024a523450f84930a9246a438f94919dd2408ca47c14b026946a6a448a2b144246a4296855b0abe146483f548d84ba28a420d852b0a6a146437c92a9a54a1b8a8d4c725218219548d48a1ea3ef522451591f70caa195c39686d7144947de50c8a21291228ac12e8a292552523450f8679083647dc396855f0dae120c51283bd0b9e4e62a46d1a90e5a1b5c512857b0b9e1b8495691cea3530974514862d0c3e19cc2958a250a6a15ec2e791a90df14aa6316948914564b543958a250cf215ec2e78a1f235244fa419c833112946a6954889c9433286432d90bb143d28668d4948914561b6429685332176188c20a8a1f0d9a28742498a18a22b227442f868494335224515825d145218b436c85350df2227444d922b10be1f7c88a8685143217242e78a250ce61704a45c1f7246d46a645d88b92351522632c825d145218b412e8a29290f4b248aa548584ba28a426090d52907228c37c548187a21b6c286547fa17218941b251158da6288c2ec9114a8fb4b2487c547b8e8a44faa3cc5d90dbd435629a825d145214dc86a8a1ca8ef1934a3ac5430e254ae683292b9212951ce3f688af22a951a620a90b8a8cf106c241543383a650ca674c63b19d228ac86386f31136289442686cd0db62884884c5190dc533a631d82512212289489f889b109a1b8494e85c90b9e288c513863f0e6619b435285a10d4e12d411182e68e0f50bc36f46fd8dbe163e95685ac84bb09743678a230e0e33a439887350dfe1bf45158a270cb2176431586e1111648ac42f858d0b1e1a1c342916f074e0ea40e782c3091e281450e93ed08ad33a638385410e22193c3208a27140a0ba41698fd28e0f097438087070d9e288c3688a190d72519c50d836b144628140e9863705ea15e418687d50f9e1f64915888f0b221b8c26b84cd19d21d5aa33c2f728ce1fa44549469144e46dc5159471a2aa183c8ef546985ee1bb42bc85d90c561b84445888524561f4443c858d09aa0c3aa33c2f70dda15e4a23c7d3109a21ec1878427899e1b8a12ec4270e621cd45158a270cb21504a34871304ba286c1b4836b14322814a2394670b9251be8b7946d8dc251ae4268870a88f0b4ca2387f50719511e3e993ba84bb19648aa88ab1152229c3de87d30fce50dc2e485d9144616840e7924314320db4a238a050c2a181c169825ca2df18c48b754698cb2) (ReplayFast.packedGroup 6 0xc43aa877701f2045c1848e9aa26b56347218031008a1d247e883e5064a486c9f28f4901be1d3c3ff801f2b4e54c41fe8fc50732558c1d58045064a1d247e883e52436390c01880df0eaa1ddc3a1880701f2007c0128caf0b12162c7c381f103de0c2408b817502ee35247e694252a6a374423391352a363e82ad3c045064a1d247e883e52436390c01893e51e92037c3a1877b27ea1e6c03995a71d5a56bc0d7958b10ed56be7a481b703163f3aad4c169030606daad3d3e51e92486c72195a31e0e5676ace81b6a7cb3f3cad38fc727ca3ab402087491fa2564c7e483ef02ae486c7218031064a32bc27a84652b520ff47e283990782201c407874328261e1406a8d4910ee37440c09424ab53119427a8041064a006c00a951500f6352406680e5282600146e88765032a548aad3d3e51d5a01043a48fd12b263f241f7815724360c9400d801507ee545403d8d49019a0394a098dd10eca01fc7e7819508d202d2acfc18f02c54f96084855d0a59486e7218139028204ec0a18f491d5a3f2c7d993e524363f12ac9c4012b254f960138caf07fa56bca1383b70da60d1a90dc4dd2b411d26721801b0e92486c0a081431e9256a47e5521b8e92567cad38e4300620c9400d801527ca3f2c20295a91e92563403d8527019a038c07784e91ba23f24aaf921b10ee3ab42828f071f8e02141f0930d2a4556ae3cb81b6a7cb1d24721802727c956260aa8fb2a7cb136c26c8fc51f9a0ffca9647499a92567cad38e4300620c9401387491f96050c26d84d91f8a3f341ff83b30846111c7e480db07da1d3c90c809d01023c1a3a4d5a71c86009c20295ab1f9a13747e285972b1a32bc202801f0036005401285270e92562436693e51f655626ac486c506663a6e74d8fb2ab63509cad7c5070a4d56ae2028027195e56ac756814d1e0e149c2ae94a90a0e15647a48fc7284e3f3c7e481410b2e11940c383e11f8a10ac3cf55ab827603e4ad5811706123eccad6c1592a6d56ae20280f90ee21decac6855d1e92149c27495271f9d569e72195a72b5635240b78f06ab57007c00d80eb014a56a47e584db09b23f142288fccab531014ab455a79e9205a478355a589b655742288fc4851315747e5427f84fe187414455a380363c1c0b4816f1e9235240a49514ab2f099423184672b2d56862ae8fccab3f009402280431f8e528c7d0559d830e3f3aacdc799036d564e0ab80f32a6155aeab58e42ab13390c01395932b123f2aaccc0db1f91565e0c09564ab2b006c00a80cd2b1a01eaac9d58d2b230d247d9558f89d2149aac6c1591f65562e27a8fceab03122c1e24325864a3ecaab4c1572a2954d6135941b014954ce1848342a37f166c2fd4325841a009c1a18303237e0c94721953306664f64a9a5533864a390c8df8343041a009c369957d2a690c968df8343060608340128caf020a0c94a9986cd1f4216dc10351bf8686083401280271fa2085c7c383211c8646fc0f795811f96562c3289568ab170d0c0128fd1042e3e1c10682131f42080c89a83211c8646fc0f795811f9608f41428027195e13647e6941b2ad3136c1dc8fc4a37f08347e88343042e3e1c1908e43237e54d67e284db27f63f2a8dfcfd1042e3e1c1a181eb041a0d2401291bf041a3f441098fa1040e16a41a19569042e3e1c1908e4306123f1c756805b00ae014c07c802700ee01bc0ac815507663f2c7a4842309e2562c6a48175022e1dc43bb88070ec254d41e2558b803e4412a51c5b9040d46feab48ead00ae014c10680f9237e528c72192fb06863d241848f07030605a4a4ed49d036d56269ec958789b63f12ac2c4ef1f9d528e1068025195e054489783472a66528c7d051bfa37e0d0aac1c2031f4146fe35e86b9195e0c543698f87041e085c7d091bf1fa1560610693faaaff05bcaab557d87fe0edaabdc3f907ad55e60b78d492aef03acabac451014955ce0ac9571880a149aab7c01b002a0fec909556d81d60292ab5c4db1f9555a67d9814b041a0d22ab3c0eb220955960628dd0aac7108c21580a51a9155861038fa0aabf0614783555d89b60ecc7e2555b87360fcc1d953d581aa11a405a93d50aa9556606d842b0139555e040809caaab0f841e05553827a060c90d8126aaa308b403d554f819e10ac23493ceaa9b0ff403d554b80fe033c05a55498c7e1a9aaa3c3f707a555166578181031250946e855438112038c052554189ea0f02a9fc5651fa554f6113910ca1b3061c7834903a1b2547a480c903120201eaa9dc6790e5554e62b48fd2aa6f08b41a55535801a0272a99c20f1f660c847c353f5808a4fd2a98c015003601ea191d12f02310c5619183150d9954be1f08465092d002690c8008aa5b11441d9552b862a07c2a94c11b062e0c94366552783165312045c08b011a189aa92c59b07695216234818d01694f661ff93d88437086ca42552388ce02d2a90c18f052202ca053c07100f2029c01183b2aa3f063c9d2551d83365092a8dc3990b560f0aa8cc27505d1530632294c0aa2f038c8825515806e03ac03d447d88ee11f43135513a40245529f5c36d27d554461cf83b8855f11fc240862685470a8c157862684cb13c4093409f84b2027a12dc25b0c120992a87c07500f20edc013811aaa1b00a401283b700ee046a9afc033027e01041f8935eaa17008c063550982a6)))) (q (q (ReplayFast.packedGroup 6 0x3ab41448f49027a01040138103020a1d2406f83250e8652e47e380f91e0e1dc46a4801b002a038c74d8fcb02a6548e1fb807a9d3703e419280bb1e0e040475682891e92009c08181050e9204f402080df0e86060c3bd8e9aa97302ec0808ead01f20a247a4813d1e0e060c3bd958b024d503e0429522a7b3009c05d8103020a1d241448f4901be0404756813d1e0e060c020832501f24f643a1877b281e049c7e384e904ca3f2c0a99570a7b3009c01a80331f8a4f647c3540f87f203e419280bb1e0e040475682891e92009c08181050e921dc46a480df027a060c00d87650ef6049c27483d31f66118c893951f01c637423a4c3dd07de0f847e887491f8d1dc60b58081005e037c09e818300821d0c3c381628e9332bc1f383ed1f8a503c7e5428981760414081801b004e32bc0a787491f921dc4a9895151a920a241f783e707da0f847e88fc51f963f1ca07c597281e1b32144cf0702023ab40728dd1031e020401780cd00820c94a5c8fc708ce548c9c987691f9a1d4c09f8288a9733c1c0808ead031e00bc020832501f2009ca5c8fcb027e1d0c3b2877b2a7f4e94093953988c613a41e954b982023ab47838fcf08d256849c9c42f27251dc63b8921baa723f2a3b8c7711f8e0fcc90d8fc4a7eb135c7e6521b89ae3f342b18fd290cf06447e7477181760404756813f07ba01cc3a48fc91e0e03e400f802509e21dc47e283ff1fa2219c403877b04ca06040c78dd12a8a031423183c690cf1dc47e281011d5a04fc1ee807300820414192801f28263524aba852c8ee3040475684f1027e0f7403980f9003e0e643b888070ef6565c1e04771873200d40808ead09e204fc020832501f232bc3a1941301aa35246e894251f9e06042328265091655523a4c0bb029e564cab78fcb1f8a135caca40bb8ee24fd40a480bb1f96390c26d8fc50e92011401f8fc71ba20fcc07295308e93390c07c801f0ee23c1c9fa80bb1f96136c7e284d91f9a55e490d87491fa20fc419294b900621d543bb81170612219c7d953f5a9721d247e880bb1f96486c7218f492b0e3c1c0b48031064a54fc1f98fc727ea1e6cace553f89b23f347838169004e5574ad284231a92020404e92190f325672a5cc77101763f2c721802709b613647e28fcd29723d2406f80d71f9235241fd95a4a973033400f81492ade55d4a5c444789b613647e28fcd07e6556cad28447297356646a4530d87ea11ec1e9477181763f2c7219587261a3ab43a48fd101763f2c90d8e432b0a1dc47a483f12972561402095612a7d52e60208031064a03e41fd8fc901be1d543bb8117061252e47d9556189b23f341f88031064a009caae95a50846111c6a48fc901ae504c9fa88070ebe209404e849d001a173c1e2553f89b23f341f8804100620c9407c80271f8e0fccad28d4901ae1d547d987772a66045a9e5c423092d1dc605d8fcb1c86007c3b88d4901d654fa3b8c7711f8e0fcc9868ead00821d247e880bb1f960fc490d8e4300620c940138fb302aa54c406680e50e9e374490c93caa7cb111c7e647719c861d247e8921b01763f2c7568041261a4f941f88031064a0094aa295611a921dc46e8956b1f92119c06a83c7101f203c02e556b803e557a3b8c0250e923f44aa2930d01763f2c1f8921b1c8603e47d995891f860d040cf83092786045c2318771100e0f1aab0d30d1d5a01043a48fd101763f2c1f8921b1c8600c419280f91f665624ab783411f920c2406d927aaa8b16a42d59560a7cb00c4192802700e6033407580e527ea35246e8875f2797557403f842301394c3675680410e923f4405d8fcb07e2486c7218031064a00949868fc709e24f947a4956b1f8a551406680eb01ca03cc9fa87431a9237447e48769100e119c9e583c7051616acac1556b817655aaad1c4db1c855516721801f2a8a3f24aaf8d4902f656562b08fccaabf112c05255458e923f4405d8fcb2436390cac49544aa7f55d4a9f554580820fc4192801f09b23f34aba8d4928261dec43b9535830206f29f2cfcb003e05d40bb953527ca35247e6840700e655d2986c0bb1f96390c98683f32b0d4c3675680410e923f4405d8fcb07e2486c7218031064a006c00a930d09d24f947a48fcf2abe1e043aa80cd2a89557e90d8e432abe21da9f2c02702ea05dc6a495a51f994c3675693e5261a3f3caafc1911e0d5516ac4807aa7cb009c1e980410e923f4405d8fcb07e2486c7218031064a007c00d80150f021d54066807b27ca3f2423d8dd1019e3524052844d2a7f13647e653e581be56247a4530d9d5a02ec7e5921b01f23a6eac281268177486c3a48fd11c8600c419280f927ca3d2474d8fc707ee54fc7e480df07de02ecad181751d5a352402095450e861dec09384e91f66056429340bb8e923f44a9f8fc907de4f947a480df1d363f1c1fb921b1c8600c419280272b4e0f4c23195951d5a053478395310176374401f955f261a4e92acac031064a3f3c06f9594ab4f037c2828ead2b2a3f3a05dcf4901be390c018832501763f3c86c88b32b195656020818b2b1b1d54ab1c79d036d44d62358fce9d3744d47e484012b2a4f947a491351f92007c7218e9b2a6b05d40bb8d491f9a546e07794e8a26b44d419287491fa2486c721803127ca3d2406f93f50f3606047838169036d3a6e02283250e923f441f2921b1c86) (q (ReplayFast.packedGroup 6 0xdfc39352e9a4b24a9494e521b8c86104474a91a9854644d60738898a23714dc9744fd1881610d27e2c2d3218e3e868b086889d5b0b343434caf8df20bd498748938cf61c943608626857f053c0de42b7857e188415b42998cba0a623d9c6bd0e251dc632394ac8e9344b436890da88a7114c22b45978a3246a223fce0120fe119c83944538ca2441422c44478cd616fa192d0ad22450ad61df85cd112502ee1f3839908ca5502007d2c30736446a001c00300f201d400784e908fe003c274877101763ab40808e4300623c1c0018079064a009c15a84532aba13647e484231f9a56946a480db2afe1d7c3b187531052011424b95391f8d0ad61f187491f8d003e3d98fc50b2e3f2c0078fc70e921dc405d8ead0202390c0188f07000601e41928027088e557426c84231f9a11446a4957f0ebe1d4c02182b490cf18fc2d047b38b2e3f2c05d8ead0202568a2cbc00f0b2e3f1a3a4c02701763ab408481070e923f240808e430b2e114c7e54597817652a4756400f81763ab4001807500f2009c657800f07c60f7c1f28fcb1f8a3f442cb95b0801f000c00782b59f42087c7d9400f801e37440018071003e011415a80c501763ab403a90bb02690ad63b880bb1d5a040472180311e0e0c940c0819b1e9205a43d9958d1e92000c038801f01be035c15a8fc88f6702ec75681090a59003e89a80bb1d5a01143b881011c8600c419287b3001e0f04403874301a203547a48fc908a6159c7e547b380061ecc1e385ab1fa208b47d947b381763ab47838085008a1dc40808e430062000c038832501f2007c40488070e761d0c1cc80d5019e3f147e4955f1a911dc605d8ead0202390c783800300ea01c403c8325003e016402881431f963ecc10f94a9044a08b47d08fc71f0e3f442d581c10a4e13a40968fcf04d637440c9808508d602d4a0f83c684d70314061846305161eca05dc0bb000601e4274807504d611fe2938fca84d7561405d410380fe09aa05dc10301763d242b58fd288a7000c03c802709b61364aae93e51f890ad6a748d4884d7033c04e410381763d247e48103027e486a082c6490b41040e020800300e20c9407c801f004e1dc47218103020a3c1c3a4953f04d60ad409387810ef61d54a0980331a924414a758f86856b000c038801f0302063cab2426baa7e009c3b88e43020604143a48f070082000c038832501f2007c657846310ce3f1415a81270f021dec3b587552a0a504ca8f80331f8e352488280a51ba23e1c240847f08a609ac3134867aa7e3c1c020832501f21d743c08867024d551600781d6aa7f03546e880db1a9232bc05d8f492a7e509274dc3992aa91dc605d8f491d361dc406d80d51a9237449e1953f833e3f0aa5cc4652aa91dc674d80410ee21e0401883250eba1d547e2800300f2009c1f783e11fa23f1c1ea85eb2af93a6e783846301f2219c09387850fde15447e7477190ee0ad60c080bb1e92000c144c07500e206f205dcf07027a010407c8183298a1e0440582891ba202ec3b88fc91d36015415a846308f63f1c1e0800d27910ad606b8d49035a04840018071195e007c06380c5034a0ad415893d9a7d2029274dc041027a03e40c194c50f0202ecaa94771808204f407c8183298a1e0405d80df2aa51d7601a83e70ea902ee0018071064a007c013816902d605b47218d491f9a040c08294b9014a3f1422680351f92037c05d428981f2060ca628781027a01040018071064a007c01380d12a7e05a40b5816d1c8635247e68103020a52e40528fc5089a00d47e480bb8e921d52001c2891e9202ec78380031f921d747e58e9b01de35240b5815327b21dc46e881011d5a563ca9fc085027a4fd60c193c88ebb4f641448f490ee2374406880031f9202ec0808ead027a3c1c0c18041064a03e4013875d1f8e4fd47e693d71f8a00d41f494ff0e861e043b2953eaa73118c1e953f581a204f40c180f9004e05b40db95530f2e13a43b283d308c64e923aec2891e921dc46e880d100063f2405d81011d5a04f4783818300820c9407c826507c61e043aa94ff005e3f146a480ef0eb94f661448f490ee2374406880031f9202ec0808ead027a3c1c0c18041064a03e41fa840107f63f1c7e58fc504ca53fc3c0477180063f2405d80e90eba3f1474d8fcb0ee23524aa1844d27e91dc605d81011d5a0a247a4813d1e0e060c06b816b0ee206da74dc01b002a054c200807a8ee31d747e280350176040475682891e9204f402083250f361e743a994ff07ba3f2c0a995308ebb000c7e480bb02023ab41448f49027a3c1c0c1801f004e4f5c1fd8fcd02da0eccaaf84231a92035c040875d0139000e1448f49017604047568f07020a040c19280f9003e009c06f87490ee2352474d80351f8a000c07193d91f9652e4ac29552a97305b4aba8fcca7b3006c00a81532a99000e74d800327b23f4401380bb020604143a482891e92037c0808ead1e0e060c0128dd129723f1ca0784670ed21fecaa283c2a9733a6c01a8fc5004e0fcc1d98e9b006a3f141f980f9064a02ec78381011d5a0a247a48027020604143a487711a92037c09e8183084611447e6816d0f3e54e4aa94e9b804e02ec08181050e920a247a480df02023ab409e8f070306010419280f90e861d943bd812709d252e47e38e9b1ba24e9423183d300ee564274dc0bb0202) (ReplayFast.packedGroup 6 0x29e4a198a3c90a72d3458b8a17166218ac2ec8115075214e42c6885110a620c43ec84e50d6a0c3a60ccc192bfa1cda0f1c1e30055000e0d780031e9215a42b194171f963f3426c8e4283db57c40f683b2ac530e741d9562786f244b260ccc1906d21cdab12c0a90a7202646a7560f86f213ea60cd60f18320ddab11c5a10b4a0fcc1cd86490765587e0398077037957fe97281711dd94b9670d816d1c5147568848a70995717240e785a099533d3472281691e1d306638286470b020d0caff824723aa059c1568ca917aa2a0cb0f8afc855b0d0c16182ad071a189c3fa841b082a108441b92e51832588c5018a711956299ab11d621013214e46ac4c1995aa30646118cab8a924d72654c3432c4628f450b8a7105ea0b4c25d838d195232ac3ab87f0ac4758841699617ac2e3eeab10cb171532587e17a961d822a06bc187961b871e58663e887f2ac2f3c140b9816d02e2351c7a3811f1c8147561a195ff0e0a4752affc38905d23ed4ae2d5c52bfe2d5ab07c3770e0a583cb0ac379112d583e1748705068633a4296852f097213242048421023a02a4b07961197aa2a0c61a81150a72394ab07d6112c1e584e7298f1d02de3562b08c34d147a285c50d82f505a618c432e8231195232aca30560f8a722ee45bf8115059a390287ecbd516ae2a0c63590fd1869583603c8526a28b1b1436591450e59582e2e795e6ac13165c629458f8b1e1b827eec48f08b137566ea846b1fb9581e2fb960581e206f2ae2c2d3058a2e8280dd5c50a5533066608cbf0ead401e80d8e5309b6401ab01c049008e06a2b00d55b0b3e0fe492751918bd6088c2d04897912e4642affc2cd161d57f62a08770a3ab091c1b583690c8e1b3c8ea81ed060a0d928eac24706d60da432386cf23aa187c1b286cb0a6147562c0862708361054210841f23aa0ecc10d85a6a3ab0ae48ea82c0a25344a48988514abf70ecc927d24f0bfa167a0f6d5f100f20ffc0f685a0abf3195c2e785af255a1b82afbc63104c157d632b85cf28dd0416013810490c7090432587a10cf64cd435c95f50572440c43185a1217a169aafac64b04de16842d390f587fe43d2af9c349066157c62d3924f03d957be42d85b0abdb152c8d6519d8cfa4672af5c24706f20d92af4d5a925d64c1aaf3d16f0e9a21b29a4c5d90c56513c8ad82c311564d2414055e58cee1b6c2e085c7045a0fe42ff55e38c8a1aaa14bc337052e57863e387e0a8831ae4a20512d848e44b2aefc2cd289d57760808130abb75764a3595a8abb3176475655d7a15a438c8aa860f214d575616186acaba7105429751bb8c6e46eaae8c16b072145de365830322ed573e45787f911521f7c1c7813d067147263f987f10e8a42b49d6913ea3770b148dd91c89d5b197475655cd8a5a14bc26484210055572e20a915c865700ec035803900d20d2419555c983be0732ae3c643082a4a0cae2c6c70c4d570e31585d92456217ca1884290d095706adc913eab7f17649c3544f8cb218aca2755bd8cb20b4ca895269858a08c493455bb846a4964adcd1e5214d56de0fd91ed2b6b173492d55b3a27e225487190a70c1e521aad8c23d0c8a189aad7c3f907a556a62ec86e0a327191420d9192a36b1504388861b2369569ea368686a86718dc2ec9432a3b3193c12091d8a70f1b849c3915aa44312cc91055a5a27e479443e52f985ee4be2a24c2f7289106662a48198a7df06049f755a38c5a520aad0c62d290d003e1f9800eaa530544a9453e187ea4f829dbc145276d46be2a491aeaa7f0fb4a9f4fc58c5a3f12756c62d1d59554e07f9552a7ab02149ea539381aa4e4aa90c0852a41532e09e95a8a63b05aca65412980d204a2309c10126390d3e309834e8d67182c35952138092484aa07c0d5281d027e06c809ea90b0354a424265827e09928f4c41f23d1533609e94cca97b1914a5e53cf819e4f3aa05c22d28154f7e20293deaaf30534abc51bf844e46faaa6c3f92a9907c611381f0a823100ca0845b387f216ca3a4c3690e9116661138598aa570894a95552587fe5492a51c221294554b61fe952cab3b1b6499a54318c5650c2a78c16b29e150260a89408906b198441a54638c7e518a9c0c36b2701566629d86f6a74f03549d3449981c21262596c62d165921de09d887686af1bb41ab411f829e047a50dc25d1435545e0449516a93f00fca4f54a787e6529aa6ec0e329b91e8636b87a0a5e31b4c97852c387e64b0a23ac3f508e944ce1f99132a14300ec85055978cfa03041605473a8e6429aac8c2cd2b2156560c4818b1bc9564e1669185228152b618194ac88874ce42218282ab2348bc43e533b85ba4ceaac5c7ed11421bd2ac4c1af071d4cfe1b6933eab0f06bc7a955858c02182486251ff845247faac1c22303d955e62838132aadf21e43ee8336a9f70544a7d4105876604141db556b87da03843a1556581de02aaab0c4010a4d46fe1ff91bea9f753ec191555f804a04caaaec041027e1d4aa81c66f05dd49f607380c72a0649f2aa6c5b907a907c62cd81f0aa7f11a424b55398c8a1aa20f2c119250a007ca9881e5220920864108496aa0b1884312848ca9d70614a7e54e981d2031a87bc22b21ed16ce2d9847907a95326077955ea95b0c0401553dd838a4f729f2c2f710fa532418752138292484a904c2f9067e48248ef530f8cf6))) (q (ReplayFast.packedGroup 6 0x5f65f193110c5e4c6c2e495a6822306bc9fe8354816f25444aa8b7d016e59045cc40b78c5e14e42ec83a90b1a2124428884521c61e4c3c8883110e20d541a9817d0c1e08e435a81110d0a137cab584930a321d943da80b70a9e065aa8cc2350cba0b34b07964306aa1fac871885f0fe21a1ca8c85d915e1590e52c878f14ed4c469888be2895312a41db5641a5e24c6cb1dc3ff0765583e317862b18514c463c78c00a5cb302c1668b708f1f0ea4972429b98d20b345cc417f85361cd439989e713d64c44b07829b0e6a1ccc988964105ba2d641618aff071a2a143fb87f50fe606bc40a884d0f1e1b8c28c8c612c7651a485d8c37189e026431e840b02fe136c21d564185361ccc39a8aff150a06bc9888671071e1fd442686e10dc6172428c8c6102ce13042af85330c361aa2888c643222158fe7fa85631ea558e60c68f54a6230a6c399873526222f5c5d19639150958ee29a8166ac73045417a830f0f9e1f643ed888f246e1b8437181f703f6172428c8c7318c258de36d9230ac435354887561799724c0a988c29b0e661cd45d18a851e8e2d649888c3705361ccc39a8b59058a0e343fa884d0dc61464a348c60a62308c41629310aa3306bc1c853119e9e1ef43fb838c9e9f026431e82609e1301d403782e69d1b102c21d4ca98a3231823eacf4f1dda064474642ad8c7a218214dc2ad0e6232a414d87d506f60df47a38f089b7336e474881951ec93c26a6d931105ea58747845005a00e136426e90048fab46843ea54db95f60b3455447d599524b741a182410fa94c465e982cd16c53c2654082cd14511f5639883651e2e0c14183811d1c961e841058fa32c7e1f540b4963a85371cc4654829b06f658da6f4cde91d9606346ca4de9831606246f44d939b263c227dcce4d09ae3942784cf5d1d1e06546db4d93ab2a3afc0c68d9297933bbc7ae81911d1d0a6eb20837d0e421c7c65482410e623d1c784829b06c658847a3829b26ae58141a18fb917923d4a7dcc2411e8e0a6cb1c8362979304540d78ab685374d5cb02928506865464137838d0fea1f4c7dc8fbd035e0a6c08a8e2a85370e343fa884d0fee1f1c5e98b630cba436c37086e3179217242e785170a3216845e78bc30d7a52042e08bbd03ee0a6a7ded363156d3ee642687df147648dc37081f7262258fa7a3c24105fe0d9c1b14f098e620d0c7828fbd1e8e534c942811d26fe4fdca6d806102523ee47848eaa9e8f3904b218f470ad2158cb0b564382d2061c50052418b9e4902b20cca90e6258dab1fca2903f629f2b1ece4b0faa05d4b1dc5631ea94b761b392dcac6f09041b2836105fe0c1cb1b8343023a09cc6aa8e4b1e2e05bcb1cc8e111ba46aab1bc3431f69469e32d91a690ab07dc42a563583f657e2a6dd4db1e8d58ce2e78686ac5f127c2445625a21e01c497d519985d23f0a7a4c5cf0f8932a665487311e92466c40f4f4999521cc48cc837b06fa33a4b0585631e92238446e92ffa05258ba7a4c2e925fe06bc7a452ffa5fe2beab05c52d0a5e1b2c3128362a1b343647e754db9e0a061c7de519986c20d7c3109198a6cb28541698a80a6ab2bec1698a969e1313bc5744e29846218c432e960a99531cc41bb82ff26aa0ba440f8ca90ab6158c2af853f23ba1c7c1be8e2916aa2e7c5408c3315f608c431e8099035e09849b283909c530ddc17f91dd06fa4d5471490db071a29dc3fa85810da6213497386e3098214645374e29a5fe06bc7a78e291dda06449fb8e8c9c5306bc7848e29032605bc6da95171a654bfe5698a9715520264118838d26ca57da784ce1b1e163c3477684db035e05d47848ad31a46556c2499543090a2b7a8eec3650c4218948ee4f778d8614ca654c73106ee0bfc9aa881f05d232a45aa8a8119d214bc61984212c4932a6398837705fe4d5440f82e923a6059c67488970a5a14bc38f837d0d7a132420d8421026e032c0548f7719524bfc9b585391c8a3c3c0b78d4ea5ff30845698c17024a15247584ca999520c8c03b806f02a64bfa7bbc73114b228045378a650a3204942a484931eee3aba9aac37b26a90ab615694db0e6d58c62bd81fb2add58be8d58362ac335864187562d9e3a3d6c0b58d58ac574d5cb025621860e04741a18e48ac3715049f554358c5650d2b0bcfbb1f72136472054db86d6090432783630d7e536ab0ac08b014957fe9d595a8a5cb18ac2ec943128721a1a156c2ad0e6d49a6208919ca39b0e7431351c781da02aa855c6190c3e115a60cd61907190ab62a082ac86270e741dc42ad98320c4c15682e9048e0d8c35f87130c3642aa8d1c64d238d436ead48e43871a1fe44474c6b87fe17fa189c541055a0c4c17f86d110a7436c1b143138626193442942ad8e061c141b482ad06251f567ff8e4b02ee13647aa85691ff90ab6161838d0fee1fd4915884d0faa0ab49348a82855b0ba42fb9285048e4734b0a91d302ce0ab47ff8f1702e2392a3eacb4d2b522d5a189c7d52346390c5ea8a8318d62bf408a81d3035e586c1894e439c86468a654cca925ca05dcaff52698c6229e451e85d92689468eb108a168fab214cb0b8e4317aa2a0c63589e313be04540e983130faa1f643de888f24d24a745d08c71048e57ac2c186772345585e5a68b57162e285c08a90fdab520bd47e5c8850fa20c3a429d0fd10a6390e16983432c2e) (q (ReplayFast.packedGroup 6 0x2d8e2e786570af61bb417c946f0dc22d0c9c1888492ab207c4ab895493b751345a84955a89a2c3214dcb2505360dfc3d095f5180d0a6e5b8865d2c6a301c33986d728de17242ec85c10b7e30049ee86d32c450a5e0fb91e1071900460bf87310e66000c14d8297002225524ebd4470fd125565e982f70dda06041a18e29071a0b0c4a88b9f0cf608f41bf82b90e5a32f40fb86d92ade12ec62e49519c520e3c1c680dd05ee21f49f287e9022604543e987df109a06dc92183390dc21b8c9af879c802305fc398873300060a6c14b86ed04a20be4008867b047a0dfc3d0872d0d861b644a88bcf18b24e2c25d87e92606429a4a8c57b0cae173cafc86e103ee222c44282b910be21e4161868709764a0c3178c2080231cc40bf800305360d0c399829704a206044ab8b6312aa25449c587e9214e08dc11c9303097212ec25f84bd00224a0c864852d0fde2df45c4855f0aa6124c80b495785f20d5a14bcc0b175e0a5c33d823d06fe1e843968c070db257e45fc81f70b2e565c5f7429798162dc4972865d2482301c33986d70f22300432582970b92390c37042978b062dc417a85c10b7e07dc9ee82970b4608bc00794692ab51e4631585d929b256a214dc7910dda1ccc398829b0cf608f41bf87a10e5a1b644eb925f12ae31a46378c5d0b9a0be425d93ab0dc1275e978931b21ea110a4abc95718ca4014afc81f72b2d255e0888957097631624abc6570bb218ac94e95f9111607dc42f91e285371ccc398829b03020be44ab89db13ae2e7c11a91df0fd2438c3ef884d0fe20cdc19c86e3071a0e3c10880ff027a146428f82cb251e53124abc2f906ae33a45be817d003a2e621abc235059a48bc8ef429b8e621ccc14d8b9f06ae0be44ab51738b924c6a80dc30123990a6e98395e90fd2438c42687f10dc20e342e4931b0535255e3f487df109a0cdc37081f703f6172463788f98ce61b5c2e047918e661cc460588f90cf608f41bf87910e5a1e8436086d9180e4ce45fc84110b2e2fba47cc7310e664b946058e4311f123f628c84e091f31b84ad485c92636300242ac67912ad000e399873102fe000c47c88550e6223e41b8901b26221bb417b93590fd20d0c65c944691f30944399873126ca2b1457d88f911fa2adc17b8e29285a0e3c9c587e91026477c3048615046e08e498184b9097612fc25e8ae90e7a33a429690bb0ebe2b4c29a8adf29e245ca9c5ce29071a0b5cac882f727f94c0e714838d05ae50b4ac882f70dda18441a786b726061f7444287d9271550b6ac882f71c524c1c1c687e905ae4ff63e987df109a490c9c5c30f0226172a9b2c7330e62406c98882f72c3a2a049b293599e0e4d629b2d59105ee09443f490e30fa61f7c42687f124860c3c1c6811305ae172a988d01b0e620dcc5258115035e33a45f185392c7e5354a5d910f1c59406e3988373175e28ec0ad83431e293c1e17b8e29071e060c19c87dd0fc61f9c3e8888f214e0c3c37184cf069d38a617b86ed0fea1fcca2387e70bef184485345cb8dc2172c91b442787fa0eca05bc42710f5000e0bf8003016e1ccc2fb873129c22154b038e2906ea561c52548559e0e2b1205bc17f000602dc16187330e62215457d935521b60e34304860f15e21fdca16931a90ab05fc00180b705861ccc39888551502056c917930690ab05fc3988003262202dc11e867b10a9401e20a901aa00b3194b048c429f7340147dc9006a6231cc405b82c326222aa411a9355a45e429a988c73326ae58141c094e11e2e40040c38f549b8b3dfc6e281951d3d473611f95c8816f47343988ac50e664d5c5259605035e02da4abc4112c5d02de1c094e11ea9000e399873102fe02dc33d8003158a2bec783844315e205f46748ad2888708f42218fc280071ccc398817f12ae000c714d31102b638a2988d365289a2852001c73106ea1ccc5928c0b14960b4c001495782fe02dc8e687330e62255c54088fb82b623ea4abc17f016e473411e867b0e6221566748fc310aa056c4ab44438ca208f42c092f103d6110a8e6c731047a19ec3998ce90f231e447e1c5810c964bc48e696409e1b0b4ca264f07a6aa513454b4e29a60e438c3f8838f071a06bc9b2495790aa23ee0d793fd260d215652c817d14ed1e466058be302fa30023c7c2450402073216ac03b006e09fa0bec3a92b5250bca1841118af21bb417c95fe816f1ccc398817f016e207c1ba811116e22aa4514815b1e0d044639883750e66207c0888ac515f62a5c50086ed046a3f0c656871f0e422154674840915a614bc04c840b0abe352456f95170911044639883750e66207c08882351e0e056c540865d0f21044639883750e66207c5928c0b046219743c88f06816f05fc398811116e22aa4514815b035e02dc77685690ac63c340b38519172102de3988aa9145206bc0bf8b7102b6254c4ab8733173e0b5c16a8ce9262202da088c7310e6605f46058afb150208d40ad811082fb1cc4166865d02fa38a447d88ff19d22b4c3c78af126225902714c73119d238a400ed2f12c8200f400e9311804600a420f90269c531974166951902b6590a0bec65d059a1cc4674817c90ab18c432e83451c521f0c42a4e298c62197471495e715ee172433985c0a1b307dc2e04fcf891210244304791a1b23f3c1c8819327161fda1a9c4250d11065ea02963b0b41) (ReplayFast.packedGroup 6 0x3db43aa4cbf8dd214d429b853b200a0d9c89f8343145e226c17a8cbea00b466c50e4ffba18e282a7e5d59300053ed68c286f89f6748740db4f6daaba010c19e4bab97fa4ca45d54f078c92167a756c0fd022d39165fe931b175538a607e814129393556018803509c935262e786e096132da45b68b6b0db219cc2e0931b16113386166838c99634c6c5224b0983ee48dc5ad4a8796122a1c1be87a093af173c75647eb8cb61a1a2c6c3431ca6534c942811d2c5a0dc603794c6869f44bc08e417f883614ba088c249048a00aa07bc41b2339000e6748002817302e407b40b78c6e1632008d1eb25d61b82001c0b70a8205fc00180111a921fac6aa89d7000605fc0088d490e6e1fac6aa8c37016e157c29a82c305ee0dc4714811104a219141c78ba30ce21aa42e486e11116221444188150fce1f443ed90a7260e0c3c19c86090c2a0d3c26a94cd08751fae00189e513d205fc0088d49150a1fac448c2f9071a1fd43f987df109a1f9c19c86e32212429c9838521046e08e40ad815d069e049c25e873f0f011fae05b817f000600446a48a85186e1cdc2af8535058604445d186710fd61724370888b110a223c40a87e70ff247ac8539307071e2d64304861502d6110c21d83a918d91fae0888ba30ce20b0c4f289e92a721aa45ac86290c7e0b3c04c91eb18da1fac3f490e30752205442687f1087a10ec371838f08164eda088c2f9058608d416290a716b21fa43ef884d066e1b840fd85c918e619aca9c40b782fe000c0088d49112202dc08889d71aa9044639a93eb289a2d5a05bc17f0006004461b80b7022235524ebce29071902de0018c371122000c39b817f0022352437682f9289a2d645428539071a02dc3fa82dd109a3f346588fbb0dc621ec18e84cf1c8922460bf8003002235244488d5513ae1cd461a82f70dda0d0c714838f035a32fc3f493071e0e2bf454196110a7258b466ad3f72a86068a65fc7d3109a511c18786e309b232fa4ebc17f000600444488d55186e04461b98a850a720454088437186860bdc3768b5906e247ac65c89d6912305fc00180111a92224439a93eb16ae47ac3f4884d2212059c62f4891800630dc542853902fe00446a48737016e33845ac8375013233547fa8d61271a2242670c0030e6e05fc0088d49150a30dc29c80b70ce20b0c2218003186e14e439b89e513d2004463683a90c6a338496786e099c30944338828b058617242f085df2a7215ac25983bb1eda06cc0da85da816f0be43768383174633848158fff046a0c748538e610fd2213405b4e998cc21d32721c6db08e935565eb873517a93526607873518190ebe01483af2be1154e0d78552998304547e59108979f12ec9904b638cb6096a587c67d13b7106c313495585ee4d8237fc3a928610a6e00f811885031ef4130425b89261a12089c65b0bb218ac1d48493286250e434241119fea52ec72d4011802205fc12d836f04b60d0c00880030d021cdc0bf81130dfe1b3c1408f0d162e2d3408890fd09a63fd2140cb27176250cc601425b8022000c340873702fe1b4408987030e0a096c37682f91e1a0a6c1409469168a12ec28c86e3110a0e763f385f710f10a0650b8b31050214e48f48197064e394c1ce8d5926e63d6c416c1691e390e760b78f1c85371b44089831b19d23c3417c8357161e1a0414085812a0e1684a0285c9217a0ffc3708677076622141ce87e70c4e08bc853425b80061a0439b817f00221b4408987050e062c9c52682d312aa276c4168b2705a63eec340838d05361fdc0e78223064e1ef412d82f11ca605d40788f5a905b0b4c318841528d22fec25d85190dc6222c442888f0f7a217c41687f9072a05dc0bc84e304c20e9c307914708ad276e5268b2717ca026429c8d59238e3eea4aac011000605fc59382d30d021cdc36881130e060c6c14dd0db071a300c3fa85a1109a1e42089d47702263c34afe8281966205f45a64113a8ee1a045938be505a605f46018647149a02640898fb3238e354a089d38d2a0e02ac1788d488023044c1a1800300221a0439b825105f20a04382835705362554714942d022a0e3c18781ad036605b43e787d92c5a1f6c44782791f2606d42e549558686094414d89550a7233a45dc495585f2059c2968bc5097214646608e98853728f49c587e9214e4c0c25d816714e10a0600881130686000c340873702fe0a6c11e85410c9e1dc44aa81cf05020b0c86d838d1c522f2a4aac6ed286a2f2c92196171fea1f64265888f0dc50a6e1a183831fdd044e00186812c361cda008c0030d021cdc327817f0022586c14d81128f231724370429bac362ec417a829b181219dc5268115061e1f3c3ec87db111e0cdc37086e303ee17242e085190db62fea14dc23d2512193c2a087910c3e19f4854829b17e11e46313841b17e2059c14dc59717f5044e0bf800306862ec4340873707062dcc166865d24823ed43c88c0918061b3c8c882ef019a03b407a80f101ce35547fd8ddb00fe3d540c090010352521487687651c9658f43cb8113036d00460bf80030d021cdc563854127d62ec417a961d1499000e0bf87310e66000c008829b06e20d0c4aa837f1fdd2556174881f1f650a6e14d8c0b16aa51348f5881f0fd219ec1bf884d0e5a1b8c36c851918b90a6e14d89550cf60dfc3d0872d0db22d8c5a882d313b5))))) (q (q (q (ReplayFast.packedGroup 6 0x226c426889d0f7a44249fa93fd0982059c299855f0c364eda9fecb4518464b945c953f594364bf450b53e5913620bc26f538b99d24e2c2af800302461ccc7a3936511421fe444d884d0fa64eac9b191090c8a2f142608533276f187c25453ab8c8a4d9444d884d23aa4c8626085330c3e4c829c5c1230e66000c9ac8f4726ca226c426910902ce29c49c1cbc5022a16329acc53726b14d9637a90b326b314ec52d533991364cc64269108a65318ec86382c504620a06140889ca64f431c8598b30a1af18fc35490d70b414c8645087f91136213425453158b921aa2988c7d911414c0e3388388a5d712a4338866b0d162dcc604931b2b6a300a972c231058a3d3a94fc08b015149a628f85212b19497e31f9326a1e7556c2cf44a98dc20e342e482c30d51117622e84a908bd181637482f90c0a43cc89f5241a2ee48be31186cca33f0be48cf51e384820dda8bbc30122ed4786a5686cca39b056c983519f897622928cdcf650ac641021b0c36506c20bfc1bb51478b160eaa69fc16f1a7d44ae1d48fd0a05717241d3859e950f127c93441238006048c37787368247000c0918a87205543f62058860a1eb063c701502ba056401411cc6f5036b22843fc889521c6226c42687df05f208e44be86e123d64c1c19c833722121b8c1c7838d02ba04fc0938213036a436e16c87cb0f01401629d9005047240de304913ea05708d480295b90de9401e31c86692255401629d82f9214e08e43f4913f109a181426586e29f9711942d64a878006048c316913f11421fe444a90e3113621343ef8a8705ad1cb611982d310d65744afb42d785f24c1c85386e105ae44241c78d4906720d5c19b82370bca05740d981270e5a07f2543c003024618b489f897d91421fe4ac482389293012c02685c68f5f1894141472d8f5e1e0217ec6572c650b5e17c930722120e3c1c6833905ae554a11cc8a10ff22254871889b109a1f7c17c9307214e44241c786e3067208e429093f48247048c001894905fa2c8c86388a10ff2226c426910917ee1b641c682c516de19ec396837f1492562456142fd949214ec37a88a10ff2226c426889d10b644243718bf70a2e147c29086d909822a1c28883bd02420bf43d0872d180a195433d85b103f62dba17ec7df05fa20f635a83388e4301e410242fd97ee1b6442686e10b9209444be89810dd21c841c6838f2b12086406e85db0ea21d5441e878105fa2ffc2f3931b26164c5217ec7df0af256d443d8c0505fa1704a6293309293048c00189491f961bbc8ee82ff06860ddc7f74fcb86f60df47e590c70dea14ec5094fcb91421fe41c6838f1f960b1451381af154d3f2e50981af1529252609180030482252496e87a10dd23f2c44e889b10b61f4c426919f22121b8c39693350a2e195480282f51c760c3c2bd811514f540165e68bc116c207ec2d883bd150d3f2e37a853523b52526128812300061c7c390837b06fa401429b86390df2226c450884d0ff21b84371851f0a420e3410c8fcb071e25244a680dd0bb5401612090051136228442687f922120e3c80381af15a251a4573500794ae51a453650058dea44fc29a853b0c52401c52b4fcb86fa14dc31c86f9113622843e987df109a1fe437085c9071e3d1c7e54ffbab12465437a4fcb9f960bd491b830f03ee07ec08a85c114f53f2e51c81af156938ee17a94469b930ea42724ce18cae173c2d74cbf974e4c6c5f44b09a4561bfa543c6d927f1048e6748122926f51a45214863a18e4654a2545538c5a218c6a441db8c96168a091c123000618b40ed8553113622843ef884d0ff244246a486e10dc6172428b944b163a2c8436c84c10ce617042e5c51103ee048419e45538df2431c29b8b1883b7000c316893722123524ad486e10b92263c37c889b0fbe076c5ed8bdf17ba1b6433985c1263607dc91b8ba483b7000c31686f911361f7c37085c9221256a46a486e3150e2c2445087f90fa6227440a85210bca178c12886ef03b60e341c782d70d0606bc2e5902b1c8a154c3d0903706fe0dcc98d8abe83b7000c31686f911361f7c37085c9221256a46a486e3150e2c2433d88a10ff21f4c44e88150a4217942f18251071a0e3c16b868320562814aae80410f361d440db87a7031640dc2e58e4503b632fc36b87a10566170265fc1890316565494f8dc88b970bd42e5830c950f22843fc8ce0931f14dc29d8a3e926f18b4431d47b1109048e7e580030c5a218c49b86f91136228442687f922123524ad486e10dc6178c2f285210246512c4c78a0a824718b437c88a10ff2048c4c7d44b071e06bc543837b266a1e8436c8b3e824718b437c88a10ff2226c3ef889d102a18b4a25898f071e0e3416b86832056281402095532aba1d543a8879b0eee1e9c0db818b02463c7c1a1831b06120c740ed81171c75281619c833d05f6010ca5b81fc931f466c50249378a6e14ec7fd88a10ff2512c50548639f96000c3168cbf0df2226c45087df109a1fe488495a90dc21b8c2f185e50a42436c4318937071a0b5c34190f4926f263cace893690c7401412e8a5306f6218a86dc0030c5a1be445087f9071a000c31686f911421fe444d87df113a205416b86832056436c87ad0f50aa73db42a9838ea1eb40dc1b38343203e157c80b50dba342097281bd0410abe40da815c035005e10f27b6c841107e) (ReplayFast.packedGroup 6 0xd34b4c95d70d6e53b4a8388490fe2220c3ef838f071a1b8c3708339027a037428f84cd0b920dd44b4c2f929da1f7c19c8041066e0844ac290c5285a09444b487430bb61ea432c8d4928e608dc0fe4969806625a42c8931b138d5a6617c86b70972150429656938dc6132c2679693063a39b2b4bc4b923e15a5636894518c825142b49c6e309964082b48c3a92d1f123c7e8527f8a5a14bc35e927eacfb199cb3e542d85f250b27a9cd531ea605ac78a568d847a0aeab45d68302b215c2b44c61b0c3e1a9ab43d54305755a1636d86770b815a0e2b895610ae55a065a192cd152d59fe21080a4acfb19945c445c38cd6170a1e6c5ed0db619ac1e685beacf714ec29b8a56acf314d48668a650a72305a17dc57f05f61d5aa1dc241287559de3e99362aceb1e9c2908750ace74d8c98886f4ace345dc85e517daade056c8be566f8a2646c2b36c63f03c71b4c0f1566b8d861c9212fc231058e097a85ec5832179171636d85c4acd31ae428856678a86434e869870aacc719ac36d85e90b7d53deada94f7252d593600d96629eef106c7bb90c0ac5f19143535483ac9a180c30594828e0f0ea438352cda59a152c41b962ea1b319cc36b90d8accb19acb1f566380c2046ab30c229224d597e01e803708bd43ce31f85e921e54cb642f825a8b8b167caad85c4a17b1304996427fa5e2590498d81eb217a008c038822b04fd59761199472acb707ec3f487df066d43ce87985c2a59b152c9ae446d88161a14966846cabdf509c09b4839abde20e23e4d1810f92448ab2cc53b2ca9595eaa18282a67b1f9c3a2933d23bd467e29d919eacab1964ad15431847a50ea383c5d90e0e50c2156c40b0559594e1108208aca307ec670564fa35651fab26c6e910f221ec453889b275957562e785aca05702641d48637245620543de9295087a3d3c2e4848f2ba9138e28c84bb105e213481584e2a18b199c11a90c4a05740ac695564b8bb250daa30c6eb0af6197ca305649a1c621223a6c66908161d32b23c6210509591631f859eac87191414153ada75a1be2a38d0ad21c651c274cc57b1d3158fe28c84bb106e213427b92cd1a5558f6452807aac770874175530f8db24c3cb075633aab6143a13fc0a504fd58be45491d6ac3b0c4ca888532ac2f42a430f91b0ac2355948e386aaa72b4e542a8560fa7ea445c8d85609a77e1edaaffc5190a964252af3c2330c7a579a75dc5191d75078e45281e2a63308c41629318abf30d0c7fc55f18982490692090b8abd35594a5055e78cca102c85a55dda32a4bf2ae8d55b1fe157260a395dca7674ecc86355b98e8a4602ad9d15b24ba1bfaa2bd45707760fec35255b1877a07ec2d855a1915222bc42687f9095151d632686d106d251d2acec519104d1ade37586b6a85b5614ad94531897650b41cec6ed073904468e981110a615656856915aab171964ad055878bb250c426b86deaadf14ec37a55198ce2444aa83c6eb05ee1acca2394ed8fd253b235bc6b30d6e21ec3f694ed915251c2359c6110d655366ac5887ca96f199ca4ed37522a9469633891a4a8df40fc81784db1cbd512e31d9486a87319c4ad844c38a22143c26183d4a86b0874173521ba43647f2a17c67b234950b64429108a7eb1b6439453f380e64fca9dacf7d1cda05d46c053aba88e226a9b2c53b1ff5478e8f18364a3bb0df48ee53278ff25622990c5e90d51044626384c90222189a975d3b50dc5116e250841108b54a3e94781268b0b0da42c252158dc64756a2a8882a25b0dec1ae4e298ce616fa6e4c3fd077530fe36c801c97270b3432e8688914b00f401d85a683c7078c0cb458586f644b2091c3a9242a1bfa00ec67b29d9000e0018585003a0be480288a509724a0a00ec0030b0a048c399868126ca007414581b491fb12ec47e4b4582d238a200ec00302461ccc2c29365112a438c00e924d16fd007600181230e6616149b2889b109a442445087f9112a438c9ac801d168a130461f85330abe186c990401d8006048c399858526ca226c426910911421fe444a90e30fa620bc9ac864525d630fc2af932123aa2e4c4aa8235178a0e3c8ef801d02d21ad46e48c54987f05fc0b38b93187e17dc80352eb8006048c399858526ca22548719306968b44245c992fd1689161600181230e661614526853b0dea22843fc889b109a4bac8848bfb0982059c299855f0c36453e33884a88b0b33a48a7855f0006048c3998585264e22843fc889b109a4bac12386710dde44249fa836106f256249d58aeaa7eb453c2af800302461ccc2c2932711421fe444d884d25d619c48ea93ab898214cc30d84a8a29f453c00181230e66161499388a10ff2226c42692eb048e1bbc884816706c20de49c1d58915d5453e00181230e661614993889b109a059c8ea458582464bac338864505ba4e0c256853f082a444ca9c8457229e1614abe538382464bac16e86710e66000c9ac8f4726ca226c42693ab2706157c3c89538a70744240b39382a757000c091873326ca226c42691d502ce157c9d5538b838a0a0a975c1230e66000c9c58b73149a14ec37a889d0f7a4bac593932925ca02545f284ad27cf190c9dbc53f27cd4bae00181230e664e2c3228a4d0a761bd445087f9113621343e9889d10b644245fd81670abe4bac9b18bb0a71733a400181230e664e2c99388a10ff2)) (q (ReplayFast.packedGroup 6 0x83c0e051f586fa13ea8efc3eb228d0ebe32483aea3b3128c9d151a781aa54fa89bc19327a9436e06995208253018409450078c7e4c8222dc64308b5401631b93449f870dac8ec4e29808e502a4dfc731137d071e0e3952a84d7084c1354d6d8b9217342df8c7299cf01c42ff4cdd8c6e4d140e9923c977f2bc457b94f715512ede1d48d6c938f0be4b2d924c937f15044de870b21a61ae489b49bd8c32186c4bed1f50e49255636b8e2892a310543269666914b12b4355489187fa149a434c4a10905211e42385390a6e28ea423ca2f0a762eda419ca3d0a722ee238cc51909761c623a0c7410a7614dc528474194de14e46104719a212221443c8cc519ce0564b0683468d671b4494346b18e4a445c394439d80ee0e72304c0991af9153e0e4820a8a634f742e0451f8c8e2292261c5cf222912f6260841b219a52042ac92d8888702a421090b8875b0304874439d80de12da1abd1e524990d4604296ac84934b8441995b4846f0e9c0f5c5c92519057e57b85cf15f500460f5868105f2057c008815d00064b540f5919705f214c4a2d8969137e29bc4de8c59112223ec574837f17222544adb9317058a2f0c62985c926362d0a0dac0fb26d900460f5868105f200440afd0050dea22541a881b4802325a417c853102ba000c0f5834d13d227946309469186e2a1444882c302be0944008809906ea17246b295650d59057e4b4815d150a27944f4889105f214c46309469186e07ac5ac82490fce211c3e8839d260e477c4aa84bf097a057c1178609046e2f5c85c87410c3e1e9c7e18869266631b2124c9e513d21a043ee87f3110a0ce419b838f0dc21b8c09e81f7042203742e4851f2c6e176c0fd8c7283d707ac124815d05f2000c29892d5088614d41d686f5267a0d5c0da87dd09864c9462b43ad82ba000c0f584430a7e4b5417c853112d209241d6854f0fce0e748ef84b90c12183c299861f23621acc61e8c591842222c2e7932c8a9f4b5444284c30d65110e17c854f073a12e429643ad85f20d3462e930f09862e7c3f382d7846a477a11cc62f234d07ae38c853504720d5c78681eb05ad0d5e17c897c83d70d344b4871906ea0dcc0ae82f904720d5c29f8737049227a44f28c4f150a30dc5d188910226124c11e82c318da110c325964125e24c6c0f5867700460eb4141929b2992406211cc7190a7e14d44b4824902ba31d461a8c4d04724ea4358900685af25a438c85350e6e0be41a6902d070a0e0c0c0828b0472271c37a933d05ae22524e3c34d02ba25a438c8737205a0e0c14582391ff20d0c29f824913d227946278a85186e2d644488113058650c4636423982ba25a438c8535047231d238cc9690e6e057417c87190a62059c630497d8dea4cf444a897d05af1f743f9888521c60b5a4b4c15d1253000c444c54124fd130e96a87dd0fe6221419c838f0dc604840d685170aea1b6428783f50985153e3f98885071e1b8c252c1ad2d4d09260ae80031eee092216cd2c10de9092616c817f0a6a057417c82490a624cf485d8c608493057416c817f0a6a000c17c834d0fba1fcc442833722121b8437181f70b92084c28b851f0a420e3c1c681ad01ba0b0c2ba84a504920dcc1ba931b0a9e1fb445086f518ea56a4636454f8fe605741c7888522120be43ee8339260e060c85d82d718bd0926231904519ba40b42a7838507063db4b4f867d049222240178d648e330be480293a9267a408482188852d260d0a359d1090dc231742e78c5885b3057417c8003083615048f890a92566434c25c86c30c320e743928531110a3154ad48c5e82bb05748aa86650e320be4a7695d70d6e1f7c3f884bf09760ce41c7818b272a549a0aec9c705f222a445387df109a1f9c16c892923d60ce4090950722121b8437185c90a2e05745038a0f0d661b44323859f28ee58ca0aec8a90fbe0be419b884d0dc2084c8848339114e1f9c8f588af0ff223ec8629307071a0e3c16b815d21b51ace3718517221225a450786410d6525a650895a9142524a616c961b05f222a43ef833902422134884950705b2193c4e395fd0dc6145c2a086b30e222efc39a95a917811ace2a084c12cd21c4a19fc1f72d090b66a1682f911521f7c19f88af0ff2229c3f3884d23d60cdc16c8929142a43141c695cf071e23ec10880dd0dc21b8c16b83f10bb50b66454884d05f222bc3fc838f071a0374ae786b305b20c24455922b0dda1b84371887b0b920fc426689689aa71724b1b4cbb847e080a16cc8af0ff2229c3f388a9109a1f7c455885b138e1c5417c834d068647ac19c833703ee431485393071ff23fbc65d838d2b9e0e3c117823701fe1cdc1c182c30306037433882d9263a0aec0db8d5302da550ca0d8ff4ad5f0e6c1da54b58c8a19c4a5a56ad831e4f22b55c6590d090ab633282acad53160c33b9112a64319ac99053ad910a220c3a290ad2759461e3379186867f010c020833ea1fb18e487e470f8da21c3ab53c5170ae15a961c181a6ad4719ac87956a18b9248d299fc64f267d5a7e33e969ea7c7455438b8665188d0ae611e867105ba0ae2870c0990c7a43823e5c67105751b9e2e7883485b308443cb879d0ef61ea43e581fd05b2173c43a82650dcd07060e093e303b15a7e06082baad3b190439a9246ad371cd435350dba98a037486d56998c821cd438549c785f2) (q (ReplayFast.packedGroup 6 0x297a722c6d314e531068ad871722aa318c30786651882106c251919d15da45f45394c6980222fa2621c011157d2de63698b950d7a1b4c5ef928316f218e429b86f09853444c58f4c058c5a173ca464bf580222ffa5efc6d30da22f7c36886d30d7a29dc6029283185206bc5fa852d0a663d1c2108b4b015202646a08c098ac6360a5fac6d10da62fd46368c050a96153462990bb1885301636986d10d7e2bc460295eb1731301636986d117ea31b44438f4716952fd636886d30d721c5400190c118860044600917f17322fac57880b122fe2e6496a91b718ca31a41668f4897d70df43944bdf80223002590c54d20912b060088bdc948f50dc8dc48498022300a419c7150005138e2e786572b4d1296192884884af095c21d41eb8332301c0f58735162e30245f591d71152213427186e3094a4afa271c1990a82301a0f5ca470332301c2a091e9180a07ac5ef84e3162e30245f58833158246e4455922b0dfe2ff432386cf2bf601cc03b81bd035e3dea0f5c4e3162e30245f58199180e46e4454946917ea12ec28c81ea89c72c5c6048beb0332301c4198ac10a722f7c326946917ea14648dc88ab115248ac42686df2b0e17245fe86cf09c604547228b20962f066458b4beb8332301c4198ac1137e30242a5854d17ea4a645f54bcb8cf2120a0ccc83315822db45fa81990006291c29d93752bd906660cc8bdf16da2fd44198ac1179630242a5853f213614ec5234bcb96da2fd40cc8bdf10662b045e5854917d64a0c36190c097972db45fa819917be20cc5609283099204dc8d94b6d83322f2a3c9c3f707ad066685988950f2642b444d8837113a217c29b88331582291c0d792cf17d64bd40cc8c09000652649148c0516da0b3411c419990662b045fa84bb0a92000c84d8f810ac20662967d0b31136213485d910917e94b0697195ec9643330459052bfa15e475a949c0f105e1482e8b08b929983196416990ce83332fd40d6883315824dc409281991dbd2eae2019550906720cc6748bde906720cc5fa851908462eac9058735180a1c1c5fe86470d9e58046608539148d33065d589bf181220cc5fa8519097607ac66088a916da448c5f583ad88360eb2905cbab0a8247a421192b3148e2ff41dc85392525455e16982389757301c5d5800317563024a018b6d22ae564c6025157975630244198bf522422f7c52391358a7a4ce48c05121a36e43ce361928297572eac5ef90b3112a42b44198bf522462fac20d8bb916da03048ec915b18092ee65eb90b2975714fc20a8a470a7620cc5fa84bb0a322eac60284ad0c86115c1d393e50de92eae28c853b097618b437c889b105e213427084df1a5651e408a83a70b922eaa419cbb91812059c2a08c0728d22f7c4198e43914642ca122c245161d21e617a8878977352645dc4cc7859a08c4afb41eb905e213426f94790dbe0e9c0f58bfc9983577c8c58bfd115220bc42684df046e1b7a655d2e322b52f5e44a8bd1a15a462a5e5d46917bd2ee661f8bb8978b1cc495f4bb996da3014ac98b17937e301a419c833180a196432e8c09187e2db2419c83316da199ca4c8c08911f47249d684a8906730fc604866521762faa3ecc489083255ea3e8c81d08e5083e107920a8f7701fc059474781ce44d4a8180c88e33108caad45c59fca391c26d8fd88b874a742e692ce8b3f1f4c42693bb19561b822c6c1911d7907ce183836483db190c25686a8801f0d0c00892c10b1a1c645d8836b001e17242cf86e1111648ac0f680030a8a40820f6ca3d162e2ee404c92951796191c36781f30152008c01081ec83e735743828d58801f1c642c692c100222ec41a1800f03e5167e419800312a107ce0019024801f28f41b58b170fa21f640f986470d9e003c5ea85cf17a207d42cf83a7147a2ee441985c50e8e4cc45e2400f83e61b3c323859f0436003c5e885c32ab6000c7d385ab20211d1e04c863d0f75170e36781f580064afa007c581043619acb1b85c321e6003c961824b0942560c80341f384362c5c5e585d90b9a1d1c5ea8bd1177219042c181f503e601e4b1b85c30052092c89047d980063e5a3e8c1cf22ae2f2c2ec85cd0b162f545e886410cd6000c8058a1928ad1c662c692c10686004417a87190b921f441b587d926c24eec50b81cf03a6455c53c47d985ea1f3c3ec888f0dc6000c6638cc50eae132c2a090208fa30bd4526811526c21f64447910917f6000c7218e588e331b8444287d105ea4d840088a4d06d6285c91f8a7900064a2a2c6c0030b1a2f5c17a871919822a1238cc4e90dd21c625ebcbd7147a4bb629d8e3ba2124a9437a458da5820ddc00183430b1a2f5c5e28a3d0a761bd4810889d113648ac42686e10dc6145c2e484c11c8614fc72c8bb909b6402caad90110a1a1ae436d8bd1252e16ac5e58fa70c96440c2d0458d85ea000c1a18e3b150a318408a936128d21f3c3ec8c37111e14e4976858c9c87534c260937f21da14442ba850f1c8614ca976ccc7198a3964371945526fe534c08e84cd0aea009c9eb900a9c771ba46628e3b11361bd429d935928d229c2960c34300063fe294dc4a10cde46f2946c24725d943ae04c863f0da617a42cf85a1074e073c875523d8ce208f416e923ca50f19c411e82dd2d0e0a1291ed6570575229632188a4a14f1b8c44290378fce1d1481b90a68383) (ReplayFast.packedGroup 6 0x4a5c695928315953dbe57b8ae50a3237cc9418ace88af06642e686bd0d72115a7b6c5191be70ea4859889f22351bf62e686fc980f539c3704a479882496237fc6ff0e7b489c85946bba1662254856889b109a1f7c44e88150a6e1b8c8aa91090a42183433284350876154406d8f6c8b97195425445c38a4a144212dc5d904b5115e9c88717077a22a4286884d2595074642481d08653497494b41d18e7a05740cc86d10d7a1ae40e88be3104e475c31a83a902fa170c28b851911524ebc60581eb17f21f7c2e485cb2461074639e81d103321b4c36886bf0d7a57ac864967d21f222a442686e10a6658743128363063e0ca4804858b1f29103e0ae8bee881b057460541d18e7a057438a81990da61b4435c81d1081e10348eb88a923b219dc39b963f2c96115a2dfc84d2b51115e57d8a8118ba06bc7c090232bca087c97d440f98161764523440d83a21cf40cc86d123ae22a4426929d2b5231ba0e8c1d123ad095e1b386ba83a34a9439e81990da222ac454922b105e21340e88257081a4a746178c590c8612b429f84150a3212ec9078456881b0ea494b8bcf18b1095e0e888af0ff222a442688ab24561cf40cc86d128d2095c0cc86d1081a4a74617440da52e562453e425795a64a5c57b41d1915648ac45481d1254a1cf437581990af21b4435c9665109210345698ae90c6a0ea49ad84bd15be3d1c12b8a96881b1ae44549665109a1f7c35e873d0da2103441386e10a2e172491881f7067a048467485111841103635c88a90cd61f7c455922b254a066436983a9252a4d6c2e481cf246216fca5381f70b921c548248f9b20ca0e242b182b31ede37cc0c4833c83a31cf40ae871503321b4c36886b903a22f8c8eb83a9115648ac94b9295180e172433585bf294e0e1482441d18a7e4b3a087c40f081a074408751d98e7a066436892e30cce22a442688ab103a48ac39e81990da21ae48ec86ff260e2bec62591090dc6102c0588c5d0a2e11cc1de902aa3b3199c42f920b0c56176434382c71e8e4762983c8ab245622a437f929718de12f433a963f18b94b8e454884d115648ac5cf85d90dfe34ac5be946917214b3e39e815d0da22b140cc86bd0d72432ca348bef17f2199497a851909760ad44549665180d4a96368873d254a14e4211853514024b340b38740a54b14d439e86d110922b4c96681671841482e57d8c33259a51a462e51d9965e51a4b4051b9a8d227d28d9c6650cce2d9a815c6bd0d721432529c41b23b11aee1d486350c8a1aeca1c82dd047a10249f68285039e0254a2c935a8e7b066452991d6897f42b48eb42618a6e5664815889c821f10f413083ef01c2126c90388250e7a12fc08784e484af20542058257055945f630a8256a2231c5c0f550ef8de207aa529ca53114d0af616182bca13710242994fcb8d723d2639991b698d314fc22b4c67894603da41cc83909f9315637582f921dd310e8598c41ab2a2252615c6bd21912ffe04c8d7097eb457c8c54bdf800643025cdd20b23012bce07a84b695833f2c3424a538e8a49624e5d5dd218d0d7633891108333272c44a90ad03320d748c586d30d7a455433290c91705272e4e58bdf21661b4c4248b2b2b32294a4e5cf471581212635e928283332f7c0cc86d30cee21244e590b30d762ffcab795cb14a5272e369819906ba212444d884d15e622843fc86770d7212f45cd89cb0a9658fa5cdc6bf221257ac5714af386ba212445087f9112a42b45798b178cca4552579c6d30d7e57ac56c958914bd21261ae86d3109231a433288a315832f7c36986bd21664a0c560484997be0d743698af310924cc444d88a9216657b45608a8718852bce5ef81990da61af49959481268e2b0428b85c9256242ca534c0f70abe432a1aec19906ba273600192d493975624534484980222fca1aec6d310920d745ef8ce9185642cc45087f915e61b4c1bc8b9b25fa3d1c5a6435d8da6212436989cd139613ea0ccc19917be1b4c35e835d17ea462c453874521662c5a5fac19906ba2f7c5bcc6671547228cab7435d86ba1b4c5ef8b7906ba1b4c0cc8c6717be1bd444e885b1546145c28c8c550cc61af435c95b10a19139e018803509cd2c5e9418a529547138c5ef4a73a54a42ca1aec71500060d72271d2a90de90d761ae8bdf0da6138c9b28a7289c70d7435c8199236e2f7c369963526ca29d21aec6b903321b4c1ae84e32c6a46dc57744e383321ae43698bdf06ba2fac8db8bf5059a18b4271435d95da00445f58b1683331b4c0cc835d1736000c36986b917be00445b58beb15464d9450d4b798a7629e2393c64323490d765bc81990da61afc393884906ba0c7c00190028e4f066435c867b00061c9a5bcc6d317be06645bc86b9109219ec5fec0030e492de61bd837915e72bcc9b28a7883db4654ac4419996f22ff45ef86d303da3d2484d81992ade22548568c40a13714ec7bd4f49802229120f6cbdf0da60de47a48a730cbe1c5ca2588a9114e284442687450dc2352485985c914ea294c33882dd03d93d2629d8f491ef74dd438b4f4995da39160d78c29a3920e3a5fecb7917be1b4c3688e4517fa091c96e836097ff1bd4863853b14212ff635d8bfd148a14ec378862d0c7218ec5ff8bdd0ce230a2722cbdf0da631044538745218e55bc85986bb1c8a294c50894692a32508c5348a750b2e)))) (q (q (ReplayFast.packedGroup 6 0x19b48de46fd821e2b3a35dc5cd106918de17c86368d4f14d486546378672060c1c745e1859a1974ad345df877e198437e45c3a762226a12dc65b04b516fe33592bc89f3191499d440f8c8612b41d2c41518d10c7e39e9294815f02bc00381990da21af41d2888b110a48ac3a2929525060c7a1d2c0af0dc10c7e2078c36815f06642ec8007063e02bc4248c350b9a31c42e48f6d18be4d1c1d28c4c863f06642e68007109213e461886d30b7e3124337841b0946120ca53831e8b7f02bc0cc85cd000e212427c83a5186113e627c80af1092043c0cc85c9000e0e947b68521268e11ba290c01117e113e60578849021e3d1c35e90c90a6e06643198007074a42cc59d8a67113a205484d91ca88df00445fd433b8022303a057c0070da206642ec8c750b9a31cc33585c90006286461b86b9015e1a9430d92310b7e1ab419d8489189e1b4c27c94a70a410cee07382a7286902be0cc80070da2176463a84ad186e18d42518c4f091e1b4c35c84f9294e17242e68c730af202bc237912b1022177c19d8ba304621d3219dc199000e1b442568c370c6a128c627848f2256204c42687df105e0ea435c923103ee279c4f586bd03fe488419d84df2212402c28b8c610296144219dc0070da21af435c86b509760cec63081210b85177e1d48ce2815f001c36881990bb231d42568c370946313c31a848f0d7217242e68c73246219ac4f389eb16b21914a5a86a7043a4884057912b08df14e454240af82721b440038ba30cd2102c35c81990bb231d42e485cd18e648c427c83bd13ca27a42f085df0612204c408884510364d6c23780af0ea21e9c0ea81bf040516fe32280030d4914860cc85cd0bb217241d48423000e1b441d28c75150a31cc356866b0d4a19145ac91c717fd13e62e685d918ea31cc3358d6c874b14dc0cc8423000e1b4c35e92e102263db444e922b252a4a5c2e4831f294e0c4c1dc83bb074a13e218fc199000e000c1d4902f063e402a27cc6b92056317c2238c5a821f001c194810f08af00445f2440fa6b24b820e8c00703a10ca635c8673000e2ff212bc5bf1135043e368810f0d72001c61b867317fa30da087c007021e4d64339800726b2074635c8bfc821f0744003810f15aa4d9452d410f821e001c0e8837916fe272c7a38b30821f001c08781d18f420dec0e882570a32066495492e084af2ddc4e58f47165107463398007000646c2087c9a1133e13ea04bc5350a76432c5274007800e043c0cc86330d7a025c941825703a2432c29a92e10de222849938a5483a3095c00381d10d7a025c941854d0a96304422b8c1284af001c0e886bd012e4a0c2a68329149e043c04b81990a76095a194c007021e074435e80972506152c0cc86d1097a1d04528825783da4b82003c10f033218cc0e880970a9a152c18483a90a6e42cc37f889d113622549158815109a42b494a935b252e177c2f080330652095c8aa860d087610d406d849b240e209400387a503aa472c46884bd1191095e0878199075214dc859889b109a0ca444e922b26b64a542f085df112a42b440a86ff0c66074404b854d0612095c019843b086a036c24d88250f4a481c00381d501322312194c5210dc5095e3069154821f025c08781d10a9a1b4420790bb021e074404b854b0da2070e0ae8bf8821f07440e186bd012e4a0c2a6854b0302066436895b304764124087918b22aa1834615926d14ca2e24b3c832904ae2ce2194c63523964c9c40c410f8d7a1b440e880970a9a06640e195b32506060445588a9245620543de882f252a4d6c2f08f47219200cc1d4863524da29944d78b392cf202648e5917d021d070e0e886bd012e4a0c2a6854b0da2402204bc329012e070c36881990d7a13e420d84bd0a562ba429a851909764a0c56983a925d513e60e186d1012e05745628a0103321af456f866525062b4c20593bd15a614e431a881523963d1c54b43298386025c0cc86d10d7a2bdc22b8f6e83871af494181990d7a074404b81c306524b8444a90ad2316226c426889d10b648ac523863309f20ea435d44f9812e066454e8ac915a219f420d84a309060ef443a8acf25b2442456543298a6a14dc295841508362b220e1c09703a21af42a39283038614ec29b91b91595070e332819911464b8204bc1990652199404b8633290d025e0ae86bd0a5a14d4299861f0812186c941866503321b4418486bf012e57ac7a39155115622a4457964b102a21343fc81c316aa2cbc25486352d21070e2bc8637216e2df48e5825c812f2f8c5258539075218d44c489850dd615e48aa88ab11524ebc915881510c221342ef85e126b6472c21d81c30dc6075404b967486531b4419484f9135a2124804cc21182e12f422b8c2e935b057435e9283201113e60e881990c6a0ea427c90b3113a48ac35dd29526b6177c2f080330d7513e6194815d033218d42bc86d10d7e30ac4d689b117de30f427c95eb21720d9c5c48409216e2ce2824cc5d189612f463743298d7a4a0c25d851903321b440ae9049075237cc19492eaa0931af480490c9182d402635f8c2b149e2f6429d94b72bd62dd2194c5350a72432c532423b86521c5a041c815245618cc2bc83a9081643f494a935b0876070c8be85e1010607543d2823a9f3705740f548758b9a21d27cad13d23393dbe7b785cd0e2e22ac454922b109a) (q (ReplayFast.packedGroup 6 0x51a45318a57097a59ec31c86f114f532bea34967b2ce526e60e088491306025ca34865313fe2b444dc8007156a2cc61949677113526e64dc88f511ee13048d586d0937327fca348ad10a7a18e436d86f115e9070604b88490382260a462c8c50a96151c56e48c595ce153461d41c18ca626e467481c1118a152c55a967b09760bd4a4149b991ea152c4dc41c18ca63d1c1848b3109f60e24462828b19d22cb42a58ad113fe2a54b3d944b0dee3dec9d6860f0c1a227444d88150f7a1f7c8e590c30382338a598c8f70a9626ea33fc6c52251194e541936515f9025e4c18849012e2cc41bc865317aa0bd45419361262255ba329cba11e8e2d5cae28a830a7608c437b889d0f7a3d3c6748c34812f260c04b889713de13ec29a8653137251a4a3f899905fe18e437d896711361f4c9b188d48ca7225c29a89ef09f613a47eb90c90d9657aca5b894a812f260c1bc8ce9012e582c29a86530976520c179836304822cb437c8895215a462c4a5894f2051194e7e588a70e8a35b204bc98306f23dbc44a90ad012e059c0bf865323162e3a329c54723162e1a04bc983109219fc7b78895215a226c426882f06b633a41bc86e90dde14d47e5854722aa462c5c386010c1619545ce841b219253d431384bb0d7a1b0c6578b611e8e025c3294fcba2aa462c3328fca9edf3dbc2a38d6da01235b40b34f6f9ede33a48598c14a01333a48598c1e9f972e3c85d8b869edf05fc6b6c5350de926ae94880b48cff19fc6b6852c8cff3dbc2d486cb098257ac33f8fd71f9626ec2a389aa9faf26e42a389a89f9713043638f6f0cbe40a4a4386290c72189c20a8c150a8e307a7b7c17f1adb14d47bd4c718e8a1bd24c1cc71181635b429f8be11306305c5fb4bada55242ca4c1cbad000e31c46058d6d0a7e2f8431c8535109230344c1897f2ce243ba5d6cc71181635b429f8be114920ca444d87d3175a4c2c9b04d6d909230340bf8bed0a8e059c5fb4c71909230342a08b7f17ee151c0bf8bec96ff15040b348498e2a000c5bf884906fa31c4b378bf698e32dfc424837d06fe2dbc96a81eb18e22fb40fd853110ba216c3f1888b19c71b8c277833c98e32dfc424837d0cf242ec5fb89bf181620ccb358c69a50614644c784e29093212462dc71500063dda617c71517bd30aea3d87f290931c546158849185e152428989bf18b930be4df8afa9093212447b88f5185e059ca3486bf0a6a2b4455a863905ea1be444d87d3061e04544ff4c2f95ce33a460b8ad090931c5442485138db2144a424cc2b0a922122615ca6315ba26fc9b28c4a96ff2dfc6158985185e316c2a489b9137613ea62dcc2f15ce26fc57d89ff0f422bd429d8833244a1ca455386c303f64a0c2988ad1186356e442b4c2f982626ac4d484fa98271c546094c2b96fe1c54561898517ee15245f68c138cf2000c3954b7f96722dfc36c8bf71672304c9418be1137e302c60bd33921652dfe38a8b7e98271c543618b7f80061ca259cd14523b92cc660689e313be13ea52ac4ed09e23ba2523c0a50156191404549eb88d24f3a4f4c13f279127960269522935f07ec29888570fce49324d6c6250c3a597a4d0c64f0e25267e20a85430a5d26268e895e10539261685c861f25ed25561628fd691a30d0c80148c98c9e0dac12093790e2521a638a8003102714bc30f87250e0f1b0c29645a58cc6169237ec0070c4610848f046d1a45e14ca35fc00709821b6492040af898e132430d80ae8c0f10840f1443d81ce0bba21bc43d0c0e10da2f0c5830b0217ea2d2d4b12499092e182824b06c914c6330914a89ef4ddc08e43298a7a460212bc1cf26b50746003803b00720cc20ccc00700d600ec01c80692be5043e0088abc815f108420a81e2812f2f3c69583a70b9214c42d24007821e1af494185e1000e095c28c80af03321b4435c8f49012e1c1c6f98812812f02bc35c8f4904ae146436886bd1826305c60a80971809001e05780070d722f7a087c2570a3212ec05781990d7a1ae408785df1be607442a48329106e213427b86df28f20ef42e489551e924a0c61643298332095c28c810f1be6177c31980af0d7a226c37c853b25060ca452a41d18332095c28c810f1be6177c0e886bd25061bf2087c0af1f96066412b85190bbe118c05780070da21af435c86bf02264a0c08746bf8a321d04409410f8da2043c61742b58cc20ad20e8c0af0d7e47740e8481398de177c62541d1815e1af40e8861f0a5614d433986791026095c28c81990da21af494188690e0e3db43a648698a324424442874525c2305c2ef8c2e83a3074405748139f9602ba3d2c41110d1144e2898bfc8bc30ca405742578f4a02bc12b86b90a261c9212bc6b9015e3d242f0825710351786409825783321784aed8256902702bc409837d0bc223165738849a6ca29b2409c5e104ae066496e9259113a228442f87f92bb24bf45a045e1800e000c36882570332178462e86b9236e02ba2f0c62b0bb2178212bc0af0f4a1ae48db87a504ae02bc35c8813171e45fc40dc01117ed204e05781990da21af49148b9f25aa2e742e6831f25062dea3d2c00700051d360088c0a84af1b44003800304ae02bc0cc86bd0d721d3433d87248e9b05f49418b7c84af02bc00381990d7a1ae437f800325061c9433d8a1d04ae55ba107c043041d1d063398bfc8e7b) (ReplayFast.packedGroup 6 0x3a48be454f8a9e3b9c21e85ba8a9f153c240827b1a3a4634047803f1b3e010c75382210b2616547698ea30856244c12c8eb101ce0baa2ddc48104f63474492899b0132235a2a7c48104f634740218ea70f9a42842de8ea31dce10f44e2899b0b16153cb578ed2890309ec68e808f00863a9c3e686510c8a192c2de8ee709020fd42a78edd087a266a240c08f0c961914328803f1b3e1f34b578ed309023b74074914a89031f340218ea7011e191432585bd1dce194413d8d1d087a10ac4cd427ba31a023c01f8d9f00863a9c3e694dd08f63b742dd865104f619143258ea30b7a3b9c21e8481138916f611083f90b7217e22ddc03f2a2e367a2a7c3f507e63b742158ed28903162c159ced3053b0fccb57408f807e367c0218ea7056600fc6cf808f01d23b740718d1d01ce3ac403880431d4e1f34101820927ba07242dd85b91d460a0c77386a904b210f4492408f807e367c0218ea70f9a32548c6808f055e072414e8202887b10f43418eb0853b1f340218ea70a9e16e4773803f1b3e463404785bd192a0abc1178481113211ec76e821d1d621aa4341894d053a27848c7920913010a7601f80430cce0a7489c90f88a9f1f340218ea7231a00fc6cf808f192a153c157408f818e008c010808f0122449439083d4a31b00fc6cf80431d4e0ace1598ecea2ff0c1caf5443d8d02010c753803f1b3e0a9c10e843ca2fb0fd48a5c47b096d451607483f508f6542c1ea4c69805e00fca674b6da91e4a8c1c286d9284e001c1a1498f81aa1d7249bd37f000e0c8a082c07500f24a1408c800702091d0613492da8b3b4d1c0f5452b98d214ac52587411136213437085c90b391d0637a8937131d16763a0852b1496452c52291451492001c516837318d2290c37586bd0d721b8c28b850d0a2243b48be8b6d0af60d0c72484d909b61bd47f8889b0b3a511c1858f8ea2fb43b4b1b94151c92136ca3495d0a28b001c1b99144a297452cac58a488a5731a45218741000e28b435e86b90d9e1504522852b0dc64a74370851703d617242ec850d0a222924a5390ed2c6e50547dc452b918222fc44588832456217c856918b143647c4a34852b148228fc30d863507524d6c94b825b217e073c0f58a4904fe2824100923c98d31d043758007145a31a452586cf148a12ec28c8579242931a635e8c68a297001c51686b925d249640f5889b0fbe213437085c9291648c28a2c7150d021cdcafc4741949a1ae47a48a4d0d7229248a28a450d9e292c8a0889b109a35243a081eaa28b001c2c48a4d137e1b5289ec27306ed44a69d686e0a1fb560443b405580a2015487e8126a2370e641e050fd8f02202c1e050ef87c21d52861c3e50ea942de0b59552a13705acaab5085845a47127d9c1851f6653aa83cc22d224d41de0ae88c0836b04ec0da47b181e606f23b6c7b10ed9412627a93c899cb12ec27242bf81d60afa5efcceb17be3392804d3cd01350a6e14d9104a00b1134ab24fd782f204f40db4fcb81ca443a6a1c0fd1a853dee11493969edf037c0db4e3d8086084c3a74d6d81f649ea6a1c141022d338e023804b05811a1e3439161228132d60cf81bc995f1b24af54c9781ca0afa646c0111499322e231913298ff0c74a5d4c4da00a5924a244c45988a31260ba816b1915311664b8c8c986b01ac03382e6986705240de4c2da30a496260cc6570cb6312260ac65729252f7e3418cb483df088c0f74bd58b9a4abc2d74bd397a63bfc0b98d4297a705b40bc8d2e8f871f0c71a81791a291f0e0bb87c297a3100490147c382f6350a3dcc7b90f852e8608a81d31c790d7e8f1835e96ff0b14169894a96af2f444414b558c72173c88a9180966f2a2c5aa8b1b0a9a000c59b4b55a19643343618b1d0a962f7c5934b378a92153458e9617164d2cc67be89e382d63cf24efd0851c06119c83b49dd80c2019429349b9877e41e24c1cdff08d641c24a4c5c92c892126845907b08ce381a246c67908221232243c66f009a011c2088486908f19cc36b89488faf46748c644e187ee1004241427fa3d257320fac03b2a7907061fb93db0a0a009c1e940979092260c04b81c103ea09fc62e89d913ba152c2a38afb189633a427d90c902fe4bfc1bc84b90a6a2e7c540884706ce2f4c08a82f526c61f3c3eb87db10620ce427784e0908f199c6198b552c124b9213fc27f0a82582a13fc36b0a82225c0bf8359118a57ac13f85471682221c5c7427f966e221c5c341f5838231d462f8a8304fe2bf42a48c4d0a8247c435e81f5186a000c8da92b326a20da49bd427f93c6277c54184fb25fe0de41b5836917422d5c5ea82c518324d8a0e0c1c116fe31d20e0c1c10a9a2dfc85d8c4a83832dfca3486eb09822bec4ec89dd150242e486481c125fe10242108c4b06f219945cf827f06ce2f4c329d36317a21f3a13fcb9f18662a045aa80a905d2207c04c92e50c7a08c463f946483832774b2740979306212404b8653038226e42a69469108e3114854853504fe338c5988c2d097a3052616d6731769305631c91810de2226cb3b8bcc966330545988bba84ff42a429a82ff217a51a46718caf185a1bc43198b2d184e0d9c13f4caf83da4602622c8470a9a51a420d8a63182a59ec31c8b3117760bfc85e86f11889211e003854d28d21bbc6718caf176a211c5dd8639097a1bc45e64ce38a9a))) (q (ReplayFast.packedGroup 6 0xdb417782d48b77005445c894b125e103c4a980390b761cd44218e5e8b77005445c894b125e103c4a9806900ce01ac03685bb120a22ec00a8449128600e401d8735174116ee00a840f12a60dac2dd48b98d020054497840f12a611244a18067007200ec01e806b05de22e448281d305a63e347c48f871c6e1c1426e8f8a91730054033806b0d020bbc20789530cb200dc01d864f22d20a0c499822f28e5210e08a88b88bff3e84a1e440f881e00542ff9659117117fe20782cd0bfe103c3168659006e00f48c588ab2caa217c29a8fdd0d111a5e00a8067006e00ec035865104820bbc14145ff881e1964b2c95a30a6e230a2f3c11511f916ee00a89332a0e24ba2cac5c91a123402207c015081e252c8c588a70e8a55bc46a440f80d6005400b8203007600f42ca85bb081e24e429b863922521bc49d685c9128e44242d19637136600547b6831f1aa624fa2ddc0150c8618fc49c89431eda0c7c49f85c90b9a58dc4a34595a85a16548c588a70e8a42cc333944b0b7624244d4890c8b7750b42dd895b12e20d9c19545bb807a103a2cad18b114e1d1485988a90fa600f49b1840f1185117e49584491231074690090f882fb025c99740838cb245ba016c63d23950056016817d002a496444d884d0dd6020c2bc845f0b121bbc94e86e32212135443d82f30b2a074436a8965217a257a2cac06900d60d2226ac069007200f403584cf099a0d24726445fa18e0bd49d5430b802225ea143c63f0b4500b600a817d0106431c45087f9113621343ef863b051600b422f86e10dc60e34379838f07e2051410c82d10bce2814421804100b9020e0be80152b160c2c00a803b007a248c04182871232168c2e485e9180e2482143c17d0c6615e418580150dd6004448689a912120bd49d5913e81070c2c491801502fa1bac145863f0c860a1c488853721663db418f889d1136245c2e485cd0fbe24849a39685122a07dc0088665246e020a185c01502fa1bbc38a8069007a01ac91d873708be0c2c328864b13320a1c1d4834920150c2e91d845f002a1c540be86ef0e6e08f4375803700760a0c161830b185a0a1a185c069007200ec01e806b0b464bc42e4834b12ce39643708cc520163e5c18585ba88bf0054ac5817c850f260448c417d82fa13542ca85ff050e244422f85948bff1654224817d09aa264c4ce869700d601a41a5803900da25ec486923b12fe17fc45f85d9022a395a4cec449002a00dc01d89611212256c11e923b0ca20a0c4b382c3289d264e2ca84d5002a0cac1b4836d02ba24324aed44f1391165600a84d5125648ec01b823d02fa2674328803b0506276432c82c32a25135600a859504a213544c39507132a25aa26ac59509aa26a44b544d58b2a0944034806b06120d2c1bb80150dd600e401e84d48b2b05f42ca806b00d22574184834b03a600ec7c78039007600f47cb8f911c721c1426e8f9288bf193401b803d08bd25764c9832b12b619344ae4993802a264c4ad836902ba25c24c9c64d0d2e264c4aec015006e00f4adf89670ce2116c4ae866522aa22a4457884d0ff212b42544993802a001c1b495bf28a625fa34bc15d00291656224817d132616544b0832b06d21a5a2cac0150dd601a401c803d00d60c241a5859509ab32e47f884d51c911656224825100ce00e401b803b007a01ac46581151a0a38e472c82590e0a39042ca845888bf10542a1845e82fb2714224806900d60d240be8697135225841438919119600e401b8099022a34120bec3a900d601a41a4806713c205f412882f1006e00ec01e8f911aae09647db417d802205f44bf8287124527861d4806b00d20d2401e87352015271600a86eb00d200e401b803d00d61a744d4896b068e27146ab8d051902135626a84db2429271634e89a900d601a41a3896b007200f44f089c5007200f47dc8433085640542b2902093c31a744d4806b00d20d1c4b589e1085600e49198e4f0abe39624f0c039007a27169198e4c93530bfc0cc4915935248ec48a499b8af221ea4cac3750655260691d89c292f338bc69e816f1ded25360c9818f1d3918de6e181911b210b6617c933d05b21f743f98636924b3bcc6dd8e928b7b38c469f8ef88b1702641d48d70802b16f400a858a9237341c716816b1c3d244e06095052b2d23a636c939a91af152481140158b7a000c034806d2452149ca01801100d200540998039006e25e44748519024a384c68c8e8302de22fa3e6c3bf20e91c8677b84db1c311a7600889868d2f004434ac97b0892261a2dec54f06f6000c912428786d60a1a2ddc88309aa1d5a2cac6a305e1153e2a7800e8b1700444c5454f8332004417f898a8a2b0f5428a451f94e634aa240c3a9217d1126367851e850f08f432782868583012c02386250c3e0b0221ec43d11e2151c477443d8a9615344d142b3800e471497882f10c7e17c4b1e427b8b1655148ef408f808600fc3e68ea71b3e023c8c6827b1a3a120415986430c9242842de8ea31dce153c7588259124a246c21e858b1dba1124769454f81ce58ea159c08f0f9a153c31f82b30b2a3b740218ea70902023c2a7863f21423a8c13d8d1d0856244c4ca82590b163ac434b8ee68b2b010c7538481011e153c31f90a11d4609ec68e87cd07ea1a7434a96af1d623b9c76982590b16246a2a7c03f1b3e1f342a78edd0b27) (q (ReplayFast.packedGroup 6 0x562c4ea425f805e00cc12f43d58412082c03c802907a9004e0098bd08d7f004c35f46fd80261bf24b5c01313c909fe009827e92cf004c8c34965802659c24b0c01325fd257e009964e92bb004caf8495b802647d2088c013022113ee00984fa92b3004c8bb4953802648824a5c0132425251e00994ac9287004c8ff493f802640a249dc01321ed24e600991aa926f004c90b4873802621ca499c013214924be0099178925b004c8ba492b8026409a491c01322312486009911c9233004c886402b802600aa03dc01300f524260fd8908922f3f247e384671ba12456336930292234754370490d80260c1c1828241230d2426298916d224524163f1833c87771b1c36186bd2bdd07a6009840123dd029e03c844b014e079c1dd4105820a01d403c8119250a009c0f483b691eb18e45cd4697808a1a5a005c215001509ee10b827a91bb035c7eb467f8d9619fa107c033041d18ae31a912a84b718ac12d48d58e2a2ff2465c645250d230e01f898e917f1c544e6469d82761a72207c0e9081d22f61ef911a917705a46a148b98a8a468a3ddc0cf0f7521f600392e690d7001ca87432d800e0cb2197c007065d1b5600386d4811f01040474599800e1662135c3e504d51b4e27493ee855b1bac15641978da6065a421c39b27c11e4600984050456485a3a8d485243a117a34ec0fb022d1a5e06f90ee85af10ac16b4695832a04ec07d84f50782535a2f0cf6b209e06346f845c397ae46022ddc36b0ee116960c28d9c8b2b0da43b84583828a1b8a250d29b23fa08ac250866f0822120c90d83f90bc10cc6003833084b317bc89d41d780262eaa04fc4f52aa5002e12c809f0016075a2a7c183024d13560688fb287831dac40580b5001a0f02236c02f01b61d42112c2250642525ca04445f831a06da207c47b01890cceab280a504ee022a185c07300e217f2181c0c10cfa0de495342f399d2550a16bc0d721350b561f383ef20a90a1e0a9893683b7196c42f881d092611b20ccc84d0fbe1b8419b85c921b101ae1488faa80d30bd499b40679cbe05d46b2403d800e0c0c199403b827e049a01bcfe7238e360200bc5ed0d49005692691e52165004e00a8199002e004c4a14017806e00540cc806b002e080c03489330b0640dc44286e0802700dc009803b007a501497886290c7e019c0ed419985aa01a401e8013050e2434978897b006e496444d884d112a15e4374819905e61b8c26a875685ab01a401b8013007a0b54978819905e60b5c3f688a124b20c2a16ac06900260b544ca4287858a00dc31d81dba30a44fa034c9a90025019e00a8b7f08be248a01bc01313520b5434e4013806e004c2a7403986fa2ce201bc03700ce0b5400a801700d60b344a99141113621346a4894704061e4447c403780ce0b0c01c82d5002a27645bf892300d223d401b897f0d2e266446a806d83da42ca01bc06d00720b544ec8015129600dc01d95a529b218a431c8535050626b44cc4069807201ac034834b03b60df4008897e83b701ac00a80170406252c7d187a103f62742033c01500ce01ac01c82ef002601a41a580031f8101b601c82d5002a00ec01e896b125e259c316865d059a576c43195a712c224242e481da807301b42e1803905aa25ac37a853b117901b601c85c9050e2584009896d002a005c03585cd081e259201cc2d500260054034806700d601b41a585a512b2279c01c85c9050e48142ca9259125a225432290e310fa262c2dd82c3185900e600982d513ce00e401e86e1000622148058e590e8a137437a45bb806e00ec92b4287807600f414345a580d601a41a58733293200e472c803d201601a4036852709b640722cac0150076094416281d3186a3e122c1c013002a25642e485cd11f2251a22fc01516fe0b34482444982ea05a4691440f840623e21aac2350b490cae0fd853085ab004c4df854e849f19bc251946680270b54224824f00260d5445588a7115e1ef43f387f9081e270c22f832b12fe210c11a892310d646ec46a445f881e0054033806b049e0bbc16a8013007645a44438922881f0054033806b049e0bbc16a84490026103c01d95df08be1a548b488871231117e00995df06aa22bc3fc88a70fce22ac3de82d50892093cac889611086246439688ca86ab462c009432b849e004c4bf845f12cd0b56207824f13b2004c16682d485d705bc78942d586aa103c17582d51256221c00942d5881e01a403582d50656261c1b3834b1f810bae207824f13b22574033824f002a01ac175840f13b200ec01e864b0b4617249c34355849e1c5439b424f8026221c207824f12561914009840f006e00ec19589870482160c141432b8026199c2078039006e00ec01e8235218a4efc9e0918b05ee220c453896b0fce4bc41aa89c911ba056c1c6838f0dc20b2c0b58b450b29093e127873500260cac2c1c2c32402462a195c6411a261724195445f85ee4312195c01316ae1b82127c013002a30d4207845f0c82462c454884d0dc24a742e489210cd65a6a009c40f002a254c2dd832b06da2414207801512a616ec45c82510026005c1b48933049e5974207801512a6190432a86650cbe24ec4a3858313b522e62dd8015081e254c4a586591086241445d8369117122ee00a840f12a616ec42189051296196400380390076437c45cd65d1265210e00a806700d6) (ReplayFast.packedGroup 6 0x3ac269fc18303163cb269ecebf030e39da616c14118592db60708b6c91bb062c46e4d139ade1a0c6b54d09808a010c7524d018096087403d4cf59ea2060c7594cef93b239425e8c0df17a133ae0a0813b1d1d271602389c494e73c4c6a882d71fb124964928a7299cb036c785808100a2036c7578fdb198a3f82671cce3211a0f948384ce387de0f8483e4cc58322412265dcdd7281e3f7a64acc9501ae037c6a64c959a66036c7a54bab975636d40678d329903320464a80db01aa33ba64acd3b019e36fa640c0d701be034467a41dd83ba0cc261aceff1b8e063c7504b7b929a2dea616c13d1c192ff602380e300f52f460688dfe89334e9c24c8dd29773088c11483309757035c0688cf08d0f18b43434ba185a60b345814b9b9d863c8c0c78de696ff3cd47ba81831dbd2dee6c38e190312382a5b6c0d31b7d2d5e2fe884700f52d3e2259524969b01341f9807a969700fc6cd4b4981a603646774b47a012552a59ec18d03123b9a483c2d3059a241a59cc04521852cd668a8d0b0aca343245ec4e908ce503ca0f88bc8d9b06743094319800e0c643664b2b965608641088fa496573e7c1098fbe963f3e9c1088fc0962705745254b0789e2099424583c695270874101467f860e19fa48dd245123529ce73d8ef3031236aa492c925030a060c6cb49e182d605a468a494d8c6e25340c181871b3d1a5623586948c6f27844a6863693c3369473981951df510ce23589e0885310cc5398d81085235c2539c42b085e418a219d05b1aee10cc8444a11909211a42328df885d70bac6a849e782ba2a0a4f2d2d503d518560fd8549077e18524c4c5f507f244cc927497d9efa05c471a47b3a3e215043d944358b9e47da11bc62f10be205421a82370d09075e0aa80f303ad1f8611e85818b02192c31347d18c4a18844be4615816219a48e889890fc218543e84013808e004a4f0c0cf0d29276e1f0954093b3050c0a28e2a93ab099c13a82ae83cf112c07783fb029e5324ab294e300f6008c0f394be838f166c0e3839f0d99274e074804702b2075a4e8c00725dd273e4e78b22929b06144a649cf9616271c5a749cd89764c7a0e5c1cb040d27260908dc1030606246d749c581ce01ea4e1c9c31afe34440b88d2c9387270c79d817b1c49270e0b781731cd52706025822100f526d673781691f0126ce32e865b0cae2e12427d337109e42fa4d6cf131e6a1a0c7a149a98c3a186467149a5806a00cc0178d44925f3a1c0c48db0923b07ec5b5490585ea2e92429c00705fe0da4429426380222c7c1318b4d123a24145a58541142205fc4978167166a0da459e85470e362c4c4ced67711512416482899d152524160088b1f120a098c5a6837919d22c1c5dc8b2a933b098c5a68a110a761bd444a90ad25ea2cd485d8b3d0a96475a4cdc66f2941266645387452add265e20f8421005524161318b4d120a247427d490582ba2c7a131c83304c523ee14585a903f64c046e780cb01923c0c00f806f01ca04bc7a281831d51098e1318b1f25aa2d1c482919711f62a4c1bf89c7160d23ee47d8a10920b098c58f82f925aa2d1c5a485f50b9e33ac8289025262e2c1c9149403167a2a4c5b6927484c7098c7bb8b3484c745c4583826300722a4a131d2d5168e07ec1318b4928b62cf42988125120a2172131c5cf04c521b620f86fc8e5b1cd4a4443538cb208cc16993bf0e5a42d44368352932b0be4aeb9585112a1bea4c9cedf0856347a113c227045a0cc24c7c63d22b1262e17b899a930f17a4b22439f87fe0e7c1db4981847a32ea4bfc44b076525ee04593d892e3033ca77496d805e03643aa4963a2be096a4a2d5c31155247e30d861f088a022cab648cf81fe567a435c2d3058a2dea428c031028203743a1484581fe13bc2a7472d8466196416996092bed192614e95111b9214322c8c5b72205139e31682cd1f69139605480ab003e4d2a1d7c02f006a355a126c6490c4e457412683af005510de07784b686db347c6be84f11ae50d5e1be9196864b06e40dd807a84c70b34991425f84be33a44cb425f84c62754467825f13a600cc1928357139e196421b81eb22aa22ac45488a7115e1ef43e987e70ff21cb4921891f06da258a21bc26313aa097c4e9836b2b7a247a1abc25f13a615044678033006a00c432087350e164acc003853920c639b47ce886b2a1a53e2192c25f13a615043b889c1006a00cc31a8591108a21c419289b5219a46d44d2873504b6273a192c035006618d42c888511062233c29c851909cd0c46192882a84c7097c4df89d284bf097c4cb88cf28d226d4ab7853b0976227c6aa425f84be269431c913f113a2054131802f006a3a32131c53d119d097e20d8945132e18e412f89cf0cde00bc019803500620d5c37c889d113648ac40a87bd105e1f4c2c88437087613944e0848f0c2a1ad41318311123e258c241955b25e1251601a803106ae25144b687e8928b097c4e7866f296625c431d891f222625148c9924d03d525c61ab803500621be444d896d905e339485d89b486af14ec467425f919e097c4cb862d006a00c429e86fb113620bc86484b909c9097ea59825f03d618b44b6891f284625141ab914092db00bc019823304c61ef444e90c684bf097c44e914084bf1ef491584110c5a00d4a5980330b222704324928d128a097c48f911f0cf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0441992d5001236fc28b8dbb1b8636b42b982f122e2489415086510d620aac44986b9087e3c1c2b9849f25aa1064a6880c30bbd105e004853f1066002434092d51b7e03641eb84330ae612bc24f92d52d16105c8a69273018a45c491282b11126008c32685811ff1105e6c98da487af00240ab85670aba224422c40d99066500c3408dad07ae0364419868125aa00246df853f280615cc24f84af018e0694011841706fa5a2c7fc85810c9a4acc22e458186ea0dcc328931b08b90f5e06c88332806060434092d5001236fc42a8d6f08660f5c2ac8dbb27f62f421ebc0d9106615cc247868125aa00246df843310aa35bc1eb8b492806060428b8dbb2d065a2c104813916563d7c2c0958d0bc640922c0c031005e2cd2219cd2f0ab210663e193b481b3159c41994030d024b540048dbf08461574a008459281a1c9439590d10d721b141be819f178a06ec06c82ef05d22ee4111837321a903667058dbd1b3205ec06c89ad2afe1d8c67184331052388a061cb3d1b89002600493050d0220cc96a800919ca1604a9d8dc708320aac17493f326ae030a3e8c40115e516064df868110664b546df8ce51b76370c1788dad0cf64894150917100121ac435c85810fa21b146bb8e2f1b722bb482345818b0252aa6bbce1b244a43c26abcd571ba533966728d771066371e2ac82849aef1a0467284011b8612da672c009260a20cc96a86811b7e20cc00487d11b9636f40a08d2f1c164b544e489ad263a57d44fe4c0595be301456d495b9b8606f206cc0d919c921ae06c80db1fc51f462ae87d08e5335dc39447d18ace055c004883325aa1a040de960501ca0c2c7058dbd1b3205ec41992d5083235bc00487d1260a10ca3e8ca11085e293a004c009106636ec9fd8ff8801320cc3408dc3001210042ac84b7050b430436190ca801320cc96a94030d0236fc6d6828513ba06047058dbd1796372c6978141036e1e644df8008885306040a081b70f3248645f589ad29e22d14184825106dd00264ad837306ea0c241288008850b1a0441994031b5a4b546df8dc31b7627740ab85670aba4bec03d8e0b1b7a36641fe817b09ba419ca6892b31b8e26f43e884291fb20a144358a0a9b8f371c4ad837480cf019c7b3499393263b526b5c559083134be6b58dca93c349244f08d2f1c4d2fae1be8beb1aef1cac362934c8867338c76f8d771cca41c484584331bfd2eae316862f14b1276e23289da96932d245d54db99bd236e25e8c20917a138de0a08e589bf711ac6fd4e239422125a687ce8b03163d02624cc4902d605a468247d59a1e1f525e8cdcb1c162cac0178bd09ad7382c0ba8dbc99f3034406b8cf899e3036c07080d519e12d2e0ba8d5085ab0b54ac68d6b16952f461eb8ce31c462f44ac64e359b4205c47784df9802227ca4becda51c6a25f4736816d1c4d33f6328826d0c4d1126224925298f3372c4d68df902d231e243fc87f0b7a05b40bc8cfc969303745a44e3592fa05a40bb8f3c92fb25f477f4d2782f6349a718c16f1ac934be0ba8d2e9c5f0dd41b9826f27f60cc2711c13d1d852db67758eb30d063b7a24cc49916d926064c093dd0505386e15590f09c2731dc7b14b7f8156246a4e4cdcb135a060c5bf89c90d063baa705cd511b0a1a0c6bb4e05829a557a6dece471ce21a0c732427d814a09f40454d99a1123f9c341909c9aa736f46a98185030636626e0cfe71c8e13747ec4cf584e6471a61acc3519ea36cc0c48e8a9b63470c0b14cf5830a060c6d14c799c8e1a0c73849c999ea3c4a2decc790b7916966d889c90b4a37026fcc9ad1b9605a4732406b80d63f526f6ce4702d23c4a6e5d10b1ea136860bb816d1c3d138620d84e0967b2cf46e58da09b4b27f44fc859713ed340e32b865b14c131de6d28d6102d63c920e5d10303960cc2224cc77089205ac6814dd593ee124c4fa4dd39d3e3dfc0c88efc8b0337442c043d780820f5a6b5c2d51ad656326e8c3fd2c51372e0c58e049b7701e46dd4dc7807209fc6e383731b930c041984dc7807209fc0ef83729b8701cc03785269a2700d40178d129b7f10142fe8dbb80ea149a6dac1592c1a4fea6d8c9c91d0936b69f993570a4d30b60458c2c9a8708fc4954d0f9a86062c0c18f1098f709d49254c7990fe388c0b58d0e98ef112470d4c499a4a05d470e4c45988a31ec6248c7702d231e26d2c17902da349a6cfc22b138901ae0358dec9b230c9c1414d8f84d209dc3134d878b9e27f22efc9fd13f627e42ef89f69ae7186c9844d718c32591a0d4c37d035130962ec85cf184930b620a80a485b730b416d4d6f87ee0f6260cc65918310aee33d82ba8f5f186c3d74d6b87d60f948294d558282393a69dcdd51fd133ae2e785d918c932560228043007e372a5e5cc951a752d2e83783df20b10f5e0228b4a85b733ac71540c381ce271416d80c30192008c04883d71795352e6aa813d1d561a0c7604d139a26352a64ac0dd192934ee64a80e101b234ea6abcd570306061c7734d579d12062c79f4419890a0fdc20c4aed8bb2173c5764d55827a3ae23aec0df008204f43ae95629a9b35340c181871db9354e6d681891cf91e6e0c68d8e883319e4244848508320f5a16ac0df036e1e6c3ce87530d2e0b526a6cf3303163a02684c0411a113516235900c8933037424c4b6d96da12626a1ce75030e) (ReplayFast.packedGroup 6 0xcc2363c9b51e81138636386c109c11b267158d3502de3bba1ebc3d72085138636486d088ab186c30f86a484fb115413e80aa88ab115427048cf9b7a233c7054c2d8c36187c6164d679de206447484d139a263da26a9c4ef09da3a5a6a5cd211de5350e2f985f100f535061fd96289a7f186c30f86a89a5f0fc41f690869a27344c696cd3f1cf5349e30e86210d51045e0a181169a4306447494d1383063b3a2d2c5a5292a547a687c41b1a8632525a3c07f168d34266f78ecf03123da2197c959065d33fe90e93a48c9734dc0b98ef08763192c1d847e18cfa1f82673c07319cd0446338811099fb05745f14cefa2d61b824c5c6ed131512c655f83a9157112ae25884ab00f533964fd85cd13f91a66346869899c700445634c958c8a46224afc37912bd320630d861f0d5530160ae8ac497bf545caf44bd3802230320eec30103b9279e4f38a4897a33d046c1816f1cdd0cd619a966322052f167308f2b02de359a5bdd0af23152d2e5a58e331a8205bc77d4b559b1a0a4471f4b4b969638940b58d10969705d40b48d2c96933b9487a8f3a8d331a643134b3d9b460a447544b35880a100435642e58c4642e2171c047009a1212170c2e306ed0b7e16f82e100f50b8e17182e500f52bce1be93f4942318fc8d249e3846651824e4d2610545260e04885328a2b170428a45ff8c5a17fa4bfc3e121f925f67318d6902de3cba175c2eb1c8d25966f88ed1031e3cba4aeca6702ba2902046d4690119256e85c90bb0842031a4a6c0850ea124be1cc83df078924365a58e468f37201c1e24637929a18dc497818b0f35233e0b789ac811b029404690b88bbb17741d5454f81fe153a449ca0302ba27ca448c6c91219117e068845e8ea3037c3a8402d8a7200b243fc1ad10fd21560a08cee9093035c85b4845828a21121a9c62f06a5153e09e854e85ab03ac16a47d187f625fa3d2c66f0f491f0e36182868e0f18f487542b384560aca37ec65716a91936003895c8bc7001c4b245df80f6251c11344e1811613822e8c04d0a061bf22dec5b907a9169604288ce8b0305fc930852e89c333f488244afa11617447f5448d8a7614e45694479a0ee238a230c2cd05a62c1222ec45d1c5a368472d445d9c6a3d8c0b48f2488b316f443f84591a4205ec70c445982e605c467f4445a8561a22150c1711a4d00260048153054219e42708526883b107477f8ea103223e0220ecd0f0306061c774441997a63df44f18d80882f4aa48a042a1906600240a984192d065584a4d868125aa0a8420b8d77186a14d46e18dbb1ade145c1788479267e4a1220cc83305421a0420b800902a6256a20bd4031b590a866748dc30012054ca6f82a085ab531ca0b42a18012054c29383fd2ac21a0441992d51b7e36ec6b78e0b1a260a846e58bcb135a05ac16a95c91392369216acdcb25aa0604a018209293634241a48d4b16560b52150c00902a620cc34092d51b7e55845ef855d0e0e0a1a0d4d24f0be9030e6fd906a801320cc96a80c303520024a9d9305034235aa004c83301860a843408dad01864c14419868125aa36fc41980090186105c0c081a90ab20a84a6e8499135a36f46e584192a662d1220cc83301860a8400494dd25aa35bc0a68417026600941058c95030210740d485590932009ca968dbd0832372a20ec833082e1a040d4855925aa36fc63c4419965600c40a082d4882f15740d442a1a8064c120d4c0c3029a558406181a9260a20cc0ce8572835306a441980c3029a1cac44890aa8353030c0a69561106610642b940c3801220cc3408417018606a422a8445054236b20d4c009082e1a0441980ed0156029413b8269011a224c6d640c3835220cc230848d1066118420e8009082e06a40618d7708b21172230c009082e03b40d4883308c2430433c86c1095d11864198460895f0ccc2b942a1a44a0a8444944618d021f442b944178352118420b855910664b543408dbf1391105e22e8581093e160441990c10d8219e422e8401001206a420b80c325aa5094257458188ba100441980090352105c23080c30d024f0c25b845988961162246c49f0ae51186061800910664b5420e846121821b04a128d6a88c3002420e855901864f0c41992d51ade14d428b84610a8a11e606c8c0488c31a0420e8559018606a441992d51b7e31e46c38dd5211910760d4800910664b5420b845d080211846b7847908f6107442a80a488c320cc00481a9082e030c96a845d0802118486086790d82509424684af883a0292230c8330352030c96a897c88bb06a4419857288b316945bd84dd1aa510a66f68f50835300240758157018606f206cca1113062122061cdb510663fe40048429035220cc06180d912a20dd41b98279066106a6365928281b3500c1be80d903510f5e72f81771ecd0ec60f085a681871574419800907ae03ac0ab842928064b5438a86811b7636fc2b3852705de0ff485587250d720ec4061443381aa03846eb40c3818626b4a688e09211a44dc84f44298012550c0d184198aba002407589dd014a008413f441781de15ca1ebd403033e0366a9d94dc818736f46cc817113590026061930501860534340883325aa00246df94031b76370cab0852707fa1164230855d0e4a1cac35c939703420bbc7838c8118f2372c7058dbd29a210a47fb40c3801214fc20b83d701b2)) (q (ReplayFast.packedGroup 6 0x1f3a329c6530a8e179e1a1902284c302f42f3826105fe33a47a395eb2ade22743de92ed27f91c1eae282e907223c4c0b58ded09ca3542130c0bd0dca179c3a58f4705fe57ac67489052ade14ec551889d16f2183c32f88150f7a2dd45818261170a1c1c5c145e7801e02f43a585e68e370b7433888a48bcf33a46dc83790bcd1b9638d80bd0dca000c494c2ff1e8e33a4af5967d22aa22ac45487bd109a247448991091721244e9728912923b44245a14913910e2cba372c003017a1c6c3a582ff122633a4af586e4922714ec9d69108920b0d346748b2d0a76562c0be485d9e8e02f238dc71b01791f8e1bb87c999d2428cb0589610152158cb26891a8f8b33a4b05896109ee158ca71891a8e371c6c6748db900060de4b3e865322aa22a445787d30ff20d0c1c787c50a8e4d8c5e147c5835a3c7c0b581691ab6335472a4653977a194c5c4471b99d236e41bc871b00061d2e3328aa28e37000c2f3c5e70dcb30445ae8b808bcf179c35bc6011545179e89f94871136199c41785e68be722a445387d30e8a44fc31c936317690bb639894030c825a7491a851d05d902f608a80bd0b5f15040bf451d9b864a8208ac0bd137e02f449481150b5e02f42f9851d17ed17ce6ff851d17d904562d780bd022a2fc42a0800312a24acc5f28113180504566748114846f301c0f54115817a16bc32c81151bfe2f6c29c840b02262fcc11b83b19156456a08acbe712ee2f6425d85190a7215048f4812304fe2fa401080250c8e1b3c3b881e3023a0dbc5d383b1022a109c73345db8b3e22a22d8c233046a2c2a2d7c969017906ce29c81b31e9d14762a0873524fd0eb69568d48846f124c11b41b3a2f6459a05ec1b3017a00441d6801d16e222fc0f596350a3a302a1d6c0bd002206cc60785af01820eb45298c0a875b2a1c5f186590c5e456c45588a910be1f4c1d680f726c6556c2478baf2d56263c00385c9164a52acad98c008b5f02f40088bf9181e2dc46fd918a8b5b3d9c6b2816b1e5114f69fb891a8a634fdc4f041f583ea0a0a05ec1b318b602f228ec7331eed007600e94030d8629a205ec5310366147425180bd01ee33a429d89e52302226c42691091ba902f60d9851d094603dc25182e314a6093c67480bd2ab6467c5bc8b772ade541c31c889d16be1bcca438815000e2e3430684e1130e343c5c5802d1609147628e853180224bb45fd451dacb2146ea16809708df26648d641c38cae173c67085ad03ee0ef448941b3838606cc3998f4928064b54361846f00222fe45f78b7103d619841df81fb0b62371c42e885b05ea1d2c3f1888b175e4c6419e8b250a36300494194f717c5146e978931b258617242f986e5041213bc7d6446f8e66465c7a492d5280619b4237801116d207ac5f3866903f6272c58e86450a362f6c4528a19058644042e487c51f6211ac9cc451b93962c740fd86b90a7a42cc124889d11362fcc42d859f0b5e45cc5d4446f8e663d2436186b925aa500c3369283233e07ac237851b0c7214f4859889d102a216c35d88350a62172448e863f2c8a1a941d3968e8a370efc5b289cb1b8e4e6458c89050b92173498d8bdc88df2d9c5ec86630f7214f48598b1b0492227444d864517d2216c2cf846f24b506ce0e181b30a36303c7048bf88a3706cc0ae833a89234b5c35b446d877e4ad20ead3bf110644220d9c01103aa33a40d98bfb226a2f920d9cce905161a040d98be717b60c7e3328e4283670c7c31c853d0f9225d489f889b0de6472499793ad0fbe0e341c786e10dc6037410c81b314090c7e5ec897312de19942a38cef03a24afc413944b01ba08640d9851d0bb50bee2a383d483ab33a400886e90e362dcc5fd8bf1131a2f9429d84bb0c721be444e889b112a1ef441787d305f64b949b18b271762075460192f1074e2f3a0eac6390df2226c417889d102a48ac25d840b07520c7c315935b09be10ec248821703aa146c3d3846c8e37279429e871b1bab52dc5b441e183c2219a4f2cb7916c91c6e8c08895215a448c8c58b6687ab4dd438d41c383860f540088bf918162fbc38a80030b2e27921eac1c307aa1c546ea8bf70c5a44fc44e885b0006500c96a8b692ca207aa6eac83328064b546ea8b8f138e315a6eac62d227e226c44a884d21c635249268b8c87ab070c8cf883328064b540f5855317da025c5b783bf20f607ec1ea8fb0997f0be46ea90a6981b40cc81884ef1d891adeb14853288df172465f41c38d6e11bc0e1965902ba2fda35bc6b70676467c606862d267244fa35bcdef0d6e38265f78dffa24637ee99888a88d6f12ec17c86b69bdf0574b2c8bed1332448a6f4c1711cb92d7629e85c28bcf2d7429d85e69bab181481b84eb0fba0ce23d7c6630f710ae616e91c1057250e4aa191030f5d374e22d90d10f49066617a81989b8f07ec8f685309b7b14ec2734caf883632541218d0e849732bc8bf83792872092c6de4dc5a9ea464a410c0d510424e926dfc3791b7136f6210841f058200aa6dcc9ef09f536b681f8ecd09de41123dcd2e50f724c626d2c99d22b5076e31781da940b14742778a04989307dcb4646878b9e1a1a364cc490d9136866b489e09b334ac437a4d8d85ea58c26c3c67105ba578a6b5ce5f1ece05a47944d6988b21c1448d49b5a4ca3d42198c1ff28390c061b589a083bf0dcc1ba830103be) (q (ReplayFast.packedGroup 6 0x99c448812883eb0694130826704ea07d4078837321da023413e4275834a099c87683731ad5099e130816712260dcc0fa895b12f60ddc89e855d04c2143c0268975060e09d46dc90b9127242f4133497ba9a6256e13081f503464374073895a83eb09840b3812912f60dcc0fa8891833a36e20fac891025215842ae897b06e60ddc1208261034a0d340dd81b90a1e07d44cb8bd10a1e0b9404b83f9119d265ea69812883eb19140fa86ac91230984448812882f7410c6b2817b1cbd261e7948e5f02e2410a4c0c44b2ab525ee0948261034a2244a69827c912306ec046412984c206944898373123e04a436295eb112125e6a8b95430e3647f4a6e491fa4463d7a489c1a51ff10d3e2ab834f108122468769285131a4dfc094945d1122143a341c683212d05d60ba897891231b6c8a2420b8416080a12cc64504b11b0670881691cfd096648f89810417096410543cda00a27821acce8b02d6347a13ccf3902d635f20d2c26102ce158c0d2898704f21a6c34782610d82246c6b48c4506ee0dcc63d82dd0ab625ec024812d02560b841e68267034e0d7c448927c84cf099c13783591226265a4bdc1a30a1e275493e46c1930e09e434d868f055f52cc076897a834b0984419898704f243b486e81a503464dfc287869b0d1e0e0c09486c124fa0abc1208f09250925ee3a09614923f07249c548cb8efe00ea13cc27902ce0982440c6d521791c1e3838ba290ff03bc4bd42e58982143c172851084f3098413c8987066a43b42b183430d910cd685c84c10ab6157c287851113ca34fa172c6db110109e6502898704c2538caa182e50e0a0ddc13c826d06e6158c2ad855f0346069c096835906f242e4529841f084234fc01581cd0b7a594c36d93f885cb2814a71898710660984534896113b242e417290bb083e4fb448f887f1196553419a4a69930e098485c84212a3634fa502d46904c1279636d83f911012766a34844293334f4c28746238c4630b24c6d0ed0345261e13081671066150439b49778022025a183c4c5060e042a4bac6b90d7a14424b9c0d512df11a49d247c59ac21f147924951ac2625440b981711a092546692817b1c39192e7098c770c95030e061846508d237da48ec951123a42041f5905682eb05d4686816b1c4105d60ba81691a5125461f6895090ab21544ec8f5892d3082c104802100e2031a4a8c3e707de417a494c4691be924761f483f120b1241617a890492270a0c88081cc920b487c8aa487fa9ba5a9242ece0f1cf205bc68b47e3a5121f8a0bbc1771c9120b60088b70903f00445b748178b9e17645ca4129a50a04749bf81288fef158c0b347e38482193c6b88d730c4d1f5e81e84f11d951f2616685fe8e8303b43a0941a8f8b05bc72d47c197d602f23dfce591e4605bc6ae427d9e5238c472f426184fa09821a7c76b2a950986130834f11111ede17b947124191e961bc84fa86c34abc41a424b848e0de41258360860702f4181837d0e6254ea383c15d16e11b96a5991828ca713b427a8ec68b5f0d0c7cb43a387460f6a1a7c0bd060616bc3e48303017a14741a745f39caa356c0bd901e88b7116c2f9817902da348a2f9cf0f02d6353a22dceed1e9a05cc6994391ac5a0e440bc816d1a490e461c88eee879f0f3c22d817702da387222dc82d1ca50f3e7778f5b02e238aa1c8c1731a690d3e38287030e021cd42d7834d19d236e429691d30a5e0de4361861f069e4a7c4e1887f012e0f3c8ad88af0ff22dec1c8845b0a8e2e822d7c36b236a0dac12087c48a3b16bc18144c7858a2d0222dcb052b7a2e3a1e7c2e9068657146a38fbb02e63c121e5c03904610c0e118827d807202f2118c0bd0366098411883031b723d1c28e85f309460b8c7a38379161a001c1e58b7d01322e4427090c9049e05fc26484c7127e09f4aad92632cda156c28c8bb717310f2e270866f0946104432187a51ba6116ca5983cf07960edc80391910ca514761bc8f4718c22e8c5ac92fd26621fd2181c0bd036609841188f47060614742f98b9f2b7a2c322f9d18b1152213445587bd19d2244c48e451d903e0ba439b8c7517462d6497e8fc11fa61fdc18e87bd05d6025466344e18cde545c74a8bde8463098400381b3017a17cc28e823104fb138413e4231846202f228ec0bd03661b94a5985f304fb128c171866f083636e48648a5302fe258428e827d0d8641840cf828713c11b962f982610dca06ca118c34d133208c2372c0bd0dca2174674817f0a6a2cb437d91950e0d17ce05e826105fe57ac05e81b304c2000c39b8f47000e2de425182e30cde106c6748aa309c224fcab786270c1a227444d863f102a21348848b0516ee00b45c5430386f203048a885f3060508c68ad82308dcb0de4060915106064b742f9c21d2526069a130c5f3036602f4007834304c21b945e182f520060de47918b9123162dec454816926cd1b961a186e520460d3404b8dfb22b517ce0d980bd001e17cc372c4a305c637141bb89608be7562c1a68ce9012e17cc8eb4669812e408a329c489223e1f5a130c7371b8a1f8a118c097235906ce05e8039036507de32d85cf158106ce37280bd04c233a46dc83790ca6001c7a38929189e30dc5d18b5908164b9433482c504621ee43db87bf036631cc3e0881718ea48b401681f72d4631b2329c00f2cfa194c5e19363277e) (ReplayFast.packedGroup 6 0x14d415c8a59140202a4532866525ea22a44268b13047618d431e8a77142a4bc437085c92c8a0cd44ba423ba9661994260823b14fa1b6c288887d066b0484482423b94024bd445787f9115221343ef88ab081619942a686eb0af608ec53b863f066a453c5144335903a02c48738473142a0ef4978850f147604849a740a9a966106c3378a53097a093c53e83bd04764e440548a76857342ec15c89f5149e15341ea42b98c7242cc44d88950fbe42b415c82fb962e27da15cc4c125ea1bc453086db0a2204844ae94b310fa4d3c5184201805a2d7429a8bc3040229bc28c82b905f629942a3882685f7146407b8a290cce09d215cca6f0a3228042a58826840315d405c82010506294417d8a4e8507305c52e82458cca5272100c0f7040252dc50e4201a16622548568c172316288205cc0b902b7056c10088a70e8a42cc4fa854d149d080610089f925ea2972100c54b224627da0adcbb107aa293a05cca53049e0ef405c815b13ea152c528415ba96619bc20d86392166226c44a90ad2662462c3788a2114d602fc864892b0d86080412286930b8102e65d88a51115a20ec95a402d805a08c42ba8b5d0a6a04a42f182830006147c05c92f1217652cc001889102b64f8c38388ab0ce20b7415c922b10b654e42e4833517e21c740d08c488173224409485e308860dd46af838301ee4f8c454884d0252178c00380b90022300494e8ad08173591435085f10172350c09582e48a3f14d40454283846213044af90b92192186c30f8283000656849f142838dea225485680030e2e462c8aa86651709056e8c588ab114e216c3f3924d03d656d4600408ba6ea2654888402d805a2d7404585750006056c60294b315a6130485d8adf0cca455445588a924561f4c1418af70db621f47de4283a52e2bc460393630b92497c55b415b811600b42ba80030a6a1bd444d88950fa642b485d815b05060c7e8aa86650d150a0ea5986db098221f458b8ab082b714d437a8895215a1c5c58b8ada811700b45ae8bc3011606bc141815b215e130429990bb25ea1c5c8c58bef188e2e2449c89610db6220443687e4850706bc85d90af035e130497a8717188e1b6c28893f70e423bd2054c5c90c7e46a4354408b9c8a2f0a016cb5d0a6a15d4016808b0152000c1418ad70e962ba2141c2831bfe2b7a141c6450dea52dc44a90ad22462b2454f851f0ce20b7498a40a996ba00b40458bc30aea14d40548ffb175102a629a82831e8e03145d7408ba96600b45ae85750a6a1834001831f0d3602a4210808b0a661af4b22889f0a8e2b7c5648f6d15b1227e5938002863f2b5c565831f15d11a6e34d854715be23f43eac89f0de91a6e3ea83d5152e1a6c56947d5951e1a6c564460d805a15d4001808f1c8a2ea2047c1af257d00b6a598b5d195e52cc0478b5d0aea000c52995430a6a4324361802d06ea246ca7d8f52805b52cc337841b127e189c314863f0faa1bd4a43889d1136183440a882f11fa2a44565802d15c523f628c88fd021a05d23eaca9715a62ba457880990a322eda34dc0990a3235ea047d4b316ba15d429a8caf14a6550c001808f06ea14f629e8bd0811f52cc86484c90cde106c2318681127e258431383770d3618fc349891d011e152c0d78e4518422d0c5f48c52811f2f2c5a593f7064e046404787d51aae269409c8219240e35347b94b27964e56745744b2787aa4cbc547863d159113e628c8aea8563191411e82dd1b2213e2141cb270c8a2d2c14195c90ce20e1c6894283a9662d2c5d095c906e618dc6898327273e0e1c158828297e34a546324be981320ea469c4ad19f3631ca273c4e714390eb61d68ad097cf50f444d884d1a912a4eae48a9297bf265451f4bd197462e824e4c1af2885039e87894b301ce27225e1c0030ae903169fb9285023a01bc00f84c92192031431b4bbd802207aa568c6572ba905f60be956f112a42b487191d7239a025a0becad115ce467c31c817c976318e49974905920a28ea5d7cb2716952ea62a6926a974f31e46b58cf513c12e8e6b38187031639e25d0cf27233605ac6b14b0b9a262c2c6968d4a97332b9c57d919f15852e56210812d03c52e2e532851f149d2e0e01c873696fb1cdc2ba4b75a2c22d8a558d36315612d7e5488547151d2a4e4f0954315252d765438574968f139c5124b41a93a280259cc54d0a962972596c6590cca298a13bc277238d2c9eaa183710c6d2a4e61a8371826a0dc409b482387ce208a105ca9304150bb6a4c82ec96370bd49924b0b830e34822e8c0cf168d0e8626083a0887f10fc6a043a187421742583c3e3160d27362a489cc904710ac06d9559104612723cdc79b0e852c0e07a840112852b060cd8612954753841964a8790661cda534c53f29bd281609481bc93cb006c030811893b304fc9474203a7ba372410149d58cda244a2dac5b50be9265e30989e08d172aec0ae8ae084f309e47bc408b8d161a4c045496782de385a121c0210032007c121896692f71914336961501de5302183caed060d256e57e8afb07aa2b72489c6ad280e1aaa150c2a11a0e05cc70f489199fa30da440d00711011a0e038807529850c1e6c28f8302d63d0a13eca8b02ba2a6213ad45f0dc5099e3419082834b084c59c4129868604a40d2888884c343b49bf928500ee0b920facf5f1e4605ac6ae412983ea)))) (q (q (ReplayFast.packedGroup 6 0x34dc74c87f906360e2c1298d30847731d431786570b9e0746a36868482b7031457f802d0abe32a48fc40c5805a14d406284a3095a056c13081d1049608ec1228a4e84973234125825d001e272c7a38a168507115c094426182b600b406284ad03a214d415c84ad0946123c5338a5b0c72460444e889b102a21343158fd114f20e9c00786e1000e25220e8c15b005a0314256855f0982115c130837082b700b406284ad0946157c29a815b04620744266851b0a8e0a0c528451b8506293a266d0950506146452841d194e2305c52d415b805a031425684a30abe14d40e884cd02b629c453385190a924252266c9f9140627dc1e6c5190a8e42520fbc9e118fe16b20e8c02d018a12b425184b50abe074426683430e4e146c0fb89611e8e31fc1e6451b8abe1bc4363815114d11336393902303ee13ec48a863503e907de08785470d15074601680c5095a157c29a87270e3904c69fb8370818b14fc062802d0abe14d4098851b04c20d2c37d8895215a226c426889d102a1ba424781f703a2296c5338a3d1fa21b8c26d84cd1922515228dc34b0df6225485684c1091e07dc0e88707191a1b6c28841f786961bec44a90ad0982123ca40870722b607da22bc0070982256429990bd0c36189430f84750d9214c42874131826214d4b2a851a83ef05740f0c09723ad04c6016855f02622f4c00780111e8e025c80286f082630314016855f0a6a42ec09882610686247a098d43d113a217c316848f03ee178c60c868903c204c422b41e192be07820fbc4c103ee0e1467185e124e614ca0fbd43d113a217c42d862d091e144436d8c190e6e3f140d78f471f022cec0fb8b528e6f2b5437e8af886e3278429980ef2cfd04c637e8bbc818b14fc016855f0a6a04c41a580c506e21bec44a90ad0e6e295c53689ff2316448c7b68519144e298c53a903f0f4a106c3f083748e6f0d2c6554371818a04c4016848f0a6a296c5388a83140612ec47a8a2b0f4a181452640c582620d2c29a80c519564b0453640c594e24ce406241318a6a08c41b887372caa04c239bc231005a157c393ca9308391c8629992730c6d0dc6118853506e21c7656a91811136213427c86e286e300b4118855f0a6a06bc37a8f811ef222843fc938309de3a841b889968e0f296c54186fd14fd1bc67c08d8302d63d02121d4b304851b26a59887e8d6b52cc4bd46a9a9661d0218cd4b306310d76a59835c8d4352cc6c74699a9661a6234dd4b319291a4ea5996148d2352cc63d467fa9664a7a0e3d4b3038d0936a59824c866752cc1994675a9661c9a32fd4b30f850a1ea5982868c6b52cc5234627a96646a2310d4b30e8d1836a5991a48c0f52cca1745cba966508a2e0d4b3161d14f6a5994388a5352ccae5451fa96649f2288d4b310f911f6a59847c854752cc1514509a9665472191d4b306450c56a59831489cf52cca9444bfa9661a42241d4b30a1111cea599426888752cca12443ba9664daa1ffd4b327d10e0ea598898863f52cc8974311a966447a156d4b30c4d09562e796aa83c33d1cae240b9835e3e02016c53f0059022e1cc83c4805b0c7c045802d0a6a556c05c8bc303c22c4cb2a89e7049e25745ef8665176208ec2a68b4083c314d4016808b01722f0caad83a703c2093c12a8a6f14ca0c445e7425584aa22a4453882f0e8a42cc5e78a5084ab095458b8a5c84ab1f545e741e196260d2c37d8895215a074420d84830caa45520e8cb2d22a9065e5a38a7a818b0d2c37d40b9805a556c0458bc3017240ac9fc85750a1e1b6c0cb896121722e0c096961d04021084b1480c500560ffc0f08376832f0484aad83a70a6a065c52c8a0114fa15ec32f8717115622a440a87df269e28ec7a38a150c7a1cdc1278a650a9a102c156843b04aa07420cbc5350e6e4eb4b0e863f0dea225445090ad0ff2065a05ccbc3011600b41d38535017213ec1bc825d231622a4453882f0e8a1bd45e78a6e81732f0c045802d074e14d405c8a6f14022f3c2a584bf105502e60458bc30aea14d405c8736869718b431c8a56866b139c52b43278c3a1884352431f906615d20afc37516fd022e04585750e662d72045c02d2ab6022c09482310a1e04b4062d0b92c3a080430d86068117022c2ba80c500063014016955b018a022c29a83a70aea000c0af8ae90a1e0484815867f217a2bdc32f873722aa301c45488af0b9a1f7c42687f915e20cf431f81fb095219c4554415f979e20ac41890ad111a448c6958adf0836093c241867502bd022e29a8327063e04a411885e301162f0a18fc327005a556c2ba80c50a6a1cdc001824f0dea2254856831e864f00b4aad8575064e04a41188b832172143cb0e82010c7e2e52193d4b30aea00b419385292a2213ec39b8a1107110c9e29a857500061cdc37a889b112a228442690ad0ff2479c0cbc5cb22a905f6b2083b8826305f457d40c5a96600b429a818116fa15d4b0e863f04020ecc039807700f2065cb2080c506961b24aa180a5185a18dc00f8533098204c20cbc201015614f41bb8197064e0c6c3644201804600a420f892a823b0474942802700ee0eca016cb5d005a1ccc2ba40a98d6a20e2016cb5d0a6a00b410084c10aea000c05483351626257c85c90c92cfa455430d861f2b410cd600190b90c36187c447423ba3022254856918b162e25744af8a1e8153) (q (ReplayFast.packedGroup 6 0xb1e1638337048e065c61086470b81130e0cb8c2105ea50cc60f8cdd0c825a8219bca51032e30842a08bdb017a2b2c0cb8c212566306c19b8bb325f21fa4b4b898a866f0a5c61181971842001c99f96991652330460f42c794a20cdc60f8b77058e0b3414b8c230cce04a422bd0cf15950b1e60f8b77032e308499f8b29058e294414b82e91fa625541b480bd070d0cde5bb819718420cdcb4a8bb2866f065c610833717b6115c5948641246a1724626928b1835115e14b8c23032e308499f950717650cde19b8dc516510cde14b888718450a5e0cb89bf1841065e19b84c31846115c1bd8b7713962ca47a381970986308c2668c1f0e6657e20cbc4cd183e130c611873308ae0dec5bb89cb1652191414b8acb06ce2ecc1a18a51032e0bd43df9589021a586222bc4c31846133460f8733052e2b2c336845720060d0c9c6831d0c6a443c8a98a50899b294414b8acb03da4502261ca5123920a5cac48aca861f1ba417a84c3227e1bd4300860322aa22a43e9887b09a60c3a261c89b112a22843ef90ad0ff24d3c8eb818b071d11c6a89838d0c0230aa14bc6ef052e08c452843cd802a15ba19bc01117b50a5e1e6837d0f42307414b9403232e2ddcb1a8c1e852f0cdc14b803917b50cde528872f183e04a419b8bdb06fa161496e836908c2466219bc731052f308419b8b770cf60dfc14b433798420be481b89572b76271c3ee8c1f1836307419b85e921b10a5e9d982f9206e2ca43ee87f3047a0a5c19b4457830229440d78f612c4a3fba129d2df04a6032a1e6c0bd14a10f062b1855b00290e2e38a851286e31db43dd436d96be152c2a68b32867b04a442980bc86770cec2e685d917390cee40b8b96866b035423383c08657005428b853509c50c4659a89d485ef413c7b5818b1da10b6610b8f988573191418841ef9e1207bc55142b18c7e350c35242838e6608ea12ac25516e1098617b89e284bb292412ad63503d5094e04882ac8477128c2ba41f78b92173c2ce41db82ba28fa00ac5410029065e33686b52c2105d628c8bda8263004455c4123a6c64da49a940998a9a076a00ac535005a157c04c92d50246500c09881752932128c25680bd032e005453e825d14dd00560fb8a43002a29420fbccbf03d6290451f8c310655065e5148a21197e286a0bac02d0132048c098855f28064b5429a823b04a605d48d886550362056c0cb81f7138e29220bac17502b609544d981f7032d0956536825514f5097653289af1495095653189af1491094e0168099024604c405e86bf025108eea01848f093e4524181817502b60cd447a81f994da32fc524415b94fa58d454041318abe2faa091c099005a02e40ad8123293204c450089f3197e27e2098c55f232e0e0425192d5096652641ec8535026207e4a4788d703e907e631b92730a7a0dd4125412382b602e40168123013107de16685cf22c5048e29a855f03ee3ddcb07812283ef4b54247841d140227f44ff86f50cae18b426141f5802229020d8c011143505d65148a2717ce28920adc0b9005a157c04c92d50a6a0d348b88a1b02ea12d425994990cda3d2425184ad07b218d435c914d02b6523c09a813700ea009400f8209125610fc0d889fd13f227dc28c87cc836306c453581fb24f106c60d885c9204615245c541b1ac8a408c2a481b082b718dc50089fd13f227dc1df836d1ee2272c0ad8eda82eb02e404c802d0abe45c41a68a1b25aa123c29a8175083a3ddcb3781228363297c532824914c1048e091813482eb28044fe89ff0cae1f220afc011148504c653782d91485048e29f839c817300b42af809925aa14d4091853f2cde08041ed80b902ea12d43368f49232e18d436183810a661894939815f0e42043c12581b10261057e3098135026e057c03a802505ba081c15d41758abe14fc29a839d2cde4b5435881350d861c840878b99048a467c11d40b984024b54b3783db22e202e425a866d0c6a07dc0fa413182ea04c45a540b9a29a59bc96a848f073a04d431b81f9017214649ff90948497303432987d6848b0044562423b97ce07aa0fccafb155258d457b41b186e60ac41ba415ba99a3cc205ccacb01722b9a098c4ef09da1b046a94123805a157c7bb8098818b146485381ea81731bf45724099805a157c062809901722a140988a650cca236c46f81811626048c49f87a522aa186c30f8421145253a45bd827511521b2467c81a324d21f7c09081f9067904c605c80c5150a00b4251841b15021964091d0b903aa29ba05cc099046200b42af828281330314016855f091e02645428a010a7e296405c8a650a9a102c7c08471036202c426a8f4081732804542848f09462a045d595ff22b629bc45584bd10be095453e4099818a00b42478535013202e429f90bb02462b4c56f8665180a455445588a9102a1f4c9b18ab71e8e438454b4123817200b42af853f098204c439040b981320314016855f0a7e048c05c8ae9079a2b7a05ccba90171048e2af848f0a6a128c20d823b15a62ba457d84bb0a321964317812302b62bc43f094db15522fd4344423b8172152c6108c5d0c5e456ca148cc11156314c5a1885f0fc22e4c5c8415ba00a182454b4099818a00b40ad8aff035e14fc61b848f0a6a0cec007800705fe42f4639823b09463d1c627900516b2102c31e91650132204440c8c7d1a6a) (ReplayFast.packedGroup 6 0x986245854e836b03fc0b1417d82fe146a086c14507e25632081c5070a02139a04ec0d119fe117a04dc0e90b0101fe04d816700fe3acc04d809d1fca02d60a680490266009413f409d80fe3acc04e8e472936026c0b340a18806270204ec09b09b23f9a04dc09b1fca15742ac8fe300fe3acc9fb8e47013a375c2148f5101be16740a081b70f3248642ac8fe30aba3d4403f8eb300920804179853f084e29ca04ecf511fd63c4c0a081691299026e03f8eb30092145c00a85611fd6026c27484ed1fbe526c03f8eb31e263f8c1f68feb0292145c7238031028602746a880eb0a12527c6eb843308d2064c9d287690ea608345a685c4813b00c403f8eb31e263fac7f1814910d605bc04e81810376066ca4f8dd708d24e94aa787691fb21d4c1068b4c813b01fc9b88eb28137027403f8eb30092145c00a85610142026c7898d511fc60fb47f5807f1d66052428b8e470286171426780b51bae03940cd81bc816b03f40408469032627ac2e8954b069e108c21284310ed21d9caad87fb0eea1e247ef8ead02c209841e340a19e2601fc75980490a2e00542b08fe307da3fac284949f1bae10cc23480850326208405a87690ede20a43f7849b0aae18bc32c809b1c8e00c40a187530bca569a04ec07f1d66012428b80150ac23f8c1f68feb013a14246eb84691e26064c41084232ada007ca0b817d1f810276175809b80fe4fdc759407f824204347a884010b3a01fc7f185591fd63f942778015008e115c0d188f080ff026c03f810d0802279400a409b8136375c03f810d1ea2054c7f58f1308d24ee427484f5294a3f7a04dc07f021a3d4406f859d0802011c04d95170886550c071801526fe11440a98f471fb23fac789809d017a1d7404f820d12d63f7a04ec10d0802026c03f954308a23f6401a8047002a4dfc0039509063e03e40a980e31ea204f42ce84e90a46140c09395311fbe1e041068696813704346a889b5021a3d4406f813d0b3a06dc3cc92190136556404e8fd90846556c7ef8feb013e3c4a04dc0811e2501fe0868f5101be100429a813d0b3a32dc6598e4701f606d46a8890d036e1e5c3cc879d0eca1dec90c87730ffe2034a62869d09760bd443c87570eb221bc415807f1bae011c00a851709be0f9c215875d2ab202843cf849d001a18c42ee87ea80ff040c3dd954b00fe109421890e7013506d6723810d1ea2037c20085350b3a32dc65981b51fca3fac78994cb168a05a43cb9553013e1d942798fdf05ea0fdc3ab882b09be1d741068fc102b22ff419841b5821a123c28b8574821b10dc7f18f1301fe04342ae8feb1fca0644277803b0efa1e0490c87890ed609ec72385c5036a3544abb84510112556c65d41b581fe21ac040816f29de05840da8251069a0c241b78fd284f704342ae8fe51fd613bc78980ff032200ec3c0876b086e3f8c0a789e504f63544435829b01ca0cc64b78dd685370fb409f804109de00ec3bd9413041a1e04406829b08563f645a691c51fbe3fb423285d7160d0a6e106952f093a3f7c2f289191fd909ee086855d1fca3c4c07f8feb09de10dc7f18191029e4a14003843b282e007c01d8781101620343be87ff0f061e9c075956d2aee0a6c2118fd925e209448d380bb1bae3f7c4bc85b51fda3f0413d83211f19043621b856d021a391c0a78fe71e2603fc21b8fe31fd606443048d5101d610fc7ef83f712d60cc42c984e929490cc60758fe308c611a46eb80892a86110ca8b94dd033e08f4198913321ca114a2c9c19101fe154441f88410efe20343b5812700b20144a8f84971bae108caa1443f832203fc1f0846509ea154441f88410efe203419a81271bae01449e59542821b3c4c21b8fe31fd606440868fdf08ca13d421f410d9fce3c4c26c8fe51fd606440ab810d1b8205c4a5392b3294a13a443b81b50efa0c243c48165069a0dcc7e9447ba566529a21fd39510ed10de2b385611fca3f9c21b84d71fb110de2b0843f0a5d10067a8859d0ae215cc78980ff1ea217047f38feb0802354446e80811b6110066748f510b823c4c2008feb086e128c23d809f0a363f7a23dcf5101a2550c6eb4437886e118c2c9809f0b4a3f7c23d8dd68b2703fc09e80d11bae164c7ef84f5198a003402a460990d605cc040842f278a02722f1c173010227a22e0cfe702da3c4a2cecfeb030e3c4a0bec15501d6391c78981711fce15740de81290b8a55d4228802302fa02aa2c2c22d1231160e2c18de5202e119c80745838b0637742328dde8b0711a46a2456f896a5302298ca8514de29944848a7c805b00b42bb451ba3f614b2289c1290ac6157428780bd0f821c3411842978f820a5a26ac67d0cee44ca239c473226113368a48009055f00542b84277855e1aa413b44c38b060e3a22bc04924cd04de2398136867b4c9c4574337965e32fc58c42c78e62500a14bc33d0461065e52882971846065c61082c70e6a307c19b8acb078306bc857915a866f065c61082c70e6a307c14b8c23132204a405e83692c4e2ddcaef8c1b07821dc2163c197184215040cb8c21066e2ecc99f8b2914a2001c14b8c23058e3044332870f2d320da460f811505a6115a19bca5106120b1c6088297184604a4565899d25e90b1e19b82971846065c61082c717661cb499f8c1f2b7a2ca2163c337032e30841638c1b09862ca4327836b0f65))) (q (ReplayFast.packedGroup 6 0x17c031806511fe4504316889d10be2e4c47382c72b16240217cc235038623dc0d5805f0032441447282d308910b460238049034608d40e188f70356017c00c80631e8e441447282f105a6116c2af807e859f34740c78cf6846b01240c0806100be011c0de8636838708d4030805f038654d416741c3846a070c1a086ef0356018402f804d009206f42b4850f04610b3e11a81c306821bbc0d5806100be0134024806300ca0b3c2b384a30a1e08c44788901087a0cda167c23503860d0437781ab009a011c92880d911de08c41a28166846b070c030805f00c6019411d823506aa240211ac23b008e012431b8341046a0b2e29d81aa846b0d040268047046a239437b8895215a4554332925111dd08d61a082d1296e239a0e1c8470356013402394990e6649448cb837f03860b3c163804d0096011c0248637046a0be447982cb11cd0b3e0e181ab2932013402392510e66465c1bf83410dde012431b82ce838706aca4c804d008e4944399919703860dfe1be811486830dfc20883410356018402f804d008e06f405e925129320e4c4d844118682018402f804d008e0dfc0de925113620e4c1be83958e66465a1c9c05f035601840de804d008e0124118850f0ace15a406c437f8682011c0248355034623fa1aac047009218da1a0c1ab06aa017c03081bd0c820dfc39a834113ca188c22c437f803206ac02f8543014a0d5403081bd13ca36821aac541035604a40039698868b06ac02680490a250d062a090d2867319642224235808e012411a4337809a012484a8a5520f50bf6770818f1c010be60238049034618dc47742ed920e249c162894e85a308f416e867124dd0b1e1bd82c6859f23fc4788cbf11d50b2e0fd9254858f0b044d48606850724a48344259859a2502121c5cf137508fe026804700923b5c2348d9a846b068c31b88f08357018402f81ab11c208d40de823f04860964398847884b306ac44488e0847f08fc11a805f00c206f412c837f06f211e212cc235035623840d882590ac61cd4398877111b2238caef88cc84b306ac8da88e0848708fc0d588e106fa0de41b588e30362221c45b423f80c2017c12c823f037a090c23c4259808e0124b018925116908fe11f8db91169090e0d588e1108e1cc416388d3232e06c4b1a88d8847f0604030805f008e012403181bd047e0d046c9423f835623842a08748835708fc46c81ab2b16238a11fc04d008e494446381ab11c608d43329155035a42ba11ac2350477011c02481a2846b011c02488b50c6e070e030805f037906ae02f8061038606f445a81ab11b21ccc02380491869070e0d588d90e66465c1be8011118106ae42388d3035658d40d841ab908e234c2e78c15116e195c02580470cf65a3416186868187030c4ef41a7979234f40c581831e3d031617495c500fd03068a48303137e00e4a018679018245240ad81b10c8a426434981a7018a271c0fd8a3f14960b2416182591f4d031653580c514f9069ea5e92fb27f608ea0adc4870182104433c823f0c8a090c49541218bd223e2060c1210e66048406092d502b50486060801d0cf21514938873108f622e2060c121058e0302090d0bb0606069c09081c3007229220d3c2ed0181048606082ed02421b5c1a68235038651344e74121818208d40e194af0b624d52060c0c129320072060c283046a030465f82c9032d030611a82830182048496a944d161a0d545a841218e660072060c283046a0dfc06081a7035a0be41c987f50fbe0ce409081aa834f03040d342c9871a46548594283803a5264164801d007208d41818a09218e226c450884d0ff21b8c1ca8517035a0a0a164c01d00722f8c592873300724b54a0181eb16e2198c3dc8a4a846b08d417e87332a7508d61a2803906fe109416782d1066e32fc27481811602242c48790b305960b2411a42d1859e00e417e801129322c72167c42506fe00e417e863b058a0b3c16891eb0fda228489f42d1a9322da2167c2d1059e0b14212837f007206042748cbf126a24c486382359136228442687f90dc61b84261838f07e208d2212c37f068a00e421282c5105910961a2803900222c921a2c2ed05fb070c33c83450e56500c1be82fc868b1cc400e42fd903e0b140088b2285330b14509422b898e2e3a0fcc2cd0361070e340801d03861cc414241c38d02150400e415b9d2a104433c929b0e5647f48a4822b270a1a846e940ad817a06c200ed0bb003a00e418181f90e99007600e86790386056c0568715053102b616680ac8533000c8a48303036108d6181958c815b18b489f82350cba1bb444e88950f8e217c8718299172617dc056848f1f9d056e85d830302b620cca0181b082b742ec18188bf02b5095600389470da108fe328823f0559070e01c82550c5a1ba433c88bf03d60bf41bf81c285fb00e445f871500064524181825d0361095601c82fd117e095217ec039187e0c0c52542bda282066444d41c38386216443880c1068a0bf411782bc868b15ec32b85cf0386215c42c834510e210247ca43db809a08041ed44038c5e1b84a358b628803106c529866f0c4e491a1e3c45105a90e7e78a81911d690d3e7af8f23030e408a198cecb03063d9218cc4730a0e4c12179c24706b90bae2cd839f0631040e0b6955282030404081813285370f84ac6421b8642086a13dd4212749) (q (ReplayFast.packedGroup 6 0x1b6417d8b6f25aa07ac182943d0a6a585a182c2fb16de173c32d889d1136216c42684c123ed0beea348b6529322dcc85d91b31c85082e26090a90362082c09442e3ac36003c171961b1b4a04a41e082f982ba2ab2171c2e3000e1b3c1b582410c9e4d248ad88a90fa60f04094936315650bb634082cd06750b8e1b59476802f19ac259801685c34b7446842dfa2861b9a12bc4c102ce14cc2ac8c8083a72a0c37f8a78817f02fc4ff81d314020b8444a90ad05be456c50140bf85be280c05f81b103a628045eb82e0817f074c50082e1112a42b416f8a0305f60be417689fd05c627b40e98a0105c22254871889d2456106c4cd80bf23d627cc33a860d009627d431f83050f1e095c4fd42f983a628041708895215a0b7c50184a305f50bb60e98a0105c2225485682df0e2e280a171c1d314020b8444a90ad05be280c8c5915522b606c433289ff0a7a106c4fb41d38a820bb417182f913fe1cd4b4c92b30d7227b44f889fb03a648fc2e48ce5246242842d742f985be280c17695bd13d90bb616f8a030a820be44ff82ed0ee256fc4fd42ed85be280c17182ed13e10be62a0864f05c627c416f8a030e6a1c44176c36b2a0e27ca171c2e32c3627b2171c00728a20b8c4fa82df140627fc169835313e60bb41b4859521f60bbe2af85630ab60b1a176c9ff05be280ca2789fa85c70b7ca3a889285c30b8485989f485c30b8492c89fa85c3450489f89ff0c0212b416f8a03116222cc13a91c9071e45541c6814501ba22a4161884d200e1b844fe85d50bae563216fc83304a90b46166807e84ab0b4412a89fe85a319b416891b113f10b466fc85190cda26fc50086e3110a1d1486390b313da14a44fa42558e2a000c4df8a011bf245c4ac981b08033006412a42af80320aba016c01900590b2e00c84cc858f00641e642c180321932158c01905610aee00c832a8173006405c401580320052100c01904010ade00c832e8567006458141d78032075a14bc01906490a0e00c895e82230064088427f8032598213cc01905bd09b600c82e084b300642ef424d80324212125c019049907a600c81e884870064ab4423f80321e4211dc01920f108d600c82b28417006443640af803202ba0f7c01909f5078e00c827e838700644b041b38032078a0d5c01912b1048600c8952822b00644a140c380325452051c019127d01ee00c893a80d7006449c406580324712031c019126d018600c887280bf0064499404d803224b2025c0191255012600c9126805700640154047803201ea00dc733008e105400d4047808e19b4452404780320bfc896866d0c8650647a3836304163c240f7862529c20484196822305ce12ac51191bf0d49006e3368643055a0d6c8cb40198096011c39880470036006411a81c300c2017c05188f700124ada023c049035608d400d88f10252011c0268019090a268c0e189bb0096017c031811506d2589c1778259122d01260258047009a0064242801b046a06ac024806511de01ac09440a3835604a40258047009a0064242801b0e1a0452032c065035604a40258047009a0064242801b009201ae08a806b06d2092a032c047009a0064242801b046a018402f806300ca240421e8019009a011c035851908fd01ae00d89dc8097011c0268019090a006c11a81ab00c2017c031806500d6012c11888f111de23fc48082cb2246229c3a2943c809706ac00d8235008e013400c84850386018402f806300ca211c06180a311e226dc094811506fe0b1c5ab824325ba0bbc0258d3a8187211c0d5801b046a01ac023804d0032121447789a7022a0b1cb1a893c814701ac00d8009108e08d400c804d008e028c47f88f305960efc06181b320da124c29f88ec836700640268047047e13bc14140a38356006c023804d0032121401c811480d7011c0268019090a070c0d5823511ee006c0d9404b83860bb200dc04d0092143c11a801b009623bc00c81ab009a011ca3480d911da156c29c80c280970064171401b88ae08ec2ae81668033006c00c81c300be01940bf899f096d006e2a080198036006411a81c300be013402380650096239c160827921d251a425b404b803608d413688ff05960184031805f00ca240402585c311d9012e00d823511fe0b2c13680190096011c29f946900d60b0c11a806100c6017c032801b1202028c32c88ff0c5a123c344833910de10f43a2849f216623b213cc23500c2018c02f8065003609b448080a311fe18b400c848f009a012c02382c1056e43a4161843d067109b611a801b11fe028c2478235108e23cc32b862d0b9e445489f40a3838608d447b801b93de00660d5806100be013402480190ace15842b5850f052e06f200cc2350356013400c80470092006ca8d855f0ab2068c28788f104f20cdc95584ef06b1006e4f281ab0032116417c80a305a2006c1ba826d046a070c0258047068208ec15d88f711fe36f4473434184760e1200dc04700920d140d1806100360d5408c834086ab08d40e188f70356017c00c806327d6441417888e505a6116a1a2c2d10356018400d811b02520be41b7864f0682116413691170d910d0617c81ab0032546c38289e085f306ac48d845d089a538a168c0470092068c24781c300c2017c00d806305a2046c1a082f9068a0bc217cc2f9068b4e042af88c8868308d40e188f700c2) (ReplayFast.packedGroup 6 0xfec02b826b199a0e6c09a812b008e03a4642803f0e9e043419787a3039104d602b949b261a323c6428339007e5632021c341193e0af465681d30086328c09a8ccd03e209ac10a8cb9194207142cc8591038d07c62bd80310066097c10f8c8f194216dc01482eb03e109ae02280dd00ae15f42bd8743100e0f142768cd6843f00cc0178ca1169e320a09ac39b0b66504409a40438422010a0e9c181057a32b41a08c9f01ba015c02d83e3199a0e6c2d99411026a328c09787ab0f521e8c3cb81b7067207260948cb903a6323a09ad4a30b72072423a82ac825f15fc2bd813480eb0af46568341193e01d40978cd9045a32e209ac1fd052202ca097c20d07e2010c651821f1971010e0c080dd00ae010c059cc8503423322021c0430afe15ec14881fd0f521eb43a18769000202ca03ac20d00ea01c41a08c9f07f60af4656857f0afa04bc09a8613193a007c07c84e9191e00c465c824d1246336465183f1008609ac4288c85010a1ce21a0c3fb057a32b402b857f0afa05244a580f3041a327402c937125e6184c274801f01f2323c0188cb9049a248c66c8ca307e2010c1358c8501a60214858426b8afe103c1358ccc867f323c3668cc8865f145c197433ba7ee323a19cc16919390cde6478cd1065f136400a8cd2830b061405f42f18afe15f4099813501f2060439c95aa857b3dec65c400b8f4648642bc89812ab6320c211800a84b71414666804500ae05141f2880e828b15f42bd84e90a0a33341f283c4827b159c667405780ae327c09e8c930282323c65c814519a204e4080405780ae32e20ecc46b04f5015e02b8c8f068604ec649814319a2001c18c8059833a332202bc0590afa15ec02b880903b2324ca4d90ed09d2001c18b83c5090633320ecc13f19a215a466d405780ae1e8ca5d81d38afe15e4184832103b232820cccbb905e1057680081951bb5044e08981930322365a089cdab032a39ea065ce071306032a056c15d015a074c5428199066e18bc0898a7704b656f450a425b950a456c32d88ab1152217c3ef884d0d0a172498d8a3b0d0a173c53e85c90d121b8c1668519036229bc19f923683a7310c05686810332196c19b862f0846074c9ac90b3113a20547e883a71f8a285c978800e847315342a48a70815318540928549077e02a2056c15d066e21a429a82ef25aa08e453e88f5036248941bd8011015908e60cc815d0472173c32d862f16c6165c4388a6f10b2213436c84c1086908e619b88690a6a1bf20fac62f16ea42ca0e8c39d0f6105764df815d03320cdc2a0832f057a1dc40fa82392b7a456c4b181d08473102c317852b2b7a456c455881510be10e412d8239012a098c16187e2865f0af432d85350ee207d4197852b2b7a456c45595c31192098a197c53503ea1dc432d95bd22b625140e841f58ee207d44d095bd2852098a0fac00703e90af600190fb065d05764df815d03320cdc36782bd065f044c53c42bd8d9e001cade915b03ea22ac295885f06d6096c13141f5a852541c51a415d8a8206640fa815d00061c2c959864f1e1a044c13141f5833207d400192b3057a455c438884d2b5226fc53c42bda566044c0e841f5ab7a456c45588a910be096c0e8864703ea28241b4859f140d07d6323961b0602167c51641d1948a0c0413141998332299c197819903a22994533961b067228c20ccc1d114ca0cdc31781f5057a3d1c518833b06f606c45c9963510e20664530433b8e2a000c7e142bd83a229940fa82bd066e28344c78871109a56a452f86470e2a000c8e7833a857b19645338d030dae19740d8933503e90746317958b14ce0744307865d1a0606c436b93352b8229020e8c1d10bb20af452f41d1866e18bc0e842bd866e3f14506958b14ce17242e7931b14c20af4518433786820d140018493113a0d6452e834514ce12ec19b92d514c2217c1ad91710c0a02b21adc9d703610d6624983450716299a1aac2ef02cd0d4e0ce8984868b31041a0d0b3066f124c19b8a64867728c450694332516297a19bc493137e299c19d833714610cee24989bf14ce0ce62a095bd22b6541c506964b148216ec52f4337ac360cbeade8a0c865b19e4372432b8ac20052016d37f29a600b2182d5172ace068a17dcf092c090b8e14e8c6b258d082e38a8003015b500c10580ad09d226fc1718c0b00120abc562812509d24dc4b128ec285c72b1409284e905c64dc47a486c32c4a3afc2a48bef2196157475d42e3958a13a4157930505c606bc52542e3824a13a46da8e8e8417305c056c0ad245226fc5fc40ada45202b41948a42815b48a4a018abd11421fe4ac48a4281331724aa440838132001c04181b1017a2a6c0568b71137e586c2a0969916e62c046608b6e815b020c0d892ed16d1026604c8b7316b6020c5b489bf16e21ba425d800322124b5444181eb0af6515204cc08316d24b340568a9a81070bec5b88083137e2dca041c30501061c5417d8b710e6a1504b4c92b30d722daca34820b16ca192454d838707522c82041c099060a2dbc17d8b7107622dbc0f585cf10be1c540418b010362100c1718b6481331b6c19588ab060a2dbc17d8b710a8251a410590a916ca2a6c30f809886570c1417d8b7125ea2a6c2a0820a860b0c145b3432583360b1a182c2fb25322dc217dc30505f6562c5b7430596e61b646178b670006))))) (q (q (q (ReplayFast.packedGroup 6 0x38c04480e1020b05b4076d57519a5038602e8c9f0026324c0c181b4811705ac0b1405d8052332c0008cd107fa333c0098c930082015c2bf857d02ae327407f805d190600bc06d80810e761ce43ad80e1190a0394023820d01161d3c64783e12afe1c6466640e18026324c07f818f00e9022e2be857f0026324c64e80ff00ba320c017804101021cec66780db0052332c0008cd107fa015c038820d0e9e03b41f78cd880bb000466881570052332c1fe80eb04860174647811f03ca0414143824d288101760148ccb000233442ae8cd307fa090c64e808b02e200a4665800119a20ff466780131926015c66b819110ee01741a88785199a32143f7839b294e1544231954729ba44cc27f850309aa17ac0ff85148117055c0148ccb07fa563a02ec57d0af625fa000c0010026324c64e819119ad00060098c93000203fc64e4001999e017464f812b191e053c1f680291996004c649804100ae022c64280e5016600ec07087810ef60004405803d193a33340408b4d294e320c106811f2ad6041411a8cac81c3053c0148ccb0026324c020857f0afa00ec3be87810e76202c019802f007a32840708c828117333c02e8c9f0256323c0a783ed0052332c0098c93011601d4019802f1942320c07580b300761e0419a80e183ca0fcc66640b380260384649407581aa00a466580131926010402b857f0afa1cec03a877d08c6119c0938ccd09d24b0a045c085193901d62bf857d135501760d68517058d00f62be857b09e20f12014c57d0af200f40148cd107d2136c1d58c8f0846135c669805d199e10ac64182d5002901760148cd109ae016e1958cd280b309942458114805300a464784dd19a6156c66d4029807a015c2be857902a600a466c83eb0756108c02c8c9f1972010c667842b01be320c08c937f050e1394012801f06120c8412880a51b86328410780710db6081c65140598af215f401e802919b20fac1d5842305aa320c215813c8053016402d8ccd0af215f401e80290756108c0a98013192610ac64182d5193e3274aa18183190a22f4ab8405b82a64f7c143402980b60f9c1ef8ccf199a00a403a8c9e8053004c649812f005232144e98cb88053054c03d8cad080a03b42bf857b01de320c0148ca305220dc40fe40298b7200a4253830a8053553401494a2807b004c64987fd100a1d943bc803d193e01741ee83e907ce0fac1ef8cd1199e3364666808b195a02cc64780ed01d203bc6428c8303121eecaa5828b0522118c2de8ca281db08ec65c40b38026324c19c869d061256b465c408b80ba0fac66c83e7199e0fa4668807b02a6323c26e855919a5017601e8c9f016633440e3814b191e00d440280b319a2004c649804100ae01740458cad0422086410a8cb919463364650892106425352045c0131926010402b8805006a017410680b319a2052c64781530ffe07a4667808b190a27142028cd91c7a085c6518ca1054e4f72045c0b319a2052c6478153007a327c400875f0ffa201c01a81c9199a022c0768c8305ae32720e4c57d0af6074a0a5c03d193e02cc66887ff0f3207240a541d388ce0f0a0e4c03d193e071e06e80df195a333c1598cb88297004c64994cb1939051610c8cb92ae6336209ac013192604be0c18c9c81671ff401e8c9f0166327208ac4f1125d03862778cd681671dec0098c93108a335a01ec035007a3272045c8050026324c020805707ee25ac106805d01c232b408a8cb880eb0f9c1f58ccf19b2075c65c403d8ffa004c64980410afe15f407f8739010a02046428c830886067c6644013807a0cfc01e80131996136c66884dd0aba334a01ecc9d0026332c03a8cd1007a136c647403d807a02cca4d84e919ae004c665807519a20fa401e8181193e15f406890ed000e07646668483062e32e203accd700ea327464f949b191e05a401e81810026332c02b808b199a0704231809d0165022e02b857d0af60f7c26e8cd30ab2333c7b7846529e61e5a03ac03d0302004c665857b09d2141466b8ccd07be022c3fd883f0aa233342328059999e010e2b28cda807b01d464f40138086016497993710292184c0098cd919721314a9b803d062a1b6c8df4013808601649b88613191e00c415e8cad0026333c070821904b63344095c4d919a6158c66d4059993a010c3098c8f193e01643bb88bb06120d0c65c40598086004c667857d1016016498284e90a0a335ca5c8ccc80b3010c30983368087335c64e8013199e010c66883ed03020164666812b033632142348719104104ae0098043058d01660098ccf008633441f68181057a32b4070857d08ca13b413d83251909010e64e833b00860214059404381fa016464f8169006206040098ccf00ae15fc2be8f6f0f2e1ce402294a91999004e0218cd10026159c64f4013802601d63098c9d19ae323c0c38339017d004e19d818100ea333402282bd195a03740218cd1029a015c0188339036e1e5c40387a919ae004c09982f1004e32743e880811905004e0a6857d0af613a40a283c50792336402d846b025e32146518221002501d60218cd10a0a210a021c3fb068201d40958043026a052c65c4185830e02fa0a3c57d0af60f8c3cd4135993e184c6478339008e03a464e8185190904ae018802f191e320c0a380ef008d010e0218cd907e20af46568219030201d41a08c9f01ba) (ReplayFast.packedGroup 6 0x3b3409f876b007a00bc81c80f3029e010486d8fa90142411c1f8821926be53fc6348f99205e079c6b2402f807a00bc79480cd01ca37ac028805ba07e0114766818f01fe41146d68469120600ea028c03d005e03ac6b280e51bd63ca40228ecd208a11a49c9855d208500be01e802f0aba00bc32f852c805f01147668f2901fe010481f813f07da00bc0288d6528261dec8228dad032200ea028c02f007a01d481f80451d9a04fc79480ff078e40bc0288deb031e230c3c080539b5a00ea028c051007a01142219517033e4df46d680bd02bd00be03a903f007a053c106805300ca35941e3902f00fa108c02d9047123200bc81a405b80b63fe203ec2d500790196106803d029e01f4211842b205e04747fc806506420b64823407d80a640fc1f680451d9a3ca407f807d093a41146d688250322232a03ec053207e01147668f2901fe00f40a790451b5a064401d85e50f02411c4068ff90b0a54bc81a4075891e15b2028c051205e01d481f80451d9a13a401e8f2901fe41140c8803b0f02203426b90430ac240e403e82d50846469c6f58443033e40b203ec03d00ea40fc27480451d9a3ca407f9045032200ec09f8051205e0fa426b90430ac240e43bd814f00823594a09820d06923fe203ac287007a3ca4028902f09d201147668503208a40d42b38191073240e44ed84650ff620fc2a8405189d200f40228ecd00ea3ca407f8567207241140c8807d0a0640d42328551107e21043fd877f101a52e4093839700a2109c211952e80fb0a1c03ac0450a1e0e6c01e80751aca0f1c3e8856c80eb01144ba850f208a40fc274803d029e3b34aad8f29084603fc0c8803b0f02203403a90430ac240e419183ed01b6125c36d8c8a80eb06442f1405b8432085c1098fd31f323ea4138821a807b0abc0a980451d9a3d9c822818b008600f42748119050e009c07c8f290a0653140819553206a1e0482185ad10161564a969039205e119474d403da08a0abc7b3804302a601147668f67031604641438027003e03e4794805b206a027c27a803d0b5a5314821951b0f0254b481c880b017640ba02dc3f700ea1e4a02bd5731ff1011606f903f2952029c7b3804301be40fc071805b029a02cc02b9045206a011403e903907c2526c099808b1cbe3ca401381b70f3e00c404e87970f3a108cac68deb100e2034213820d093640bc1cc842b078635942e98bfd080a411a03ec0a71ece010c06f903f01c61564045807c81c7029c070cf6701c6411203ec05b0166029c7b381b70f2e1e1ca4d807c81bf029c06bc517055d010e06b80431ac902ce0538f6701be397c0a080b30aea141481a903909d2411402d80e101c7061c794405b814e016a070c3e100ae029c7b38f6f0f3e1e5c21188071d3655548178397084d037e05980a70aea141c14340b3814e0abc2ac8166811705340538f6702823fe40808e5e80af4fdc0538d6b00ae3d9c82281851e51015e0c080a71ece4fdc72f814108c635ac04580b3036e1e5c3c3805700fb397c79480fd014e35ac82184dd205e058c03e808129923592045c0a708c6411481c857508ca022a059c0dd01ae03447e98d651bd6550ca6e8441089e0a8a053c0a700ba3fe2053c19d2059022e0e0903480bb4e5c038910e80b74fdc6b540578ab20052024ce5f0ac21364821404381be037406890391fa637acaa195170ca21104134847d0546537201ec16d1e5100ce2b39038805340e46b280db02aa03c401490470b0a093411f9035205e40fc215802fa5a24112014c8032072359406d8061045200a47cc8033207e4d7c9cb8ecc805301841148029005e00f2014c8030ec240e46b280db00c20f7481a802907fa40bc2158399075616241128e5f2afe3ca2014d035045200a472f802f86424aea014d03f2072359406d802f028606940148fa8807b0fdc1f9946e80670f741fb83fd206a40bc1cc842b228d00a60e282a52059004e2b090428017112caa14001802633440058c8f0002136402d400b8016004e0218000801700040148ccb19a2004c641800b19a64f5c01394170029004e05980010052332c0098c930896260416a8ccd193e32741f182610079002e0058ca119720c84a5d400b8052332c00083fb001608546568cb901ea09fa005c0010026324c0058cd907e232e4019879d19b615ac64f88dd19ad00ce0198029199600041fd80131926010402b875512da033413f8cac801732e405980330052332c00083fb0026324c020805702a2075c11d807b193e0334656813502f2051c0db8ccd00161e62019c029199600040188c8f006632840178c8301de0fec0538049197100060148ccb0af6000466883fd00ba00c412f8c8f02a60a1c03ac6db0a4d017602e8c9f199e004c6498c9d01fe060c0458c85010a01d2045c05d193e004c6498c9d0306333c06f80291996015c3058611011601f40408c8301c60384082878901da040c7b784e90f2e1ed408a8ccd2586335c231855528e6059208acccf00ba327c02b8f6f0f2e201c06f80291996000466883fd0026324c020857d0af60f8414d83c3041a05142318bfd195a53740ac82ab1fdd03b601480ed1995041602e8c9f011601f40408c8301c603840098c930306333c02b87991edd038601481051995022e02e8c9f0026324c0c180ff0052332c020857f0afa1cfc3c6808b1906)) (q (ReplayFast.packedGroup 6 0x27e0a781711a160fb406089c308d2027a067c0c1029e055c06680cf0ad63602067c14f09b215ac68a40cd9af234340b880be818303040ab814f019a06446888d7f09b235ea066c0c10292053c0ab8cfb1a32136468d40c1829203042b18d1e8183064460440bba70a539415586450c41027e29c882080174a1404f81292c3e0a24061800b0f7d029e0c981911b4502860c78e06813f04a42b1961f0512030c005928512a1022e6d781951d09002e094800a81131c7c002407d9b860b1a03dd0bb28d2017203ac15d1d6d019e9ac8a8480cb123405f4061857615ca00bc01702fe005c0308a3d00ca1bbc20d853f05de28bc8598895215a456c8c58a39036214f41bb800480cb28ec2a0817f002f33a45178065147602b451c86410e6a1504b4c86b90d9e28d4033841f02ce018451e80ad147228c451985470976146415a8a37002e0f4c22385c9094a4a52033cce9145e019451d8541015a28e439a864121a501960328a3328d2018451e8a310cca228c8598a2e80cb28c40308dff14790186419806500c228e4a0192d5036258d451b406180ca0184519835728064b5451681b1146e03044d78a3080cb02fc0308a3306863ddc46b8a3080c3526451c8061015a51a45174061a2920bbc866405d94b202b4540405b8e661cf202cc7331149015e35993eb00b2016c50595bd00ae296a02dc05700b21c3c9f58369256632348ad95bd11562c2413140598e1e0da4003870b0c8229249f58a1304664acc53a85790d66295c4de8a832bce298c86584b918a9015e00389bd0e150156174807f00a706c40fc829880a303243378382809f1184115404d86060dfa024c0dd00fd01162ac832a8087060447d403d809a092a01ac23f00f615b2019c2a10f89009e05681da8027004cae995428027004c0138035025200f4019864a807b00d4013819f1e5500d60098c97006900ce18e8f1c804f004c013864b18fe0e44013c027002603940a78cb4804f41340098033000e00d4072814f007a4c4c5608ec9008203fc7ff83170642443c2b58569030202f481d84e90a1e04fc09394450f021dec69794172c464e84a70939d004e0edc1068fcd134a55ac4b68d74807b004c019831d1ffd00d600980330c960c741c8403380660d0c1c840338026053c0728a04805f03942c0401380262f12014c0e5033630ca009c459033e004a011c19d00b9004e22c80e5221e2542006c47d29b9002ea6a81bc800b003400280431ecd001600680051bd603540094005801a0334002903f0016397c011808909b2410caba946e804700346b280db002740e4002903f00160122006c005008a36b4019820d1ff2004c0178023104a001481f80451d9a002c72f80fb28de1364821800d00761e0400a81550ac2411481c80351bd603940148b4d0a2500d6002903f0016397c0228ecd0d2a469c38c9034805338a422190470052086403f400d808a00347664033802600bc002903f008a3b340058e5f01f604ec01880410e861dec01d800d801a4112017c005207e002c01740238026001481f800b004600be1f683f12072411c6b581d71ff1008e0228ecd0016397c002903f0062557426c820d20863fe497d80148027001481f80451d9a002c72f80fb0062337c00084cf002640d41f180230eea557408b82f51222515410b92388047001481f800b1cbe13648218825002a001481f800b1cbe136482180230ac240e2011cf29000a40fc009903507c6002ca3780451d9a397c07d904500b611940c88deb09362c1c2e790471c523fe2009c005207e002c72f801309b2410ca3780451d9a556c21184511aca411479480fb032255fc908803a802700140228dac800b0114766800b1cbe04ec66f8001000a3d9c0218013004600bc0db87970f321dec3b988770d3a13a425d82f528aa3fe43e79573061a085c823402f801600146b54023800a002c6b58013000a3d9c02180451d9a002c72f813b006201040db958d0f2e008c3bd903910ee15642749045208613d426e9035108640ba011c013000a3d9c02180451d9a002c72f813b07c20fbc1f39035208e40bc1cd8023036e1e5c3bd887709d2015a011c0050016019ca9683d680270384002c0451d9a4114002800d83223ca2002c55d0016261c00681570376002c72f855d2086137481783fd008e083482285672072011476680fb02763ca4002817d2069003600980be800b0f84662846509ea003402a8004802715740ab800b220e05ea005cf29008a3b3400581912089002e0228ecd01fe00f401790390016159c0228ecd00a640fa005c00b207e00f40178032801700f4017903900261df43c480231bd6002c26b902e8017011476680ff005e40e40058d65010200d4821817302c500d601790390ac200f2011c0451d9a03fc01e802f207203cc0a78085006a013c06780d31aca3f4c03d8051205e0fec22594c9008e4dcc341802326360ed2028c02f207200f40a7807b208e1df40228ecd00a23ea402c903507ea01847fc40598b560162028c03d005e40e4079814f008a3b340208d01043a0fd481a839900b21cec2d481bf040a0aa414f83ff066500d604280451d9a04fc3c0876b0efa03fc01e802f207203cc0a7804129fa0a2c0288fd300f6411c9af8f990446011c1fd83f5205e40d401a839900b2069439d85a91f5206fc1024051808a) (q (ReplayFast.packedGroup 6 0x384034810181be2ad2034c06901be2bba070c01714ea01a603481010f9d027e094809f110e06c407087d30b3e01a453a40e18fea22a41c6915505864544596400181ce0bbc429873505de1dc4ade86eb0686000407081051fea0bd408a8c630e2e511c454411585ea1bac35784d1109d04165e393891799038639a95bd0022041444380e0820b0004073824726f21cd4ade80e728ee0d0c00882ef020a145c04b8826820b1dc43758105176a309c08a86ae820b1dc408286db012e475c41388ab0a3248ac5e0848118a10416389861d0c321dc408284f71f7104567fa84cb1fe5041614e82e303fe171a081c59f11520782073c735002256f40738883020342b40f040e7a212009c5fb40e1836204a455380df835e42bc0f040cd94b6152c0cb40b385de01fa052c08d0c5a030437c889b109a1b8c01384f8811b596405f407b86ce001203cc02301d10176b0f82890bf900ae2068c74804f009c0228166804f0d5402e8023004e0b1c2b985170a6a150403c86d91e922bcc015407980f6017401382c728ba15cc2a080790a461304299825708aa09e46cf96a480f3148c26081c3219242e412b861b0c3e01e413685070a2101ee01385730a8214d4163851700ba008ca34802b069a42e404b84211f023d04082816b02521b1c6c18f4727ee0c12015c4e30e99009e01380230982059c29980a50aba4e7428783f908aa0044334402780ba06ec0d6945d28d21304096819d06a607bc86482010a66222404693f7084200ac0138c8129c2077c15b8129013e037c646402783de25f4013405d80ba1fdc08182c680bb0174309802328d213040b382010a66186c30f807b02921574b0f960507661aac0088097257101ee260805d0a66108444482c70a0e44c4066810700f60d7c1b980b280f7130402e853308420b1c28380cd068659bc011838502020d34334405d8982432402e80e7022a0384b0f807a81c3008c08b8385071200440708668822f23a42ae9616822b008c07384c1058e040c2b985350a82045436c960f0a220d341a18668822b004404b841d12b504165408a8306964cba073c05d01ce0b1c08081038ab6059a080d49907120b1c291852504f2095a073d61f014b059c2ae82e480f713042b1856923d2266202ec05d0046589403d8011012e400203dc05d00f60294854861f0c3647a4260961f0512266407385690d55039e0318998814b158c14492fb200501ee26090cb00ba1574b0f82e480bb008c163852500f64feca70822d271a029402e90a9219a34fc93089771a11029616393fb045a1494a7082c70a2e008c05290a9219a15cc69f8add0006199413a40a5858e008c29a85410ab64fd4356904f15fa025c4ca8afa80f70b1c0b3855b200501762ad82f680833adc7aa818b2001008e011868128d2130427490c902ce0804299838b0a6a150417780450c36187c2108041002a148c2928dd1020201740528ba726fe0a1c00383a10db6493c081807b01ce18dc1834103888619fc31b8f4701b21a2a052c53500ba1a0408189e10cfe02940388ce72c820d1c48f4103a6fe0a1c00386db03510406260853328d2059c3408041002a3744291861f0c36011417790c9004613a40d1954300f201ec0808129000e06ac85e81a88203059c34085410a6a0e2c26090c928d2041203dcb6d135a382c4248dca80f3068c86e851e8083130429984210c361a040b3804505de15041c590c9004651a42ae956d27a225d428782e5226658044c4807700f204041a483af008202b403d8073ab16296a020c2e500f201dc1a48073098214cc30d868112ea4f4428789892c024e3c0b384212ada14d41008129008200aca0b88cf0396406c0cc404180f201dc1a4818107ba13049e8868109d2009407c820700820b0c9f98283204a30646128ceb287a17fc44a8493215a456c290404196da382c03f8b2b008221ac4ec8266820355b402282ef0a6a0174b0288cf095e2db44d6802d03222bb4002831d204902e60a4800a804751a408081670a6a150426082ef21920e2c02e853308420114309802301722e9c2928507019a54dc48f40238202184c0b3854105de130486494690a6a0e2c02e8533084255b44be80230f7d017634080ad02060172080c1670a8214d43409469098243241c58101020b02b403d8103acaa296a080c201025a42e4210802b0c364fdc340804505de51a409482c103661b6cabc850b062617d400a84072ada0a5c467822903b9013e027807e81ff586c04f40fb8416020a07ac31b26020732079c19103263672078caa715f6272c54a40af815e14ba077cf1d0b1a407a076c637034602fa06aca130b96298a013c02701aa279a075c129017a1cb41e540e980120aba069c13b01a5038e93980e90c1a0142013c02713cd03861a192fb05fe57ac144405782aa538407181ad01c20e3c3f890ad22b64554332805714925a745204057871e1fc4856915b22aa03ac00286550e2a1edc00b8057008a1c2435589e681d71c5439a89e681c30384071c1ad06864bec17f828916f657ac0d840e1835a30a458940df8f6e30a452540dd86ea001206ac0ad14b5034e02080311ad9033e1c0872a819b080400c40c18a7602fa04fc129002d01be03781550ac63572037c1b90182053c0ab80cd00de05546ac406f819e03040a7806f017e05c404f858119d9) (ReplayFast.packedGroup 6 0x20cc08186d90d8a304c0ee81cf03ce2c1454892c51665079e41982e083bb077441986d70db20d5c02792dd068604a47d381b103f629aa0eec8330dae4c0480141cf83ba0d92081c2510dae1b648d0804f0206006c0cb883306ae073c0f382c503d20b240c441e98f5e01b40b5410384a2045408141e78352078603681b0839f06ac4e58aa0809f06fc0274089a5ba0d9c044417585e605d4322817714b618e416e8671048244fc44d88a10fa621343fc93bb039e590c36484a882eb3d1c00b413d82ea2f740f381e117ca04f49c481eb097a28fc28e91c92b122ae20bac13d03d22c6431d8175000e07845f281e7218e56f4379944b113a2f840f5860f0caa1ef42f484a321ad07a60ba813d03c22f9498d85c92b16301c5f085e903d505d60f08be5027a05d4ac58be082eb05d458c813d03ce07845f2866f094611c41619539200e172411b4175974a04f4863889b0fa621349dd86e10dc6073c2e4851703d22f8431f88670b4605d435c86bd2ab614320f4c1e703ee05d20f3ca3f03c22f945ec8027032e151c89188a9106e1f7c5ec81e703d6009c0cb80bd077e2ae4092883d09f9079e5ec81e717c204f431692c903c22f9404fd123013d079e0f08be517b2199409e81e90bd22f7431981e728f907a60f08be5147e2f6409e8665004e065c05e854722462ae4a3e88a9024a18cc31d87df269e2f7458c931b1749079e2a3809e83cb145c13a40a983f6198c05441e183c2065c09e883303ce2f840f290c111aa2f6433982df03d507960f081e717c20024419813d032e079455c86d703d60b7c1d68bd905964dc452a86d283cf20cc0f0819703ca2ae40f38bdd0c7e0494a48854908022f620f3cf49027a07840cb81e50dae07ac94e888b110a216c3a286bb218e2f640678b1883c328fc0f2949917c207848548535157204f40f6943c83cb009c05e8a3e83c3106c20a861f106646c439592d503d60e041058bd90b2e065a050cf4101423ba20efce8b032a36ca0eec24725bd071e0e481c683b709bc08a41d984162f820c5cba306623c9a078d5bd0315000600080f0805700040154065800201920ebc00124d9019e000806683ab00043a6401d800200720e9c0010a61072e00082448393000411841c7800212320e2c00129b506fe0008a86836b00041ba41ab80022ba20d4c001172106960008c3c8337000456f419980022aa20c5c001142906260008a6e830b00045254183800229f20bec00114b105ee0008a8082f3000457f417780022a120b7c00115ed05b60008afa82d7000462c41638002303a0aec00118b905560008c4a82a700045cf4151800230da0a5c00118e9051e0008c0a828b0004637414380022ada09fc00115a504f60008be2827700045a1413580022a5a097c00115e104b600086d4825700041b941278432084c780411f967208e4533411d90962c2a08cc8332c5601e208bc41d017d0266000883300fe026408b811d023e0464574411f8002047441992290232536a08ec02715cd046641992d5059a04648a49229154a2a7c2e781f528d22a7208ccaa122e2043a08bc001106601fc04c811729b645c412241179066045c29d8254822f146404c841710664b5428c811915ea13a44198add022e0efc15d855d20ea587c1ec4119906619e4142841b008a0aec2ae848901ca443c80e411789d242440048d6f13722bd204cc0010132045c1224099813219b402c9499021e305c0984099906619b402c949922e24b54374807f0132065c5678a9d0976146433181fb058a36345ea8a8d155e2b341b3943a813319b429b90b31136213460b8aa115ca0924370809915c5045e00088330cda0164a4c8ae915a6045c56f80010a3219b496a917115ee2aa4a7b836101322bc208bc001106619b402c8ad3248e4b5431f9171177d04560008376820b45349b78576805b00040169417000e0c7a081c8330009037600080dc819f128c33788331b0e033a080c00106e6001207fcf371cd205bc6bd404f85d2013a073c5a10b4e17c4b1440e19b7e06c206fc4a3246a1f6492840358ae615b4640845502ae00d2034c0ad00d1027e0138196811f009c0af400180022222029c2e900a602ca034ca5b2b7a282a011c68105d207e4059400180061cd4177802300d200049f5864f0686009c3d9808f0252027c4628ff5048213dc0bb92be811f29b459681d4800301a439a82ef00460004008960b164501a600882ef00461dc403493eb0c9e2684464852b0252023c1e08abe811f577c041823d269101a617780230ee2000406f402380020bbc38180692c3627440088a0900462cdc0478a8a804701a4b0d80010e6a0bbc38189d1002228245918023017901a6008806902521c04000873505de038452483011425038603481290e061c0400082ef01c20c04503915b115256fc2cf826281c301a409487030e02000407080ff162103868ad88a92b7e167c5224069906601a404f8343070a004407086eb22b60bd44548cbd288d038617c915b067a28b204fc73500222b0c04b808f149101a6381870100021cd4177834d0602027c03480dfab7e098a04fca1301be2a52034c069013e456c2ed8a06813f456c45488af0b3e1fe4ac48a8880d32c545098a950b3e1fd4ac440018e6a0044ade80e700021c043818369013e01a4070810302010386081801680d3)))) (q (q (ReplayFast.packedGroup 6 0x51a49db8401012a01b400280df04e6024c08893291555037e57584ad114a1ab433585c915f220d442d888b09f21b7a04fc06515aa3d24000813080cb0194200824f017e18a4321863f077a50fc566889d1136216c4268875159e0f44884819680cb037c0368065112a42b404f406581be019437a40df80da190c2569469276e0e949e180de8133009c0eb40619066018404c816d038a046403f4061813219ec03081ca818320cc879872480c30dec0304099839600047a4406d8336026455d806d285a2b82036c0991066583c036409981322b740cd959322822a7c44a91a1215a456c5704099813212b4564802701e62b5a04cc09915c2526456b80030336448407a40998132066c0138ad701821a3c0798ac92b8e105411793e705860254350803d0c760a0486340f38a322eb40cd40c18336009c56b80c10b92146419380f3175a2b2204cc09915c2009c56b819b0182172469380f301eb305c56440f383360d7454f8b79017d030628c819b01823662073c0e1012700f404980ed142d0386073803d01c203b467485371415038601e86f5112a42b48c580f301c2016a079c03d01db009c0e440e7807a010c419949906ae013402d403d807a039cab78a1700be039c859802719d24b340cb40e791421fe4076805f007a039a076c895215a017caf6802703da283a073d589142d028e0da85110229017e0498a9904fa02946148a95035a0aec01380bf1532225c0bf805f07120db4547835d038e0f52049c0e7007b03b401e80ed00a7000441987250c3e18647a482e901464b54860834d19d2070c100806b0a6614bc08a84c9008a0aec02994170512587c9b793730126012c0d980f50bf2233c33440ed9066468406e40e7804e033e01c808e819704a402d40c980024302047c0bd00b5022e5a480f30115016e0088059811e016c5268ce9147e01640c290b3112a42b48ad918b1492319c0d8408f80b629346748a3f030a29043328639004e057c2a3947c80b733a451f883325aa03ec7bb81eb01ba040412e8a410cc2516c0af83bf0b1e17242e68cb080b3016c520818500b229248a08895215a023c0af9123149a227442d86e7117e07aa047c0591492016c05694690279016e04780591492016c5268659030a18b405f854b28f9016e02c8a49030a20cc45f90c103d61b0c3538be680b3016c6748a3f00b20614200863f148a3db4047405b80e2016605f8059149a290497a88a70e8a061467490b3147d01665208681017e20cca4c805902be28fc2a480fb041602c47a486c301950166524883301ba0164520815b019d01664198a49095a190c06e871b0cda0164a4c805b08c6147c064800481bf4b0c06c40c988c620cc06e8691082656bc06c403d870200f2044c007063101c6177817e80db066c56b8cbf157501860df872a808720cc912803d90664fd401e806d232e47cc6098043017a057c5318a49036226bc53d403d872a010c01e816d23b6018415d403da3b620cc9fa8c13007a157408e85e0809f02fc5318a7b14da02a40d8404390664fd4004804300da02f40af85192095010e027804300c358ac04c404f90664fd4074404390664fd4004803d9066304c0c0803d27ea013a01ec10526de0052000c00100da1c8c03084ad096a18d41be8833007a0abc2ac86d9260a106408b4001906601b401e82af06fa1b6498281170db220cc036803d055e00241be93050a2e0dec02186d713922a9c57a80010dc607ec0448883156a1f6c91b406180da0df436c8833007a0abc982800900860d34030807102da05ec09281af012e3a72038c8331eee01b41be88330db200f403082af260a0dec36b8d6f00e203241a18d930b06066a064c06d06fa1b64419803d055e4c141bd86d70036070c1b380ed0c6e037a038cd77019201c418840df82de066409f87af026900f606f806d06fa1b641bd872310661b5c36186c50d7200f42b08812807b0a24b0f820926e2244c17d960504820ae43228f47029e0d8c22a810b03b617ec0e6803d01cd037e036837d0db24dc41bd883300861b5c36186b9069a4a0c299820110260a24b0f962b00ba186cafd855d25f601fc93b82ed0cd101b64198728809f17849b88964808720cc8b886d90dae040c41981cf06fa013c391806d0086191415c82530b0e037c0d48aa11702036425681e1032d037e36c8833039e0df403687230dae040c02780430c8a094c15c858701be0694204816b027506966e78faf1f6211ac56b81951f4e523c754416b8586069406c84ad032e07ec164816a834b07ec61c413b90661b5c36c807f00b258bc0cb85c902760a4c148828d1912321c0d281fb02d5069631c93b10c2d04ee6538dcf1f5e3ec4652828f052a11ac0d28c390c72219206fd65321fe5a22021c06d0db21b5c41981cf06fa037c09d8ae71876315c05881fb008504eeb1a959302d5037e36c86d703522e342a98b8e80db1b6436b81031066073c1be804f065a065c03681a903c22a82036c6d90dae20cc0e7872306fa040c02780df00da2b94b1a8ae680db1b6436b8833039e1c8c1be8103009e037c036816b2c6a0572036c6d90dae20cc0e7872306fa040c02780df065a065c0368a6b0db258d453640df8c8a15bc1c180de809f04ec0278a9103ba12840cb806d141d077659f8b0503f62ccc058804380863e9c4b48de6839f) (q (ReplayFast.packedGroup 6 0xd0c02882ef069e1efc05c8443173501467a38129001e0d0c01b805900aa065402880b9079d01667a381290686110c4a840559bc636240b88da680a33af470681711ced00de7a380370252003c1a180510016053c0a48ebf00b201546f24059888617cc177902280ab063c78f40519e8e00dc1a18f5d0252003c0d38f1f21da05a472a40379e8e0d0c81180511e8e0d0c00b805506f200da02ac00300ba4d0445487df00b2522c02a40598cce33ba02ac00300ba033c2e4934111521f7c9a780550fbe2c6c42686e30dd6060c07d818909d6330c9a1405585ea229c3a288a90dd644fc301944680a3009c7a38017001e014400191d711521f7c9a98053861e0622028cf470bcd00f6ac98176806f0bbc44b4033815201440718130803b033c17040018002014c06c40058256001401980cb001e0074876818a8067007402d82ef08b9007602d8101025600747938563001641040a78de8803b016c065800f006602e400e40338202016c06580371b52110c01e814f0ac600ca01ec0371b52039406581bc806f016c065800f0322002c0a4814f1b2a110c42e401d8326065473c401b80ce14ec05b4011801e004400d801d2b16000a00ec027003a015200dc00f06f2006c013801d00b100460078011003600dc013801d01e100de0b18379019e031200dc011001e0d34076805a8023014c04b400f80e2004400d8053001e0234030401b819e0404008c0110036018401b862d227e226c42686e12b52172455f931b10c600f201bc0270022006c04f8ac700ca2af4ace854702fe01b200dc0370036029201bc065017e018403880cf0a7600141b3803d05a604145988036814b0184052807080cb009c03082ef0a7e001415d80dd06ce00f4082806481bb00440308abd0402037409e964107722afc2588df320ca13bc9b88ed4820b0b4c0a5807e8037014c00d4097819e0372030c071012e04bcadf8060812f018404b81352b7a01c204bc1cb1e8e050c05f967700c21fd4454838d22aa456c38b82c30cca05bc03680970209001e3e5800680a71a04029409f813e001a038c071000d0386070800680cb01940034095812a001a0a8c175000d00d601a800681d703ac00340e381c6001a028c051000d0156340805482971a04b034147ac86001a0a2c2b9000d031634080c48037006c003413f8d020e7209dc2b1000d04de18880068263361c003412593aa001a091c4e1000d04862238006823b115400341198d32001a08bc69b000d04461278006821f5a24003410b8b7e001a082d007000d040ea4c800681f758dc00340f594a6001a079c121000d037e25f800681b346dc00340d58bd2001a067c681037d03262f78006818317b400340b18d3e001a057c68d000d02a63228006813b1a8c00340978946001a041c4b3000d01ee355800680f31ab4003405f80023d24029405d804e00e40e481b080a733a402f8001000e20cc5f591a1185e59bc029800925aa4dbc0e883db00ba01e406c82670a322e0202fc1bf000e0a2c02f82d080f301fc02fc00717d60462029c83300f1013e057852c809b1f040e4403d80be04d2015c19312e5007602681c88027063404e4007800e009c027834d012e01ec00e801308de29b2009c03d000e00ac0c0807b003a57b445488a7106e1d14863956f2166004c52b96a901aa273453d403d800e013c1a68097007a01ec00e846f0361013e02d801d0a76001c03d8011012e1adc997403d800e01ec00e8ce92cf652da009c03d0039001e41980270056060400e800714da14ec96a8c57009e0d348d080c9012e2e3c61d81fb0162004c15d828926de08246e640138026380a027c0271036001e00e800700b6013c33d919f01820762027c00700b620cc015801d233e020c7bb92d517da02a40f540079066009c015818123420004064800725a6013a003c01d0056009c29d81230302049441980c9000246841a6809725aa014c5c38b61173a001c28883bf026e0e8c76c4053830220cc06491a1003a033c8d78bbb1e8e014a067cc710f2901ee5e9800f000601ec00e8bd3150600ac0c0803d2b32226c41b8027069a025c9ae8c5e8057033c013802b003a38ec57340cf8056007401380cf0392016c5418ce91b7e295c2e181b080570074674967a803b009c00e80df02da00ac01c814a80571c5406f816d01da05ea00ec02b01be05b400e8155028e0574419940325aa054c4d7814481bf0604079814b1066037a079c15d0a9604940c081bf2921037e07980df03a903ce0b6815d024a05542a4949081cf118c23581c12021037e41980c8816f14e40a8406180c205e204fc83300c901c603280710005025686380e680e301c4013809503ae56740d54095817e01c43a5806c80e301c4032c09f004e019404a90b3112a42b460b80df016e2baa06fcf490002043a05bcb1700d9027e013809500ca108c5298401049e02fc22186450c7e556c194889b109a027c7b683a917fe2a4204fd10915c50256032809f004e025204fc42314a6100412780bf0886191431f955b026a162c0974095835601b40308dff02f10196032806102f204fc32184ad082a51a49db83a5080206ac1d3806d03ae448c4548837012a04bca31846d02dd02560308179224622ac42d922b0d7605bc3358a19114a1a842e480b702690196032809f0c864484256853f082a) (ReplayFast.packedGroup 6 0x3ac02d8dbf001a0bbc0f18dc32a01004e003800d01da02b4674807302f9004641980e8801f0044009800e802300440d140138c6e004600380111b7e023a008c007001a0044163814d00260bbc29f8133009a009400f805b00962fac00580692ae20472009c011016a0b1a008c04503c638142b88007106603b40f1802523d20034674852d0d8606c402d80030266199c03b813f22aa0f4c05888a7001604843a2809503a500360bf90c921760bbc02280071eee03dc0c080ed00b6002c0f781c30046045408880f502460c2400881a120c2529432f813902b23c245e58f5f036e1e643b9800c8023003c6dc8f47033e004407a400d9d861a7472c40098192030402340018206001c0758000800f006c0078009032200340038013002a00a464b855d2c3e3b8c70b84db003a3b5200ac007001e006c0048191032600cc6d14013800e0034144961f001e006c0048193002a029c4a5856d011200aa003c0cf0012005c0098017005e0034007801b001206440c98007006e1ec42b680891b45001e00b800f003600240c88193001a001cb0280378292368a003c0170036003c00481931be20034b0f8289008a00dc00b800f003600240c88193070a001c6d14037a5aa049200bc00d0512587c01b804310664b5405d8017024900de013800d0886006c07281bd00de325c014961f001e00240c8801519d200742b1804512ce264c066402f800a003c00d800903260034b10800b00560454014839e80570014b10800b022a3762003c02905120524b02937125e60e2401281070212091c003800b06c6081c36d80a280130034017800d001e00ac01c80090ac60282004c00900360034007808b014215ac01b82cf00760fb406d842f2aae1d8c41480cf093900ee6fe818f1db900de004801b001a003c15f84d9006d00e6015801b001a003c05082ef011605cc0b882cf057e00de6c5818f1c2900ae0068fcb192e0024007802b1caa1364077402b801a3f2c2b190228013003401b8009005641fc2b5909480130034144961f1066009c96a800126e200e42b38008806f0034144961f091e00dc419802725aa00049b880390013018c00481368073006c006800f00723b8407f818f192e380201bc00d003600ac84a82ef019e423c01b80391af6020406d842f1046555c82e87631052127424a83e107de118c839909322660e6c06a957c80730a24b0f800f0186110c0a482fc806f05c40b98e69057e35ea015c00d02ae06f40728569001e413c05083850112002c08a90448037003400d828925f63c7a00dc02b0036003c0ef8033801a00be01393708057006c0068fcb1e450076674849080370034177802f00250056017800c8027003c00d82ef0116009c41982ef001e0054674801280370bbc00e401582fe047a000c8330002016a009c53b10d205fc04c801a801b004c006800f002a18dc00ec52d02ce0eea009c00d001e18dc0139304801b009c009800c802f011404d4013802614bc2c0927300f9004e177800f083a022400a400d800a070c08a800b801a002c6dc400d80163d1c1a180370482003c0068013002e010407281bd02ae392c00e8ffd00660bbc26c8ffe802f090401b8f470686002c0098029001e3d540c38f168027003c03a80132c72376a009c1f325e5003600790ed0082325c089400b9e8e0d0c00690ed0026003c0058c97034d002e009800f1e8e00348768343006e364c0a7800b002e014c0018b9a80273d1c00690ed068600dc1a6818102520de402e8013007206b40a7811b01f200ac5bd800280573c8c6f38ec3010a05843c5878d0efe1dac01590190ace4074277803a8073004c7a3898d0019004e1bc805d1e8e00340cf8013019e01540a2803126fe0b1a009d37f055d0036028805900720de402e80130342067c00680cf007a197406b8274801b00fc7a383430302090412880a900c20034018811901be39647af8d5d00924f1a030c05d1e8e0d0c120825100c201947618f5f022e5334a6e8d5c80cb187c0548f47068609440308ec31ebe00d403d94cd04ee3572030cf4706860b6c0c0834d0006462c45787f900ca1e5c0308b7a80cb1e1c0b24061836e4a041c6403f9e8e0d0c02e80171936387464c8f2305de000c78e918b114e134c43c4031812211dca74401380b20de402e8051006e06047a3834304820d3403081a300ca00fc0098c9b1c3a32647778f230062050406880cf05de000c0548f1d0cce462c02a88ab028a10240338f190aca027405886c91e36051c79093dd024e0432033c45f0f3a20343a88469010e12542168860802700dc7a3834300ce0abc7af80e71c6e004a033c03703023d1c1a18241069a094406780a900aa05943c687890ed61d843cc802b12e2019c2b286c910aa117c69a40679eae355422f406583023d1c1a18241069a09446db8da71b12379c0a080cf03864c740548cf300aa09cc0b286c90f121264acd40618302067403280611b12379c17785691bc613646f040659c3a3c8c17785691e3a136478d406180c20bbc2b4856b00ca00ac3b3878902c901968098e4f09b24052030c0851cb23b0c07e81610f161e343bf876b10ee00ac27790190ace407202cc00f1e8e014400b8343006e017c1c48053000605dc0a8834f035a4fc2029c54b004e014a02ac0030cce033c05781e5058d01467a38129001e))) (q (ReplayFast.packedGroup 3 0x1304016805b026636e46df81c300ba002c0cf80ab022a0c24008829725f6080c17383dd20322c7c03f8cf1167a034c5aa40119772089c03c4003801a000400791e9000e06ec0dc80ed03c633a4296852f0042009402d86cb282e070c0058115009e5874001856b010603cc12c8bb9021d000e0129417006a15a400180571f710036006801100be002c00380ed19d201a2008c02700b602f4003400f804e003c0088000801f003c009800701d6016c6df8015008a00c42974015800e004c075805b1b7e0174100800f001a0b1caa380150ae6370c0058dbb018e0b9c0108421016614cc361810b03a60b140708092802b) (q (ReplayFast.packedGroup 1 0x2c299861f0842047409d8009025a001401386dc800b0804368801900d60012005c00d0002001c076800f037206ec001853f008a0bbc36586c30992) (ReplayFast.packedGroup 0 0x60114177800d0002003c00381bb0372)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37784 : (runProg 6 (evenMask 217) (s37784,get4 s37784 0) p37784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5971 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h42 h60 h64 h77 h78 h91 h96 h106 h109 h111 h112 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s37784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R (R Z7702 u28 28) u31 31) u111 111),(R u1 Z4 1)⟩,⟨Z956,(R Z4749 u78 78),Z956,Z956⟩,⟨(R u68 Z1862 68),Z5575,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R Z7028 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3854,Z7835,(R u1 Z180 1)⟩,⟨Z1124,(R Z4899 u78 78),Z1124,Z1124⟩,⟨Z2022,(R Z5985 u28 28),Z2022,Z2022⟩,⟨Z2859,(R Z7182 u77 77),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),Z4118,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5059,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z6734,Z2219,Z2219⟩,⟨Z3197,(R Z7320 u77 77),Z3197,Z3197⟩⟩,⟨⟨Z705,Z4407,Z705,Z705⟩,⟨(R (R Z1600 u91 91) u96 96),Z5259,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6880 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R (R Z7487 u64 64) u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R (R Z7729 u28 28) u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z4775 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5678,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2745 117),(R Z7063 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z254,Z3879,Z254,Z254⟩,⟨Z1157,Z4928,Z1157,Z1157⟩,⟨Z2059,(R Z6361 u30 30),Z2059,Z2059⟩,⟨Z2903,(R Z7201 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z493,Z4170,Z493,Z493⟩,⟨Z1328,Z5110,Z1328,Z1328⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z6764 u77 77),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3246,(R (R Z7351 u28 28) u77 77),Z3246,Z3246⟩⟩,⟨⟨Z748,Z4512,Z748,Z748⟩,⟨(R u65 Z1698 65),Z5309,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z6915,Z2608,Z2608⟩,⟨Z3488,(R Z7568 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3754,(R (R Z7763 u30 30) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4815 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,Z5738,Z1954,Z1954⟩,⟨(R u117 Z2781 117),(R Z7107 u28 28),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z327,(R Z3996 u78 78),Z327,Z327⟩,⟨Z1181,Z4974,Z1181,Z1181⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6519 u28 28),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2936 121),(R Z7246 u28 28),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4220,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5161,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 (R u109 Z2377 109) 112),(R Z6790 u111 111),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3325,(R (R (R Z7396 u64 64) u77 77) u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z814 1),Z4673,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5386,Z1787,Z1787⟩,⟨Z2661,Z6942,Z2661,Z2661⟩,⟨Z3536,(R (R Z7642 u28 28) u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3800,(R Z7812 u111 111),(R u68 Z161 68)⟩,⟨(R Z1100 u30 30),(R Z4854 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1976,Z5816,Z1976,Z1976⟩,⟨(R u53 Z2818 53),(R Z7141 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4044 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1218,Z5011,Z1218,Z1218⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z6585 u31 31),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R Z7284 u111 111),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩⟩,⟨⟨Z620,Z4290,Z620,Z620⟩,⟨(R (R Z1497 u77 77) u125 125),Z5204,(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨(R u112 Z2495 112),(R Z6844 u30 30),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3376,(R (R Z7444 u30 30) u31 31),Z3376,Z3376⟩⟩,⟨⟨Z897,Z4719,Z897,Z897⟩,⟨(R u4 Z1825 4),Z5528,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u60 Z2681 60),(R Z6987 u28 28),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3577,(R Z7675 u111 111),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R (R Z7709 u28 28) u111 111),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R Z4754 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨(R u53 Z2725 53),(R Z7036 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R Z7839 u64 64),(R u65 Z202 65)⟩,⟨Z1128,Z4905,Z1128,Z1128⟩,⟨(R Z2027 u111 111),(R Z6099 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2883 u64 64),(R Z7186 u77 77),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4126,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5068,Z1288,Z1288⟩,⟨Z2230,Z6740,Z2230,Z2230⟩,⟨Z3204,(R Z7335 u77 77),Z3204,Z3204⟩⟩,⟨⟨Z710,Z4415,Z710,Z710⟩,⟨(R (R Z1604 u91 91) u96 96),Z5266,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2560,(R Z6890 u28 28),Z2560,Z2560⟩,⟨Z3443,Z7504,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R (R Z7735 u30 30) u31 31),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z4782 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1935,Z5696,Z1935,Z1935⟩,⟨Z2753,Z7070,Z2753,Z2753⟩⟩,⟨⟨(R Z279 u78 78),Z3883,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1162,Z4935,Z1162,Z1162⟩,⟨(R u112 Z2067 112),(R Z6449 u28 28),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2908,(R Z7226 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z523,Z4181,Z523,Z523⟩,⟨Z1332,Z5129,Z1332,Z1332⟩,⟨(R u109 Z2326 109),(R Z6774 u77 77),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R (R Z7361 u30 30) u64 64) u77 77),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R Z756 u111 111),Z4538,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u42 Z1729 42),Z5331,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2613,(R (R Z6922 u30 30) u77 77),Z2613,Z2613⟩,⟨Z3498,(R (R Z7596 u30 30) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R (R Z7773 u31 31) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4822 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1962,Z5746,Z1962,Z1962⟩,⟨(R u117 Z2785 117),(R (R Z7118 u28 28) u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z332,(R Z4015 u78 78),Z332,Z332⟩,⟨(R u32 Z1187 32),Z4991,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6533 u30 30) u31 31),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2943 121),(R Z7253 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4237,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5179,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2419,(R Z6819 u30 30),Z2419,Z2419⟩,⟨Z3337,(R Z7424 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z4686,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z5406,Z1791,Z1791⟩,⟨Z2666,(R Z6956 u111 111),Z2666,Z2666⟩,⟨Z3543,(R Z7646 u30 30),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,Z7818,(R u68 Z165 68)⟩,⟨Z1105,(R Z4870 u78 78),Z1105,Z1105⟩,⟨Z1986,Z5858,Z1986,Z1986⟩,⟨(R u53 Z2822 53),(R Z7164 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4066,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1230 u96 96),Z5027,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,(R Z6699 u64 64),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7291 u64 64) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z653,Z4305,Z653,Z653⟩,⟨Z1533,Z5226,Z1533,Z1533⟩,⟨(R u112 Z2499 112),(R (R Z6855 u31 31) u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3385,(R (R Z7458 u31 31) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z905,Z4731,Z905,Z905⟩,⟨(R u4 Z1833 4),Z5536,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,(R (R Z6998 u30 30) u111 111),Z2693,Z2693⟩,⟨Z3593,(R Z7685 u111 111),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R (R Z7717 u28 28) u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4762 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),Z5654,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),Z7046,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R Z7845 u64 64),(R u65 Z214 65)⟩,⟨Z1135,Z4912,Z1135,Z1135⟩,⟨Z2031,(R Z6165 u64 64),Z2031,Z2031⟩,⟨Z2895,(R Z7192 u30 30),Z2895,Z2895⟩⟩,⟨⟨(R u42 Z453 42),Z4142,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5074,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2238 u111 111),(R Z6745 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3208 u125 125),(R (R Z7340 u77 77) u111 111),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z718,Z4480,Z718,Z718⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5283,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2585 u58 58),Z6902,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3456,(R Z7514 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3713,(R Z7749 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4788 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1940,Z5701,Z1940,Z1940⟩,⟨(R u53 Z2757 53),Z7078,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z301,(R Z3973 u78 78),Z301,Z301⟩,⟨Z1169,Z4941,Z1169,Z1169⟩,⟨Z2072,Z6477,Z2072,Z2072⟩,⟨(R u57 Z2926 57),(R Z7235 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z541,Z4197,Z541,Z541⟩,⟨Z1338,Z5137,Z1338,Z1338⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),Z6779,(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨(R u112 Z3293 112),(R (R Z7382 u64 64) u77 77),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u32 Z764 32),Z4548,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1750,Z5339,Z1750,Z1750⟩,⟨(R Z2639 u59 59),(R (R Z6929 u77 77) u111 111),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3505,(R (R Z7631 u64 64) u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3782,(R (R Z7796 u31 31) u64 64),(R u4 Z152 4)⟩,⟨Z1076,(R Z4840 u78 78),Z1076,Z1076⟩,⟨Z1968,Z5803,Z1968,Z1968⟩,⟨(R u117 Z2789 117),(R Z7123 u28 28),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4031 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1196 32),Z4998,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u42 Z2141 42),(R Z6549 u30 30),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2979 121),(R (R Z7264 u31 31) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4245,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5185,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6828 u64 64),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3352,(R Z7433 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z871,Z4694,Z871,Z871⟩,⟨Z1808,Z5411,Z1808,Z1808⟩,⟨Z2672,(R Z6972 u30 30),Z2672,Z2672⟩,⟨Z3564,(R Z7650 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3828,(R Z7822 u64 64),(R u68 Z169 68)⟩,⟨Z1114,(R Z4875 u78 78),Z1114,Z1114⟩,⟨Z2001,Z5865,Z2001,Z2001⟩,⟨(R u117 Z2836 117),(R Z7172 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4088,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1234 u96 96),Z5045,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2198,Z6719,Z2198,Z2198⟩,⟨(R (R Z3179 u58 58) u64 64),(R (R Z7297 u30 30) u77 77),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z659,Z4374,Z659,Z659⟩,⟨(R Z1548 u96 96),Z5233,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6862 u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3412,(R Z7473 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z914,(R Z4735 u78 78),Z914,Z914⟩,⟨(R u4 Z1838 4),Z5541,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2704,(R (R Z7008 u31 31) u64 64),Z2704,Z2704⟩,⟨Z3614,(R (R Z7689 u28 28) u30 30),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R (R Z7722 u28 28) u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),(R Z4768 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z5662,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),(R Z7053 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z248,Z3875,(R Z7849 u111 111),Z248⟩,⟨(R Z1153 u31 31),Z4920,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2054 u48 48),(R (R Z6249 u28 28) u77 77),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2899,Z7197,Z2899,Z2899⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4166,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1322,Z5103,Z1322,Z1322⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6759,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R (R (R Z3234 u31 31) u59 59) u64 64),(R (R Z7347 u28 28) u77 77),(R (R (R Z3234 u31 31) u59 59) u64 64),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩⟩,⟨⟨(R Z730 u31 31),Z4498,(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u1 Z1663 1),Z5301,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,Z6909,Z2601,Z2601⟩,⟨Z3470,(R (R Z7530 u30 30) u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3721,(R (R Z7758 u30 30) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4795 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1948,Z5720,Z1948,Z1948⟩,⟨(R u53 Z2761 53),(R Z7084 u28 28),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z315,(R Z3982 u78 78),Z315,Z315⟩,⟨Z1177,Z4967,Z1177,Z1177⟩,⟨Z2083,(R (R Z6493 u28 28) u30 30),Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R Z7242 u28 28),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,Z4206,Z546,Z546⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z5146,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨(R u42 Z2366 42),Z6785,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3317,(R (R Z7391 u64 64) u77 77),Z3317,Z3317⟩⟩,⟨⟨(R u112 Z791 112),Z4606,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1763 u106 106),Z5362,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2649,(R Z6936 u30 30),Z2649,Z2649⟩,⟨Z3528,(R Z7638 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,Z7806,(R u4 Z156 4)⟩,⟨Z1088,(R Z4847 u78 78),Z1088,Z1088⟩,⟨Z1972,Z5809,Z1972,Z1972⟩,⟨(R u53 Z2808 53),(R (R Z7127 u28 28) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4036 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1205,Z5006,Z1205,Z1205⟩,⟨(R u42 Z2149 42),(R Z6561 u30 30),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z3037 121),(R Z7275 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4250,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1474,Z5192,Z1474,Z1474⟩,⟨(R u112 Z2491 112),(R Z6835 u28 28),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3359,(R Z7439 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z888,Z4714,Z888,Z888⟩,⟨Z1816,Z5521,Z1816,Z1816⟩,⟨(R u60 Z2677 60),(R (R Z6982 u28 28) u30 30),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3570,(R Z7666 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3835,(R Z7829 u64 64),(R u68 Z173 68)⟩,⟨Z1119,(R Z4893 u78 78),Z1119,Z1119⟩,⟨Z2009,(R Z5966 u77 77),Z2009,Z2009⟩,⟨(R u117 Z2846 117),(R (R Z7178 u30 30) u77 77),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z387,Z4113,Z387,Z387⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5050,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2212 u59 59),(R Z6730 u64 64),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3183 u30 30) u58 58),(R Z7303 u77 77),(R (R Z3183 u30 30) u58 58),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨Z667,Z4386,Z667,Z667⟩,⟨Z1593,Z5252,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6874,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R Z7482 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u27 Z922 27),(R Z4742 u78 78),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u68 Z1854 68),Z5557,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,(R Z7021 u64 64),Z2715,Z2715⟩,⟨Z3619,(R (R (R Z7696 u28 28) u30 30) u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R (R (R Z7704 u28 28) u31 31) u64 64),(R u1 Z7 1)⟩,⟨(R Z964 u91 91),(R Z4750 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z5576,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R Z7031 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3858,(R Z7836 u64 64),(R u1 Z181 1)⟩,⟨Z1125,(R Z4900 u78 78),Z1125,Z1125⟩,⟨(R Z2024 u111 111),(R Z5989 u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2878,(R Z7183 u77 77),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4120,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5062,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z6736,Z2223,Z2223⟩,⟨Z3199,(R (R Z7331 u64 64) u77 77),Z3199,Z3199⟩⟩,⟨⟨Z706,Z4408,Z706,Z706⟩,⟨(R (R Z1601 u91 91) u96 96),Z5262,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6882 u64 64) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R Z7488 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R (R (R Z7731 u28 28) u64 64) u111 111),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z4778 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R Z7064 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1158,Z4931,Z1158,Z1158⟩,⟨(R u112 Z2064 112),(R Z6409 u30 30),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2905,(R Z7212 u111 111),Z2905,Z2905⟩⟩,⟨⟨(R u27 Z505 27),Z4174,(R u27 Z505 27),(R u27 Z505 27)⟩,⟨Z1329,Z5111,Z1329,Z1329⟩,⟨(R u112 Z2273 112),(R Z6767 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3255,(R (R (R Z7352 u28 28) u64 64) u77 77),Z3255,Z3255⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z4520,(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R u65 Z1700 65),Z5312,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,(R Z6916 u64 64),Z2609,Z2609⟩,⟨Z3489,(R (R Z7579 u28 28) u31 31),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R (R Z7765 u30 30) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4817 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R u117 Z2782 117),(R Z7108 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z328,(R Z4002 u78 78),Z328,Z328⟩,⟨Z1182,Z4975,Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z6521 u28 28) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R (R Z7247 u28 28) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4230,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5163,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u109 Z2382 109),(R Z6792 u64 64),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3327,(R (R Z7397 u64 64) u77 77),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z817 1),Z4678,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5388,Z1788,Z1788⟩,⟨Z2662,(R Z6943 u111 111),Z2662,Z2662⟩,⟨Z3538,(R (R Z7643 u30 30) u31 31),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R Z7814 u64 64),(R u68 Z162 68)⟩,⟨(R Z1101 u30 30),(R Z4855 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,Z5853,Z1977,Z1977⟩,⟨(R u53 Z2819 53),(R (R Z7144 u31 31) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4048 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1221,Z5023,Z1221,Z1221⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6627 u64 64),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64),(R Z7286 u64 64),(R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),Z4293,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1498 u77 77) u125 125),Z5206,(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨(R u112 Z2496 112),(R (R Z6845 u30 30) u111 111),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3380,(R Z7449 u30 30),Z3380,Z3380⟩⟩,⟨⟨Z899,Z4720,Z899,Z899⟩,⟨(R u4 Z1827 4),Z5530,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u60 Z2683 60),(R Z6988 u28 28),(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3579,(R Z7677 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R (R Z7711 u28 28) u64 64),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R Z4756 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),Z5582,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),(R Z7037 u77 77),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3862,(R (R Z7841 u64 64) u111 111),(R u65 Z207 65)⟩,⟨Z1129,Z4907,Z1129,Z1129⟩,⟨(R Z2028 u111 111),(R Z6106 u77 77),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2890,(R (R Z7187 u64 64) u77 77),Z2890,Z2890⟩⟩,⟨⟨(R Z436 u77 77),Z4133,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1296,Z5069,Z1296,Z1296⟩,⟨Z2235,Z6742,Z2235,Z2235⟩,⟨(R Z3205 u125 125),(R Z7337 u77 77),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z712,Z4418,Z712,Z712⟩,⟨(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),Z5279,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32)⟩,⟨Z2576,(R Z6898 u111 111),Z2576,Z2576⟩,⟨Z3445,Z7508,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R (R Z7737 u30 30) u31 31),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z4783 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z5697,Z1937,Z1937⟩,⟨(R u53 Z2754 53),(R Z7071 u28 28),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1163,Z4936,Z1163,Z1163⟩,⟨Z2068,(R Z6451 u28 28),Z2068,Z2068⟩,⟨Z2909,(R Z7227 u28 28),Z2909,Z2909⟩⟩,⟨⟨Z526,Z4182,Z526,Z526⟩,⟨Z1335,Z5132,Z1335,Z1335⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6775 u77 77),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z7366 u31 31) u77 77),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4540,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1735,Z5335,Z1735,Z1735⟩,⟨Z2623,(R (R Z6923 u31 31) u77 77),Z2623,Z2623⟩,⟨Z3500,(R Z7601 u31 31),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R (R Z7790 u31 31) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4824 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,⟨(R u117 Z2786 117),(R (R Z7119 u28 28) u31 31),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z333,(R Z4026 u78 78),Z333,Z333⟩,⟨(R u32 Z1190 32),Z4993,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u42 Z2137 42),(R Z6537 u30 30),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2944 121),(R (R Z7254 u30 30) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4238,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5181,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2420,Z6821,Z2420,Z2420⟩,⟨Z3339,Z7428,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),Z4690,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,Z5407,Z1797,Z1797⟩,⟨Z2667,Z6964,Z2667,Z2667⟩,⟨Z3548,(R Z7647 u30 30),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3823,Z7819,(R u68 Z166 68)⟩,⟨Z1108,(R Z4871 u78 78),Z1108,Z1108⟩,⟨Z1995,Z5859,Z1995,Z1995⟩,⟨(R u117 Z2833 117),(R Z7167 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4068,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1231,Z5028,Z1231,Z1231⟩,⟨Z2193,(R Z6710 u64 64),Z2193,Z2193⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7292 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z654,Z4306,Z654,Z654⟩,⟨Z1535,Z5229,Z1535,Z1535⟩,⟨(R u112 Z2500 112),Z6857,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3386,(R (R Z7460 u31 31) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z908,Z4732,Z908,Z908⟩,⟨(R u4 Z1834 4),Z5537,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2696,(R (R Z7000 u30 30) u64 64),Z2696,Z2696⟩,⟨Z3594,(R (R Z7686 u64 64) u111 111),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R Z7718 u28 28),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z4764 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z5658,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2734 53),Z7048,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z225 u77 77),Z3868,(R Z7846 u111 111),(R Z225 u77 77)⟩,⟨Z1136,Z4915,Z1136,Z1136⟩,⟨Z2033,(R Z6193 u30 30),Z2033,Z2033⟩,⟨Z2896,(R Z7193 u31 31),Z2896,Z2896⟩⟩,⟨⟨(R u42 Z456 42),Z4143,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5082,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2240 u111 111),Z6746,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3209 u125 125),(R (R Z7342 u64 64) u77 77),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z720,Z4490,Z720,Z720⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z5284,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨Z2598,(R Z6906 u28 28),Z2598,Z2598⟩,⟨Z3460,(R Z7518 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3716,(R (R Z7751 u30 30) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4790 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1942,Z5703,Z1942,Z1942⟩,⟨(R u53 Z2758 53),(R Z7079 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z302,(R Z3975 u78 78),Z302,Z302⟩,⟨Z1172,Z4946,Z1172,Z1172⟩,⟨(R u112 Z2073 112),(R Z6489 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2927 57),(R Z7237 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4198,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1339,Z5139,Z1339,Z1339⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),Z6781,(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨(R u112 Z3298 112),(R (R Z7385 u77 77) u111 111),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u32 Z770 32),Z4598,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1760 u106 106),Z5354,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2645,(R (R Z6931 u64 64) u77 77),Z2645,Z2645⟩,⟨Z3506,(R (R Z7633 u28 28) u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3783,Z7797,(R u4 Z153 4)⟩,⟨Z1077,(R Z4843 u78 78),Z1077,Z1077⟩,⟨Z1969,Z5805,Z1969,Z1969⟩,⟨Z2805,(R Z7124 u28 28),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z340 4),(R Z4032 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1197 32),Z5000,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u42 Z2143 42),(R Z6553 u30 30),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2981 121),(R Z7269 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4246,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5186,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R Z2424 u45 45) u48 48),(R (R Z6829 u28 28) u30 30),(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩,⟨Z3353,(R (R Z7434 u28 28) u30 30),Z3353,Z3353⟩⟩,⟨⟨Z882,Z4701,Z882,Z882⟩,⟨Z1813,Z5413,Z1813,Z1813⟩,⟨Z2673,Z6976,Z2673,Z2673⟩,⟨Z3566,(R (R Z7651 u30 30) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3829,(R Z7824 u111 111),(R u68 Z170 68)⟩,⟨Z1116,(R Z4889 u78 78),Z1116,Z1116⟩,⟨Z2003,Z5868,Z2003,Z2003⟩,⟨(R u117 Z2843 117),(R Z7173 u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4104,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,Z5046,Z1235,Z1235⟩,⟨Z2202,(R Z6720 u28 28),Z2202,Z2202⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z7298 u31 31) u77 77),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨Z661,Z4375,Z661,Z661⟩,⟨(R (R Z1549 u78 78) u96 96),Z5234,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6868 u64 64),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3413,(R Z7476 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z915,(R Z4737 u78 78),Z915,Z915⟩,⟨(R u68 Z1848 68),Z5553,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2705,(R Z7013 u111 111),Z2705,Z2705⟩,⟨Z3615,(R (R Z7692 u28 28) u30 30),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z7723 u28 28),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z4770 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5674,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2740 117),(R Z7056 u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z249,Z3876,(R (R Z7850 u64 64) u111 111),Z249⟩,⟨(R Z1154 u31 31),Z4923,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2055 u48 48),(R (R Z6251 u28 28) u77 77),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2900,Z7198,Z2900,Z2900⟩⟩,⟨⟨(R Z490 u106 106),Z4167,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,Z5104,Z1325,Z1325⟩,⟨(R u42 Z2246 42),Z6760,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7348 u28 28) u77 77),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z736,Z4499,Z736,Z736⟩,⟨(R u65 Z1689 65),Z5302,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6910,Z2602,Z2602⟩,⟨Z3471,(R Z7561 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,(R Z7759 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1044,(R Z4797 u78 78),Z1044,Z1044⟩,⟨Z1949,Z5721,Z1949,Z1949⟩,⟨(R u53 Z2762 53),(R Z7092 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z316,(R Z3984 u78 78),Z316,Z316⟩,⟨Z1178,Z4968,Z1178,Z1178⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6494 u28 28) u30 30),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2932 121),(R Z7243 u28 28),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4210,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z5147,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R u42 Z2367 42),Z6787,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3319,(R (R Z7392 u77 77) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u112 Z793 112),Z4608,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1764 u106 106),Z5369,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2658,(R Z6937 u31 31),Z2658,Z2658⟩,⟨Z3530,(R Z7639 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R Z7807 u64 64),(R u4 Z157 4)⟩,⟨(R Z1097 u30 30),(R Z4848 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1973,Z5810,Z1973,Z1973⟩,⟨(R u53 Z2809 53),(R Z7133 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4041 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1209,Z5007,Z1209,Z1209⟩,⟨(R u42 Z2151 42),(R (R Z6565 u30 30) u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z3039 121),(R Z7277 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z602,Z4266,Z602,Z602⟩,⟨Z1475,Z5194,Z1475,Z1475⟩,⟨(R u112 Z2492 112),(R (R Z6836 u28 28) u111 111),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3372,(R Z7440 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z890,Z4715,Z890,Z890⟩,⟨Z1817,Z5523,Z1817,Z1817⟩,⟨Z2678,(R (R Z6983 u28 28) u31 31),Z2678,Z2678⟩,⟨Z3572,Z7667,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3837,(R (R Z7831 u64 64) u111 111),(R u68 Z174 68)⟩,⟨Z1121,(R Z4894 u78 78),Z1121,Z1121⟩,⟨Z2010,Z5970,Z2010,Z2010⟩,⟨(R u117 Z2847 117),(R (R Z7179 u31 31) u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4114,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5052,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2213 u59 59),Z6731,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z7304 u77 77) u111 111),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨Z670,Z4398,Z670,Z670⟩,⟨Z1594,Z5254,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6875 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R Z7483 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u27 Z935 27),(R Z4745 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1857 68),Z5558,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2716 u124 124),Z7023,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3620,(R (R Z7699 u28 28) u31 31),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7707 u28 28),(R u1 Z8 1)⟩,⟨Z966,(R Z4751 u78 78),Z966,Z966⟩,⟨(R u68 Z1864 68),Z5577,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2723 53),(R Z7034 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3859,(R Z7837 u111 111),(R u1 Z186 1)⟩,⟨Z1126,(R Z4903 u78 78),Z1126,Z1126⟩,⟨(R Z2025 u111 111),(R Z6061 u30 30),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2880 u64 64),(R Z7184 u77 77),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4122,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5064,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z6737 u28 28),Z2224,Z2224⟩,⟨Z3200,(R (R Z7332 u28 28) u77 77),Z3200,Z3200⟩⟩,⟨⟨Z707,Z4413,Z707,Z707⟩,⟨(R (R Z1602 u91 91) u96 96),Z5263,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6883 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R Z7501 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R (R Z7732 u28 28) u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z4779 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1928,Z5693,Z1928,Z1928⟩,⟨(R u117 Z2751 117),(R (R Z7065 u77 77) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3881,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1160,Z4932,Z1160,Z1160⟩,⟨(R u112 Z2065 112),(R Z6445 u64 64),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2906,Z7220,Z2906,Z2906⟩⟩,⟨⟨(R u27 Z512 27),Z4175,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1330,Z5113,Z1330,Z1330⟩,⟨(R u112 Z2275 112),(R (R Z6768 u28 28) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7358 u30 30) u77 77),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z4533,(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1706,Z5328,Z1706,Z1706⟩,⟨Z2610,(R Z6917 u77 77),Z2610,Z2610⟩,⟨Z3491,(R Z7586 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3757,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4820 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,Z5743,Z1959,Z1959⟩,⟨(R u117 Z2783 117),Z7114,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z329,(R Z4007 u78 78),Z329,Z329⟩,⟨(R u32 Z1184 32),Z4977,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2125 121),(R (R Z6529 u28 28) u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),(R Z7250 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4233,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5164,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2388 112),Z6798,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R Z7422 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),Z4679,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5389,Z1789,Z1789⟩,⟨Z2663,Z6944,Z2663,Z2663⟩,⟨Z3539,(R Z7644 u30 30),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R (R Z7816 u64 64) u111 111),(R u68 Z163 68)⟩,⟨(R Z1102 u30 30),(R Z4857 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1982,Z5855,Z1982,Z1982⟩,⟨(R u53 Z2820 53),(R Z7162 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4052,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1224,Z5024,Z1224,Z1224⟩,⟨(R (R u42 Z2161 42) u58 58),(R Z6670 u64 64),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),(R Z7287 u111 111),(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60)⟩⟩,⟨⟨(R Z622 u45 45),Z4294,(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R (R Z1499 u77 77) u125 125),Z5223,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u112 Z2497 112),(R (R Z6847 u30 30) u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3382,(R (R Z7450 u30 30) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z901,Z4729,Z901,Z901⟩,⟨(R u4 Z1828 4),Z5531,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u60 Z2684 60),(R (R Z6989 u28 28) u111 111),(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3589,(R Z7681 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R Z7712 u28 28),(R u1 Z14 1)⟩,⟨Z970,(R Z4757 u78 78),Z970,Z970⟩,⟨(R u53 Z1877 53),Z5583,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2728 53),(R Z7042 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3863,(R Z7842 u64 64),(R u65 Z208 65)⟩,⟨Z1130,Z4909,Z1130,Z1130⟩,⟨(R Z2029 u111 111),Z6110,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2893,Z7190,Z2893,Z2893⟩⟩,⟨⟨Z440,Z4134,Z440,Z440⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5071,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2236 u111 111),Z6743,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3206 u125 125),(R Z7338 u77 77),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z714,Z4419,Z714,Z714⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z5280,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2581 u58 58),(R Z6900 u64 64),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3446,(R Z7511 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R (R (R Z7740 u30 30) u31 31) u64 64),Z35⟩,⟨(R u68 Z1016 68),(R Z4785 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1938,Z5698,Z1938,Z1938⟩,⟨(R u53 Z2755 53),(R Z7072 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨Z1164,Z4938,Z1164,Z1164⟩,⟨(R u112 Z2070 112),(R Z6453 u30 30),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2910,(R Z7228 u30 30),Z2910,Z2910⟩⟩,⟨⟨Z532,Z4186,Z532,Z532⟩,⟨Z1336,Z5134,Z1336,Z1336⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R Z6776 u77 77) u111 111),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R (R Z7367 u31 31) u77 77) u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z758,Z4546,Z758,Z758⟩,⟨Z1741,Z5336,Z1741,Z1741⟩,⟨(R Z2634 u59 59),(R Z6924 u77 77),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3501,(R Z7615 u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R (R Z7793 u31 31) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4825 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1965,Z5749,Z1965,Z1965⟩,⟨(R u117 Z2787 117),(R Z7120 u28 28),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,(R Z4028 u78 78),Z334,Z334⟩,⟨(R u32 Z1191 32),Z4996,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u42 Z2138 42),(R Z6541 u30 30),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7256 u30 30) u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z581 68),Z4239,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,Z5182,Z1447,Z1447⟩,⟨Z2421,Z6823,Z2421,Z2421⟩,⟨Z3341,Z7430,Z3341,Z3341⟩⟩,⟨⟨Z859,Z4692,Z859,Z859⟩,⟨Z1799,Z5408,Z1799,Z1799⟩,⟨(R u60 Z2668 60),(R Z6968 u111 111),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3550,(R Z7648 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3826,(R Z7820 u111 111),(R u68 Z167 68)⟩,⟨Z1110,(R Z4872 u78 78),Z1110,Z1110⟩,⟨Z1998,Z5862,Z1998,Z1998⟩,⟨(R u117 Z2834 117),(R Z7169 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4076,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1232 u96 96),Z5042,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2194,Z6713,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7295 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z656,Z4310,Z656,Z656⟩,⟨Z1544,Z5230,Z1544,Z1544⟩,⟨(R u112 (R Z2501 u111 111) 112),Z6858,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3388,Z7464,Z3388,Z3388⟩⟩,⟨⟨Z911,(R Z4733 u78 78),Z911,Z911⟩,⟨(R u4 Z1836 4),Z5538,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2698,(R Z7005 u31 31),Z2698,Z2698⟩,⟨Z3596,(R Z7687 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7719 u28 28),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z4766 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5659,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2735 53),(R Z7050 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3873,(R (R Z7847 u64 64) u111 111),Z228⟩,⟨Z1139,Z4917,Z1139,Z1139⟩,⟨(R Z2051 u48 48),(R Z6222 u111 111),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2897,Z7194,Z2897,Z2897⟩⟩,⟨⟨(R u42 Z459 42),Z4146,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1316,Z5084,Z1316,Z1316⟩,⟨(R Z2241 u111 111),(R Z6747 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3211,(R (R (R Z7343 u28 28) u30 30) u77 77),Z3211,Z3211⟩⟩,⟨⟨Z723,Z4491,Z723,Z723⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z5298,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2599,(R Z6907 u30 30),Z2599,Z2599⟩,⟨Z3462,(R (R Z7519 u28 28) u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3718,(R (R Z7753 u30 30) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4793 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1945,Z5704,Z1945,Z1945⟩,⟨(R u53 Z2759 53),(R Z7081 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z303,(R Z3976 u78 78),Z303,Z303⟩,⟨Z1175,Z4948,Z1175,Z1175⟩,⟨(R u112 Z2076 112),(R Z6490 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2928 57),(R (R Z7238 u28 28) u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4199,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1340,Z5142,Z1340,Z1340⟩,⟨Z2348,(R Z6782 u28 28),Z2348,Z2348⟩,⟨(R u112 Z3304 112),(R (R Z7387 u64 64) u77 77),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u32 Z772 32),Z4601,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1761,Z5359,Z1761,Z1761⟩,⟨Z2647,Z6934,Z2647,Z2647⟩,⟨Z3521,(R (R Z7634 u28 28) u31 31),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,Z7801,(R u4 Z154 4)⟩,⟨Z1079,(R Z4844 u78 78),Z1079,Z1079⟩,⟨Z1970,Z5806,Z1970,Z1970⟩,⟨Z2806,(R (R Z7125 u28 28) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),(R Z4034 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1200 32),Z5001,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u42 Z2145 42),(R Z6554 u30 30),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7271 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4247,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5188,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z6830 u28 28) u31 31),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3355,(R (R Z7435 u28 28) u31 31),Z3355,Z3355⟩⟩,⟨⟨Z885,Z4705,Z885,Z885⟩,⟨Z1814,Z5414,Z1814,Z1814⟩,⟨(R u60 Z2674 60),Z6980,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3568,(R Z7656 u31 31),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3830,(R Z7826 u64 64),(R u68 Z171 68)⟩,⟨Z1117,(R Z4890 u78 78),Z1117,Z1117⟩,⟨Z2004,Z5871,Z2004,Z2004⟩,⟨(R u117 Z2844 117),(R Z7176 u77 77),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4106,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5047,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2207,Z6725,Z2207,Z2207⟩,⟨(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z7299 u77 77),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨Z663,Z4377,Z663,Z663⟩,⟨(R (R Z1550 u78 78) u96 96),Z5247,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R Z2505 u111 111) 112),Z6870,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3415,(R Z7478 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z916,(R Z4739 u78 78),Z916,Z916⟩,⟨(R u68 Z1851 68),Z5554,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2713 u124 124),Z7017,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3616,(R (R Z7693 u28 28) u30 30),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R (R Z7726 u28 28) u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z4772 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z5675,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),(R (R Z7057 u28 28) u77 77),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z250,Z3877,(R Z7851 u64 64),Z250⟩,⟨(R Z1155 u31 31),Z4925,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2056 u48 48),(R (R Z6253 u30 30) u77 77),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2901,(R Z7199 u111 111),Z2901,Z2901⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4168,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1326,Z5106,Z1326,Z1326⟩,⟨(R u60 Z2250 60),(R Z6761 u111 111),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3237 u31 31) u59 59),(R (R Z7349 u28 28) u77 77),(R (R Z3237 u31 31) u59 59),(R (R Z3237 u31 31) u59 59)⟩⟩,⟨⟨Z737,Z4506,Z737,Z737⟩,⟨(R u65 Z1692 65),Z5303,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2606,Z6913,Z2606,Z2606⟩,⟨Z3472,(R Z7563 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3750,(R (R Z7760 u30 30) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4798 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1950,Z5723,Z1950,Z1950⟩,⟨(R u53 Z2763 53),(R Z7094 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z322,(R Z3986 u78 78),Z322,Z322⟩,⟨Z1179,Z4970,Z1179,Z1179⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6497 u28 28) u31 31),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2933 121),(R Z7244 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4212,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z5159,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨Z2368,Z6788,Z2368,Z2368⟩,⟨Z3321,(R (R Z7394 u64 64) u77 77),Z3321,Z3321⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4613,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1765,Z5371,Z1765,Z1765⟩,⟨Z2659,Z6938,Z2659,Z2659⟩,⟨Z3531,(R (R Z7640 u28 28) u111 111),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,(R Z7809 u111 111),(R u4 Z158 4)⟩,⟨(R Z1098 u30 30),(R Z4850 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1974,Z5812,Z1974,Z1974⟩,⟨(R u53 Z2810 53),(R (R Z7134 u30 30) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4042 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1212,Z5008,Z1212,Z1212⟩,⟨(R u42 Z2154 42),(R (R Z6566 u30 30) u64 64),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7280 u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z605,Z4270,Z605,Z605⟩,⟨(R Z1495 u125 125),Z5197,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2493 112),(R (R Z6838 u28 28) u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3373,(R (R Z7441 u28 28) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z892,Z4716,Z892,Z892⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨Z2679,(R Z6985 u28 28),Z2679,Z2679⟩,⟨Z3574,Z7671,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z175,Z3839,(R Z7832 u64 64),Z175⟩,⟨Z1122,(R Z4896 u78 78),Z1122,Z1122⟩,⟨Z2013,Z5971,Z2013,Z2013⟩,⟨(R u117 Z2848 117),(R Z7180 u77 77),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4115,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5053,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z2215 u59 59),(R Z6732 u77 77),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3195,(R Z7305 u77 77),Z3195,Z3195⟩⟩,⟨⟨(R Z675 u30 30),Z4405,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1595,Z5256,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6877 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3424,(R Z7485 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z940,(R Z4746 u78 78),Z940,Z940⟩,⟨(R u68 Z1859 68),Z5572,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2717 u124 124),(R Z7024 u111 111),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3632,(R (R Z7700 u28 28) u31 31),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R Z7708 u28 28),(R u1 Z10 1)⟩,⟨(R Z967 u91 91),(R Z4752 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1865,Z5579,Z1865,Z1865⟩,⟨(R u53 Z2724 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3860,Z7838,(R u1 Z187 1)⟩,⟨Z1127,Z4904,Z1127,Z1127⟩,⟨Z2026,(R Z6097 u64 64),Z2026,Z2026⟩,⟨(R Z2881 u64 64),(R (R Z7185 u77 77) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4124,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5067,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,(R Z6738 u30 30),Z2225,Z2225⟩,⟨Z3203,(R (R Z7333 u30 30) u77 77),Z3203,Z3203⟩⟩,⟨⟨Z709,Z4414,Z709,Z709⟩,⟨(R Z1603 u96 96),Z5264,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6885 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3441,(R Z7502 u30 30),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R (R Z7733 u30 30) u31 31),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z4780 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1933,Z5694,Z1933,Z1933⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7067 u64 64) u77 77),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨Z1161,Z4933,Z1161,Z1161⟩,⟨Z2066,(R Z6447 u64 64),Z2066,Z2066⟩,⟨Z2907,(R Z7224 u111 111),Z2907,Z2907⟩⟩,⟨⟨Z515,Z4176,Z515,Z515⟩,⟨Z1331,Z5114,Z1331,Z1331⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6769 u30 30) u77 77),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3259 u125 125),(R (R (R Z7359 u30 30) u77 77) u111 111),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z4536,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1712,Z5329,Z1712,Z1712⟩,⟨Z2611,(R (R Z6921 u28 28) u77 77),Z2611,Z2611⟩,⟨Z3495,(R (R Z7587 u28 28) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R (R Z7768 u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4821 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z5745,Z1961,Z1961⟩,⟨(R u117 Z2784 117),(R Z7117 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,(R Z4008 u78 78),Z330,Z330⟩,⟨Z1186,Z4978,Z1186,Z1186⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6531 u28 28) u64 64),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2942 121),(R Z7252 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4234,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5178,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2418,(R Z6818 u28 28),Z2418,Z2418⟩,⟨Z3333,(R Z7423 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z845 65),Z4685,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z5404,Z1790,Z1790⟩,⟨Z2665,(R Z6945 u64 64),Z2665,Z2665⟩,⟨Z3540,(R Z7645 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3805,(R Z7817 u64 64),(R u68 Z164 68)⟩,⟨Z1104,(R Z4858 u78 78),Z1104,Z1104⟩,⟨Z1984,Z5856,Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z7163,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4056,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),Z5025,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z6685 u64 64),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7290 u111 111),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z623 u45 45),Z4298,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1531,Z5224,Z1531,Z1531⟩,⟨(R u112 Z2498 112),(R Z6852 u31 31),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3384,(R (R Z7452 u30 30) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z903,Z4730,Z903,Z903⟩,⟨(R u4 Z1831 4),Z5533,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2689,(R (R Z6991 u28 28) u64 64),Z2689,Z2689⟩,⟨Z3591,(R Z7684 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R (R Z7715 u28 28) u111 111),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R Z4759 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1881 53),Z5586,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2729 53),(R Z7043 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3864,(R Z7843 u111 111),(R u65 Z213 65)⟩,⟨Z1132,Z4910,Z1132,Z1132⟩,⟨Z2030,(R Z6129 u30 30),Z2030,Z2030⟩,⟨Z2894,(R Z7191 u28 28),Z2894,Z2894⟩⟩,⟨⟨(R u42 Z444 42),Z4135,(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5072,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2237 u111 111),Z6744,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3207 u125 125),(R Z7339 u77 77),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z716,Z4477,Z716,Z716⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z5281,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2582 u58 58),(R Z6901 u77 77),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3452,(R (R Z7512 u28 28) u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,(R (R Z7747 u30 30) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4787 u78 78),Z1023,Z1023⟩,⟨Z1939,Z5700,Z1939,Z1939⟩,⟨(R u53 Z2756 53),Z7077,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,⟨Z1165,Z4940,Z1165,Z1165⟩,⟨(R u112 Z2071 112),(R Z6454 u30 30),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2911,Z7232,Z2911,Z2911⟩⟩,⟨⟨(R Z540 u91 91),Z4190,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1337,Z5136,Z1337,Z1337⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R Z6778 u64 64) u77 77),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨Z3292,(R (R (R Z7369 u31 31) u64 64) u77 77),Z3292,Z3292⟩⟩,⟨⟨(R u32 Z761 32),Z4547,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1744,Z5338,Z1744,Z1744⟩,⟨(R Z2635 u59 59),(R Z6928 u77 77),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3503,(R Z7617 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3780,(R (R (R Z7795 u31 31) u64 64) u111 111),(R u4 Z148 4)⟩,⟨Z1070,(R Z4838 u78 78),Z1070,Z1070⟩,⟨Z1966,Z5752,Z1966,Z1966⟩,⟨(R u117 Z2788 117),(R Z7122 u28 28),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4029 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1193 32),Z4997,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u42 Z2140 42),(R Z6545 u30 30),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2977 121),(R (R Z7262 u31 31) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4240,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1464,Z5183,Z1464,Z1464⟩,⟨(R (R Z2422 u45 45) u48 48),Z6825,(R (R Z2422 u45 45) u48 48),(R (R Z2422 u45 45) u48 48)⟩,⟨Z3351,(R Z7431 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z864,Z4693,Z864,Z864⟩,⟨Z1803,Z5410,Z1803,Z1803⟩,⟨(R u60 Z2671 60),(R Z6970 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3563,(R (R Z7649 u30 30) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3827,Z7821,(R u68 Z168 68)⟩,⟨Z1113,(R Z4874 u78 78),Z1113,Z1113⟩,⟨Z2000,Z5864,Z2000,Z2000⟩,⟨(R u117 Z2835 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4080,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1233 u96 96),Z5043,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2196,Z6716,Z2196,Z2196⟩,⟨Z3158,(R (R Z7296 u28 28) u77 77),Z3158,Z3158⟩⟩,⟨⟨Z657,Z4373,Z657,Z657⟩,⟨(R (R Z1547 u78 78) u96 96),Z5231,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6861,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3390,(R Z7465 u111 111),Z3390,Z3390⟩⟩,⟨⟨Z913,(R Z4734 u78 78),Z913,Z913⟩,⟨(R u4 Z1837 4),Z5540,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,(R (R Z7006 u31 31) u111 111),Z2699,Z2699⟩,⟨Z3613,(R (R (R Z7688 u28 28) u30 30) u31 31),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R (R Z7720 u28 28) u111 111),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z4767 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z5661,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),(R Z7052 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z243,Z3874,(R Z7848 u64 64),Z243⟩,⟨(R Z1151 u31 31),Z4919,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2052 u48 48),(R Z6234 u77 77),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2898,Z7195,Z2898,Z2898⟩⟩,⟨⟨Z461,Z4154,Z461,Z461⟩,⟨Z1317,Z5087,Z1317,Z1317⟩,⟨Z2242,(R Z6754 u30 30),Z2242,Z2242⟩,⟨(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R Z7344 u28 28) u31 31) u77 77),(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩⟩,⟨⟨(R Z729 u31 31),Z4493,(R Z729 u31 31),(R Z729 u31 31)⟩,⟨Z1659,Z5299,Z1659,Z1659⟩,⟨Z2600,(R Z6908 u31 31),Z2600,Z2600⟩,⟨Z3469,(R (R Z7521 u28 28) u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,(R (R Z7756 u30 30) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4794 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1946,Z5707,Z1946,Z1946⟩,⟨(R u53 Z2760 53),Z7083,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z304,(R Z3980 u78 78),Z304,Z304⟩,⟨Z1176,Z4950,Z1176,Z1176⟩,⟨Z2079,(R Z6491 u64 64),Z2079,Z2079⟩,⟨(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z7239 u28 28) u31 31),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨(R Z545 u91 91),Z4205,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z5144,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨(R u42 Z2365 42),(R Z6783 u30 30),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7389 u77 77) u111 111),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R Z780 u48 48),Z4604,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1762 u106 106),Z5361,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2648,(R Z6935 u28 28),Z2648,Z2648⟩,⟨Z3527,(R Z7635 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,Z7803,(R u4 Z155 4)⟩,⟨Z1082,(R Z4845 u78 78),Z1082,Z1082⟩,⟨Z1971,Z5807,Z1971,Z1971⟩,⟨(R u53 Z2807 53),(R Z7126 u28 28),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4035 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1202 32),Z5003,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2147 42),(R (R Z6557 u30 30) u111 111),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z3036 121),Z7272,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4248,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1472 u30 30),Z5189,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2426 u48 48),(R Z6831 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3357,(R Z7438 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z887,Z4713,Z887,Z887⟩,⟨Z1815,Z5417,Z1815,Z1815⟩,⟨(R u60 Z2675 60),(R Z6981 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3569,(R (R Z7659 u31 31) u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3833,(R Z7827 u111 111),(R u68 Z172 68)⟩,⟨Z1118,(R Z4892 u78 78),Z1118,Z1118⟩,⟨Z2007,Z5958,Z2007,Z2007⟩,⟨(R u117 Z2845 117),(R (R Z7177 u28 28) u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z384,Z4108,Z384,Z384⟩,⟨(R u57 Z1242 57),Z5049,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u59 59),(R Z6728 u111 111),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7302 u77 77),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z665,Z4380,Z665,Z665⟩,⟨(R (R Z1552 u78 78) u96 96),Z5249,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2506 112),(R Z6873 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3417,(R Z7480 u111 111),Z3417,Z3417⟩⟩,⟨⟨Z917,(R Z4740 u78 78),Z917,Z917⟩,⟨(R u68 Z1853 68),Z5555,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2714 u124 124),Z7018,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3617,(R (R Z7695 u28 28) u30 30),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R (R Z7727 u28 28) u111 111),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4773 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5676,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2744 117),(R (R Z7058 u30 30) u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z251,Z3878,(R (R Z7852 u64 64) u111 111),Z251⟩,⟨Z1156,Z4926,Z1156,Z1156⟩,⟨(R u112 Z2058 112),(R Z6309 u30 30),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2902,Z7200,Z2902,Z2902⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4169,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1327,Z5109,Z1327,Z1327⟩,⟨(R u60 (R u42 Z2256 42) 60),(R Z6763 u64 64),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3244,(R (R (R Z7350 u28 28) u77 77) u111 111),Z3244,Z3244⟩⟩,⟨⟨Z739,Z4510,Z739,Z739⟩,⟨(R u65 Z1694 65),Z5308,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,(R Z6914 u111 111),Z2607,Z2607⟩,⟨Z3475,(R Z7567 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3753,(R (R Z7762 u30 30) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4814 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,Z5724,Z1951,Z1951⟩,⟨(R u117 Z2780 117),(R Z7106 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z323,(R Z3994 u78 78),Z323,Z323⟩,⟨Z1180,Z4973,Z1180,Z1180⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6517 u28 28),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2934 121),(R (R Z7245 u28 28) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4218,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z5160,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨(R u112 (R u109 Z2376 109) 112),Z6789,(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨Z3323,(R (R Z7395 u77 77) u111 111),Z3323,Z3323⟩⟩,⟨⟨Z811,Z4615,Z811,Z811⟩,⟨Z1782,Z5384,Z1782,Z1782⟩,⟨Z2660,Z6940,Z2660,Z2660⟩,⟨Z3533,(R Z7641 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,Z7810,(R u68 Z160 68)⟩,⟨Z1099,(R Z4853 u78 78),Z1099,Z1099⟩,⟨Z1975,Z5813,Z1975,Z1975⟩,⟨(R u53 Z2817 53),(R (R Z7136 u30 30) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4043 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1215,Z5010,Z1215,Z1215⟩,⟨(R (R u42 Z2157 42) u58 58),(R (R Z6567 u30 30) u64 64),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),(R Z7282 u64 64),(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64)⟩⟩,⟨⟨Z607,Z4278,Z607,Z607⟩,⟨(R (R Z1496 u77 77) u125 125),Z5199,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R u112 Z2494 112),(R (R Z6839 u30 30) u31 31),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3375,(R (R Z7443 u28 28) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z895,Z4718,Z895,Z895⟩,⟨(R u4 Z1822 4),Z5527,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u60 Z2680 60),(R Z6986 u28 28),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3575,(R Z7672 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3841,(R Z7834 u111 111),(R u1 Z176 1)⟩,⟨Z1123,(R Z4897 u78 78),Z1123,Z1123⟩,⟨Z2016,Z5981,Z2016,Z2016⟩,⟨Z2857,(R Z7181 u77 77),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z398 1),Z4116,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5056,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z6733,Z2217,Z2217⟩,⟨Z3196,(R (R Z7306 u64 64) u77 77),Z3196,Z3196⟩⟩,⟨⟨(R Z678 u30 30),Z4406,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1599,Z5257,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6878 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3425,(R Z7486 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z950,(R Z4747 u78 78),Z950,Z950⟩,⟨(R u68 Z1860 68),Z5573,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2718 u124 124),(R Z7026 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3633,(R (R Z7701 u28 28) u31 31),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37784 ok37784)
