import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31934 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 6420241643651337650206) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 936838890701586468) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 936852086653059094) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 10604290078) (lf 1646745) (lf 1646745)) (node (lf 11068532859376786292748) (lf 113261375242286) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132727140365) (lf 1022435876628267088) (lf 51132727140365) (lf 51132727140365)) (node (lf 2007157) (lf 103365904941104) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 102263507484730) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 139650460008506) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307530389) (lf 8117450174931155845132) (lf 119311307530389) (lf 119311307530389)) (node (lf 141304358887615) (lf 1153040264614051902) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776339) (lf 837756396002066460) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751532957909018) (lf 1022424876948422668) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357382309134366) (lf 675621314274443284) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3359023))) (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 9371783745845017919518) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834057990211) (lf 103365904982064) (lf 47834057990211) (lf 47834057990211)) (node (lf 8389501005) (lf 792718203121172506) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 1144008872278605868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 12080218164) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 7010402336126691033100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443416757) (lf 936845485825196080) (lf 16443416757) (lf 16443416757))) (node (node (lf 83417800140907063963435012) (lf 13825531982) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 116562057658446) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 1153002877996924942) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 990906273539784784) (lf 3178761) (lf 3178761))) (node (node (lf 6241361933) (lf 1135001672419213340) (lf 6241361933) (lf 6241361933)) (node (lf 139100906021037) (lf 1022425976594284558) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132901) (lf 8117360107336654782484) (lf 130307766132901) (lf 130307766132901)) (lf 3391803))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 9371756731943835041836) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1022431476971077688) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 7231916400593078714404) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 1144009971924451374) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770743823) (lf 954865381221548086) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912791167120) (lf 7674521151578461880332) (lf 114912791167120) (lf 114912791167120)) (node (lf 15638143161) (lf 7969876246530466807864) (lf 15638143161) (lf 15638143161))) (node (node (lf 84023517546408279848181766) (lf 14362402902) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447589) (lf 9371972926716181774420) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691760790363645214744) (lf 7674584203072756809742) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178773)) (node (node (lf 86441664369572064459407374) (lf 442396) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 1022425976996937748) (lf 8523341855) (lf 8523341855)) (node (lf 1071984270166999206) (lf 7231979442191768993812) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3162439))) (node (node (node (lf 598041) (lf 3624108039) (lf 598041) (lf 598041)) (node (lf 3959775243) (lf 125355869110316) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 1022435875420307518) (lf 14564270277) (lf 14564270277)) (node (lf 958563) (lf 7674674288259443916838) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 1144013270325116980) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 1035953265466703926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 846777894411108364) (lf 1744981) (lf 1744981)) (node (lf 141304224719069) (lf 990899682778251332) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 466969) (lf 17046741118) (lf 466969) (lf 466969)) (node (lf 31339772698647) (lf 17046683760) (lf 31339772698647) (lf 31339772698647)) (node (lf 14765605018) (lf 7305793436785970806798) (lf 14765605018) (lf 14765605018)) (lf 3211553)) (node (node (lf 1335331) (lf 14227767324) (lf 1335331) (lf 1335331)) (node (lf 139650796044446) (lf 1022435872735952918) (lf 139650796044446) (lf 139650796044446)) (node (lf 15638241481) (lf 1153049057888632852) (lf 15638241481) (lf 15638241481)) (lf 3342673)))) (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 783713200205316126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 1022413883576811558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859787) (lf 7674728322658879438870) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 783720902088310828) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 125356003328046) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947084) (lf 1044959922079203408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852564565) (lf 7674701315354766327856) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094675) (lf 1026922978548154426) (lf 10403094675) (lf 10403094675)) (node (lf 97318457376912) (lf 13825065036) (lf 97318457376912) (lf 97318457376912)) (node (lf 134704738771141) (lf 1153030365653811212) (lf 134704738771141) (lf 134704738771141)) (node (lf 140754603065534) (lf 1153030369411907652) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 12550660251) (lf 10603446300) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559987) (lf 1022438071088152588) (lf 105016045559987) (lf 105016045559987)) (node (lf 811075) (lf 8117261028144852451348) (lf 811075) (lf 811075)) (lf 3375413))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 8486430102297896402974) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 1022431476434206768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 140750106083354) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 837765197128482862) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 954862084565925940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416656582) (lf 5682263784414951669772) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7986798679) (lf 1153042462697816112) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 14227767301) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 126457662455886) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 6789077437138304417806) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 140752253075548) (lf 3293449) (lf 3293449))) (node (node (lf 2080595983) (lf 95665028186140) (lf 2080595983) (lf 2080595983)) (node (lf 138551150198956) (lf 124804099981326) (lf 138551150198956) (lf 138551150198956)) (node (lf 9003056068993060733092) (lf 7231952420594004721684) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522875))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 9371783753541599313964) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 140752723574840) (lf 7047028807) (lf 7047028807)) (node (lf 16040911023) (lf 7231952429390097743908) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 98964972601396) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155307) (lf 622646) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 7674539165976971395084) (lf 1728595) (lf 1728595)) (node (lf 134155989614776) (lf 936849883871707192) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 711652314142883974) (lf 15301910628) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702591025301) (lf 126458199326806) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384981) (lf 7305703364793423233038) (lf 14564384981) (lf 14564384981)) (lf 3326229)) (node (node (lf 105014031999119) (lf 138546787041308) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 124804502634516) (lf 34638576082975) (lf 34638576082975)) (node (lf 62129454243941) (lf 8560145015501272629268) (lf 62129454243941) (lf 62129454243941)) (lf 3375437))) (node (node (node (lf 1187975) (lf 116557158711324) (lf 1187975) (lf 1187975)) (node (lf 11611234443) (lf 139649520484396) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 1022425980218163268) (lf 15638143177) (lf 15638143177)) (node (lf 974931) (lf 7674701309857208188966) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 116557158711350) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 138546787516470) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 855787292689154060) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104664395965) (lf 114361826525264) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12416393367) (lf 125353251962980) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 9372081023002843512934) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718556749) (lf 891790797853736974) (lf 68725718556749) (lf 68725718556749)) (lf 3178789)) (node (node (lf 12013854883) (lf 117655261069340) (lf 12013854883) (lf 12013854883)) (node (lf 516145) (lf 1022425977399590938) (lf 516145) (lf 516145)) (node (lf 893027) (lf 8117261029244364079126) (lf 893027) (lf 893027)) (lf 3424599)))) (node (node (node (node (lf 286739) (lf 3211625) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 98966650126366) (lf 56628540153895) (lf 56628540153895)) (node (lf 954873085387358340) (lf 1022424878693253158) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 936831192174034966) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 837764097616855084) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 139649654702126) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523139599) (lf 140752723837016) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007269) (lf 8117450194722365145136) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 116557158711372) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 117655261069388) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 990868890144440332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 1153042464039993412) (lf 3162371) (lf 3162371))) (node (node (lf 1946378261) (lf 783720896249823260) (lf 1946378261) (lf 1946378261)) (node (lf 105015911211163) (lf 1022398488803180558) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859747) (lf 6493992585651732906004) (lf 1859747) (lf 1859747)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 10604118046) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 1044959919931719728) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211047) (lf 8560280126788628873242) (lf 7584211047) (lf 7584211047))) (node (node (lf 774698310208405636) (lf 11678031918) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 12080513076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071970524325265550) (lf 7010429357724455305228) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17248985305) (lf 1044938479991849016) (lf 17248985305) (lf 17248985305))) (node (node (lf 954862087049461892) (lf 1026937272199315540) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11363716797751741530132) (lf 1035941171509903438) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441748119) (lf 675618015739559950) (lf 119311441748119) (lf 119311441748119)) (lf 3244301)) (node (node (lf 4228112407) (lf 12080021532) (lf 4228112407) (lf 4228112407)) (node (lf 4228341807) (lf 1022401787740766228) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 8560117993903508357140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473729))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 1035922479140929580) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 124807858847814) (lf 5973352521) (lf 5973352521)) (node (lf 1144045712428351662) (lf 7674701308757696561188) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6420178585566483398790) (lf 12080021509) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 14362001462) (lf 131403519221927) (lf 131403519221927)) (node (lf 1745107) (lf 6493992581253686394892) (lf 1745107) (lf 1745107)) (node (lf 1007675) (lf 8560280143281303289912) (lf 1007675) (lf 1007675))) (node (node (lf 963857191810515078) (lf 15436144742) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424759956) (lf 126459138850916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368537) (lf 7674674275065304383502) (lf 14564368537) (lf 14564368537)) (lf 3277079)) (node (node (lf 104464276209806) (lf 1026922976333217820) (lf 104464276209806) (lf 104464276209806)) (node (lf 69823216672799) (lf 1022407285433204758) (lf 69823216672799) (lf 69823216672799)) (node (lf 62129454227529) (lf 1153029266679037972) (lf 62129454227529) (lf 62129454227529)) (lf 3408207))) (node (node (node (lf 1187973) (lf 1105948) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 98967723868206) (lf 12550758563) (lf 12550758563)) (node (lf 1695947) (lf 124807723860036) (lf 1695947) (lf 1695947)) (node (lf 111830139851395718072385586) (lf 7674674293757002055728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 442375) (lf 9731956877) (lf 9731956877)) (node (lf 3288719377) (lf 113262180548666) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632900) (lf 990895281510514700) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153060609204125884) (lf 1044956072446328924) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14564139161) (lf 126452897808486) (lf 14564139161) (lf 14564139161)) (node (lf 3825655833) (lf 1022399588180606988) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846287601692) (lf 972855591146553358) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3309861)) (node (node (lf 55528894341157) (lf 16912449564) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 140752723329050) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 7674593214670058078230) (lf 909387) (lf 909387)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1026907583170396190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276696404100) (lf 1022435873809694758) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7584194605) (lf 1153049058022850582) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 1026915281966759980) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 12080037940) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784527) (lf 17181728862) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980549845) (lf 891809489551409200) (lf 16980549845) (lf 16980549845))) (node (node (lf 7748434236364146507923) (lf 138547391594572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 16912449612) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1153049057351761932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 990900775981645894) (lf 3449251) (lf 3449251))) (node (node (lf 51129237069845) (lf 927836086473162780) (lf 51129237069845) (lf 51129237069845)) (node (lf 846779546229620890) (lf 1022408384407977998) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 57731139018789) (lf 6789194534027151147028) (lf 57731139018789) (lf 57731139018789)) (lf 3473719))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 9371972897029367824414) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 124807187726392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735143) (lf 1153049058291286042) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 95666438012974) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 9371981916323250487348) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396576851988690042896) (lf 666609716973174796) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443449529) (lf 8117423177522647384120) (lf 16443449529) (lf 16443449529))) (node (node (lf 47832447049751) (lf 1144030862645379156) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740181) (lf 126458065109076) (lf 101716973740181) (lf 101716973740181)) (node (lf 118761685926038) (lf 8117261024846317568014) (lf 118761685926038) (lf 118761685926038)) (lf 3211535)) (node (node (lf 6375858207) (lf 102258474139676) (lf 6375858207) (lf 6375858207)) (node (lf 4228309023) (lf 103364025933844) (lf 4228309023) (lf 4228309023)) (node (lf 131407277777063) (lf 990895282047385620) (lf 131407277777063) (lf 131407277777063)) (lf 3195205))) (node (node (node (lf 204807) (lf 86870344319004) (lf 204807) (lf 204807)) (node (lf 3154485291) (lf 116559775957036) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 15235252318) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510992432) (lf 846773498109362214) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842271574514024582) (lf 1026919677798285319) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 15435874358) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 7231916387398939181068) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756252) (lf 936853188714823742) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 5972893719) (lf 1106032) (lf 5972893719) (lf 5972893719)) (node (lf 31339772796967) (lf 15435956326) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832722075) (lf 103363623239694) (lf 14832722075) (lf 14832722075)) (lf 3277083)) (node (node (lf 253977) (lf 139646433067036) (lf 253977) (lf 253977)) (node (lf 140200551866527) (lf 1022421579084578838) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638257893) (lf 990873288190951444) (lf 15638257893) (lf 15638257893)) (lf 3178833))) (node (node (node (lf 1253521) (lf 8926396444) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 1144009971319881774) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1022435875957178438) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 855787295105073200) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 8926396470) (lf 14026940557) (lf 14026940557)) (node (lf 7583703057) (lf 125356808634426) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726246480931749908) (lf 7674701295563557027852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529086) (lf 882809986878046270) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 32437539397643) (lf 774706000279355420) (lf 32437539397643) (lf 32437539397643)) (node (lf 101716906541208) (lf 1022413881831981068) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641437727) (lf 1153049057485979662) (lf 52232641437727) (lf 52232641437727)) (lf 3309863)) (node (node (lf 99517413499043) (lf 1135033558256893980) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 124807187562532) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 1153018271696814102) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 774706000950558750) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042021443) (lf 1022438072698765348) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958115) (lf 103364160110614) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 10604306462) (lf 1646761) (lf 1646761)) (node (lf 11068532857727317475340) (lf 116559910174766) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132458639373) (lf 990906273875329104) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389566565) (lf 1044938479454978096) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812111379) (lf 954865384510095418) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409704) (lf 9371972912422530613306) (lf 97318457409704) (lf 97318457409704)) (node (lf 121510599237829) (lf 882782499087351820) (lf 121510599237829) (lf 121510599237829)) (node (lf 17181958382) (lf 140750239809598) (lf 17181958382) (lf 17181958382))) (node (node (lf 10671579283) (lf 927828389891653660) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957843482) (lf 1022425976460066828) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859683) (lf 6493947549655459119124) (lf 1859683) (lf 1859683)) (lf 3440943))) (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 10603823134) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630151012419) (lf 124807187660848) (lf 56630151012419) (lf 56630151012419)) (node (lf 8389500973) (lf 1153018271965249562) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 1144008872412823596) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 98963563315252) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 7305550241306580729868) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800679) (lf 8560226095687728234544) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980732527781374738436) (lf 113258624057422) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638579237) (lf 954876378217087054) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775720983) (lf 5682272792713718054926) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 1153042464845299792) (lf 3211529) (lf 3211529))) (node (node (lf 10478164980977407000588) (lf 1144008871808172060) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139100905971885) (lf 936826794463068174) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108474179749) (lf 1153018271562596372) (lf 128108474179749) (lf 128108474179749)) (lf 3440955))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 11543167020) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1022435875017654328) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 7674638258362913259556) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723245044590043142) (lf 98964972421172) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637770711055) (lf 12482723894) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027440272) (lf 675616916227932172) (lf 14027440272) (lf 14027440272)) (node (lf 140753864818904) (lf 8117450199120411656248) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 118207768879251) (lf 117656670568534) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 9371981933915436531796) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691760790363645214744) (lf 1153011674090078222) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195157)) (node (node (lf 87421577519247) (lf 125351036895260) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576148527) (lf 1022431474555158548) (lf 34638576148527) (lf 34638576148527)) (node (lf 1044962122311188646) (lf 7674701299961603538964) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3227975))) (node (node (node (lf 598057) (lf 102263507337244) (lf 598057) (lf 598057)) (node (lf 11745468587) (lf 126455380754476) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 104460249186366) (lf 15638012101) (lf 15638012101)) (node (lf 958547) (lf 8560118003799113007142) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 102263507337270) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 125351842578486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132995625029) (lf 7231952416195958210572) (lf 51132995625029) (lf 51132995625029)) (node (lf 141304224719037) (lf 140750643232836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 729113) (lf 17046683655) (lf 729113) (lf 729113)) (node (lf 34638307581975) (lf 139654889193596) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960373571738) (lf 7674728318260832927758) (lf 120960373571738) (lf 120960373571738)) (lf 3244321)) (node (node (lf 2617548835) (lf 1026937269984591900) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196232862) (lf 124804636852246) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638241449) (lf 6493947550754970746902) (lf 15638241449) (lf 15638241449)) (lf 3375445)))) (node (node (node (node (lf 548871) (lf 3408231) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 7600842271570151194654) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1022418281623388198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859755) (lf 7674737329858134196246) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 783720902222528556) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292621) (lf 126455514972206) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 140752723771472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7852564533) (lf 8117423173124600873008) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013707411) (lf 102263507779642) (lf 12013707411) (lf 12013707411)) (node (lf 97318323159184) (lf 113257214492748) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311307415701) (lf 8117504218126684389388) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114710206) (lf 936856480941473860) (lf 17114710206) (lf 17114710206))) (node (node (lf 12550627475) (lf 1026907583170199580) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 124803965763596) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 693635712783958036) (lf 1876195) (lf 1876195)) (lf 3424565))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 116558836432926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 936845487771353136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484269) (lf 8117504225823265783834) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000834017446539126980612) (lf 95666437718062) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 117659824472116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936862535504150670) (lf 6051198665889813790732) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7986798647) (lf 140749300285488) (lf 7986798647) (lf 7986798647))) (node (node (lf 810731505810817156) (lf 14228168788) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987297813) (lf 13825343566) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 846759202847375374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 1153049062720471132) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 837768490630152220) (lf 4228112411) (lf 4228112411)) (node (lf 138551150149804) (lf 1044959917650018318) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074083391570215076) (lf 7674674278363839266836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3350935))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 927836086473424940) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 104466221916222) (lf 5436416069) (lf 5436416069)) (node (lf 17114718415) (lf 7674674287159932289060) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124955787) (lf 954862085975212084) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510351) (lf 13825065014) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 8117261023746805940236) (lf 5839167571) (lf 5839167571)) (node (lf 140753059381432) (lf 8560226100085774745656) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 7895918115861830975622) (lf 15301927012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 14362214486) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 7674638246268285353998) (lf 14564384969) (lf 14564384969)) (lf 3162391)) (node (node (lf 855771350710796430) (lf 139646432886812) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705583) (lf 1044959918052671508) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498665) (lf 1153025968144105492) (lf 57731273498665) (lf 57731273498665)) (lf 3440973))) (node (node (node (lf 1253511) (lf 117656670355484) (lf 1253511) (lf 1253511)) (node (lf 11745452195) (lf 9371972904725949218860) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 1022431477776384068) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 891803991993270310) (lf 974899) (lf 974899))) (node (node (lf 401425) (lf 117656670355510) (lf 401425) (lf 401425)) (node (lf 3288719405) (lf 139646433361974) (lf 3288719405) (lf 3288719405)) (node (lf 51133264076821) (lf 882808890453426188) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104127525053) (lf 1044949475376562256) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14563877015) (lf 1135032459349426276) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 124807724097604) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 1153030365788028942) (lf 51132995575837) (lf 51132995575837)) (lf 3195173)) (node (node (lf 12013887651) (lf 15301640220) (lf 12013887651) (lf 12013887651)) (node (lf 466993) (lf 1022435873004388378) (lf 466993) (lf 466993)) (node (lf 1007725) (lf 693636812295585814) (lf 1007725) (lf 1007725)) (lf 3178841)))) (node (node (node (node (lf 548883) (lf 3260777) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 8412526032412612132894) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026930679425286276) (lf 1022425978204897318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194661) (lf 1153035863883120662) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 94566926090284) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 8486529190285791756334) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784583) (lf 1044959922884509788) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007253) (lf 8560172052492199690288) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 1089612) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 15301640268) (lf 3959873587) (lf 3959873587)) (node (lf 8117540287063797563540) (lf 8560280119092047478796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3260675) (lf 1153049061109858372) (lf 3260675) (lf 3260675))) (node (node (lf 1946378253) (lf 94561624227868) (lf 1946378253) (lf 1946378253)) (node (lf 855787295844221098) (lf 1022399588314824718) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1876069) (lf 6789140490831622602772) (lf 1876069) (lf 1876069)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 138549069316126) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 140749300326448) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523751535) (lf 1153042461221421082) (lf 8523751535) (lf 8523751535))) (node (node (lf 79174300680324) (lf 11678048302) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (node (lf 17248985273) (lf 140750106329144) (lf 17248985273) (lf 17248985273))) (node (node (lf 954862087250813060) (lf 1026937269984591879) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11363716796102272647188) (lf 117661971955796) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441649815) (lf 1153003977508569102) (lf 119311441649815) (lf 119311441649815)) (lf 3293453)) (node (node (lf 6375596055) (lf 1035926877187244060) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 1022408384810631188) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798886) (lf 1153022669609173012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522881))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 94565516804140) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 124808529936464) (lf 7047094345) (lf 7047094345)) (node (lf 62129856913489) (lf 7674728330355460833316) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7600770206283894702214) (lf 12080685108) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 1035945568885194806) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916739) (lf 7674584201973245181964) (lf 14295916739) (lf 14295916739)) (node (lf 2072701) (lf 1153042463234687032) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 917509) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 15301738596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 977398781112287384) (lf 828740403070435342) (lf 977398781112287384) (lf 977398781112287384)) (lf 3326231)) (node (node (lf 104464276177038) (lf 1144016568389681180) (lf 104464276177038) (lf 104464276177038)) (node (lf 69823216607263) (lf 1022413882503069718) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454227497) (lf 1153030366190682132) (lf 62129454227497) (lf 62129454227497)) (lf 3440975))) (node (node (node (lf 1253509) (lf 125353251864604) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 9371756733043346669614) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 1044959921273897028) (lf 13893197963) (lf 13893197963)) (node (lf 2007267) (lf 8117396151526836600880) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 1105974) (lf 11879456911) (lf 11879456911)) (node (lf 7583703087) (lf 116560715481146) (lf 7583703087) (lf 7583703087)) (node (lf 102762089264516544363790356) (lf 103363489021964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1139544861982818492) (lf 140752253845596) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1269787) (lf 1144040758115811430) (lf 1269787) (lf 1269787)) (node (lf 11511025036863824265240) (lf 1022401787203895308) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353237) (lf 1153040261392826382) (lf 16980353237) (lf 16980353237)) (lf 3162407)) (node (node (lf 88253503491431971867082756) (lf 17046683676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97322144410151951708749891) (lf 1022408385884373028) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 909355) (lf 846773497035620374) (lf 909355) (lf 909355)) (lf 3342681)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1035914782559354910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 1044959919260631078) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 846773497304055834) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 1035922481221517356) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 1144013269854765108) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232104501263) (lf 140753059471464) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980549813) (lf 8560181059691454447664) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 139646903238732) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 17046683724) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834291348) (lf 5682263785514463297550) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 140750776680518) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069837) (lf 963864884028997660) (lf 51129237069837) (lf 51129237069837)) (node (lf 855786745484361882) (lf 1022413881966198798) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076773038304280644) (lf 846773496901402644) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178809))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 9371981904228622581790) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 1022421581366280248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 7674593222366639472676) (lf 7449927759) (lf 7449927759))) (node (node (lf 43433863667727) (lf 95666572230702) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189316623) (lf 1144013269855240244) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226540187664) (lf 8559955859918876213260) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17248887001) (lf 8560145035292481929272) (lf 17248887001) (lf 17248887001))) (node (node (lf 84022336846697872777953286) (lf 14362001413) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995749) (lf 14227996756) (lf 103915996995749) (lf 103915996995749)) (node (lf 118761685827734) (lf 693632414249074702) (lf 118761685827734) (lf 118761685827734)) (lf 3244303)) (node (node (lf 17044242358287) (lf 5100716060) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341879) (lf 124807187431444) (lf 8523341879) (lf 8523341879)) (node (lf 128108608413863) (lf 103364025892884) (lf 128108608413863) (lf 128108608413863)) (lf 3227973))) (node (node (node (lf 598023) (lf 98964972404764) (lf 598023) (lf 598023)) (node (lf 3959791659) (lf 954857686519414828) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 127558584074344) (lf 14564270279) (lf 14564270279)) (node (lf 111225344864161882050265136) (lf 7674638259462424887334) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1187857) (lf 1026919680147488820) (lf 1187857) (lf 1187857)) (node (lf 131404458746023) (lf 917558) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 7674638245168773726220) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065690716) (lf 104466221875262) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 204821) (lf 16912523388) (lf 204821) (lf 204821)) (node (lf 31339772796951) (lf 138553901154406) (lf 31339772796951) (lf 31339772796951)) (node (lf 14161633435) (lf 140750105985038) (lf 14161633435) (lf 14161633435)) (lf 3490077)) (node (node (lf 253969) (lf 13825064988) (lf 253969) (lf 253969)) (node (lf 140200551768223) (lf 1022424877619511318) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108608659625) (lf 8560280123490093989908) (lf 128108608659625) (lf 128108608659625)) (lf 3211601))) (node (node (node (lf 1384593) (lf 138547391594524) (lf 1384593) (lf 1384593)) (node (lf 11068262641749675245580) (lf 102266258800686) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 42336231399437) (lf 1022438074980466758) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 882808892869345328) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 138547391594550) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 126456320278586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400518164) (lf 8117423153333391573004) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902398014) (lf 1153030369009254462) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10404098780955983101962) (lf 783713199668314140) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1531963) (lf 1022418279878557708) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 5682272796012252938260) (lf 69825364418591) (lf 69825364418591)) (lf 3375405)) (node (node (lf 125905692565667) (lf 1144040757645852700) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 1022424878559035428) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 7674674279463350894614) (lf 1958125) (lf 1958125)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 94568603549726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 1044959919126413348) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958091) (lf 140750106050582) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 86870344990750) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11068532859376786243596) (lf 117659421818926) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114947140) (lf 1022438075651555408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389566549) (lf 140750106263600) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 1144016568390123578) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134705007239381) (lf 1153029266142167052) (lf 134705007239381) (lf 134705007239381)) (node (lf 140754603065534) (lf 7674737355146901635140) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 102815008776331) (lf 954849988058529820) (lf 102815008776331) (lf 102815008776331)) (node (lf 11585104749883086422042) (lf 1022431474018287628) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 827491) (lf 846761402273316884) (lf 827491) (lf 827491)) (lf 3457327))) (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 113260301500446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687883331) (lf 1022424879364341808) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315497005) (lf 1153022670011826202) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 810743599364210734) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 113261777895476) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 7674485122781442850828) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523800663) (lf 1153035865627951152) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980840614172431630340) (lf 113258758275150) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579221) (lf 117661569302606) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 6124994650483552600078) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 140751447769168) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 95661135872028) (lf 1302559) (lf 1302559)) (node (lf 103916332548268) (lf 1022431474152505358) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074085041039229124) (lf 846777894947979284) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473723))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 1144008871808253996) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 124806918553656) (lf 5436416071) (lf 5436416071)) (node (lf 17114718439) (lf 8117360116132747804708) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938927759) (lf 98965106638900) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 1135009369000722486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912791167120) (lf 6493947545257412608012) (lf 114912791167120) (lf 114912791167120)) (node (lf 140753864818872) (lf 8560172056890246201400) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 118208171548823) (lf 117656804786262) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 1144030862041284692) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549287205854838808) (lf 7674593210272011567118) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3277077)) (node (node (lf 105014032031895) (lf 126450682740764) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148511) (lf 1022435872601735188) (lf 34638576148511) (lf 34638576148511)) (node (lf 1071983720075411622) (lf 8117423157731438084116) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3260743))) (node (node (node (lf 79791760605869320014184452) (lf 8926101532) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 11543642156) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 1044959920871243838) (lf 14564335817) (lf 14564335817)) (node (lf 958515) (lf 1153022670817132582) (lf 958515) (lf 958515))) (node (node (lf 139277) (lf 8926101558) (lf 139277) (lf 139277)) (node (lf 8781505959783715618958) (lf 1144039658134208566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995624981) (lf 7674674273965792755724) (lf 51132995624981) (lf 51132995624981)) (node (lf 141304224653533) (lf 936857586761334854) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5973155865) (lf 17046757502) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 9371981942711529554020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14094516378) (lf 882783598598979598) (lf 14094516378) (lf 14094516378)) (lf 3277089)) (node (node (lf 11208532131) (lf 1144030862041055260) (lf 11208532131) (lf 11208532131)) (node (lf 139650795946142) (lf 124807187480602) (lf 139650795946142) (lf 139650795946142)) (node (lf 1049465172316979368) (lf 7010456384819777716246) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3424615) (lf 155659) (lf 155659)) (node (lf 8412526040113757855876) (lf 95668115193886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115941660810297348) (lf 124807187578918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1663147) (lf 891795195900248086) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 810742499852582956) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059301) (lf 11677859886) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 124809066037336) (lf 1695823) (lf 1695823)) (node (lf 7852433461) (lf 1153025970023153712) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161191059) (lf 1135009369605242938) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 14227767372) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 936825694615896076) (lf 134704738771093) (lf 134704738771093)) (node (lf 17249067261) (lf 1153035866970128452) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550627467) (lf 1035914782559158300) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 1044959917515800588) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892579) (lf 8559982885914686996500) (lf 1892579) (lf 1892579)) (lf 3473717))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 117658348077086) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 1022435874480783408) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 138554371768492) (lf 936833391197290522) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 81000834017453136398098436) (lf 954858787440328750) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486540) (lf 963869283820683316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074416656526) (lf 6493920523659648335884) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7986667575) (lf 1153049059767681072) (lf 7986667575) (lf 7986667575))) (node (node (lf 954846693886673028) (lf 14227767303) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363446580124630417428) (lf 138552290541646) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103367511432038389123694614) (lf 7010438366023221690382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178765) (lf 140753058463838) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 98961147199516) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 140752723230734) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7969822183543728963604) (lf 1892455) (lf 1892455)) (lf 3375425))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 963864884029259820) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 124807321976894) (lf 5973286981) (lf 5973286981)) (node (lf 17114718383) (lf 936852087592583204) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198697611) (lf 954862082686615559) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155303) (lf 14227767350) (lf 105015240155303) (lf 105015240155303)) (node (lf 5704933395) (lf 693631314737446924) (lf 5704933395) (lf 5704933395)) (node (lf 1024123) (lf 1153035866164822072) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 15435874309) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 138552827412566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384921) (lf 792711606051405838) (lf 14564384921) (lf 14564384921)) (lf 3211543)) (node (node (lf 87421510402190) (lf 927843783054671900) (lf 87421510402190) (lf 87421510402190)) (node (lf 69823216705567) (lf 140752723279892) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243913) (lf 8117450179329202356244) (lf 62129454243913) (lf 62129454243913)) (lf 3457357))) (node (node (node (lf 1384583) (lf 1089564) (lf 1384583) (lf 1384583)) (node (lf 12550791339) (lf 9371981911925203976236) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 1022435875822960708) (lf 5302231115) (lf 5302231115)) (node (lf 811091) (lf 936839988267057190) (lf 811091) (lf 811091))) (node (node (lf 663569) (lf 442373) (lf 663569) (lf 663569)) (node (lf 62125695688749) (lf 12482871354) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 891816089708183564) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153060609204256988) (lf 140751448539216) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12416393365) (lf 1144039658604183652) (lf 12416393365) (lf 12416393365)) (node (lf 3825655861) (lf 1022395190134030348) (lf 3825655861) (lf 3825655861)) (node (lf 68725718556701) (lf 936826794127523854) (lf 68725718556701) (lf 68725718556701)) (lf 3227941)) (node (node (lf 8338730055520019054755) (lf 15435874332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926021652528) (lf 1022438072027676698) (lf 175926021652528) (lf 175926021652528)) (node (lf 892971) (lf 8559982887014198624278) (lf 892971) (lf 892971)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 9371756724247253647390) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 936839988602601510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389533805) (lf 1044917583902130198) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 954857687928700972) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 9371972905825460846638) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 140752723869788) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007221) (lf 1153029268558086192) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 1105996) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 15435874380) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406036) (lf 1153042460281896972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293443) (lf 1153035867104346182) (lf 3293443) (lf 3293443))) (node (node (lf 6241361947) (lf 837764092583575580) (lf 6241361947) (lf 6241361947)) (node (lf 855787295844221082) (lf 1022401787338113038) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 64328477483077) (lf 7231862348601457147924) (lf 64328477483077) (lf 64328477483077)) (lf 3408183))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 139648580960286) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 140752723509296) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 1044919782925385754) (lf 7584211023) (lf 7584211023))) (node (node (lf 94567463469188) (lf 1026916381478387758) (lf 94567463469188) (lf 94567463469188)) (node (lf 26941189349415) (lf 139650057355316) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434573) (lf 7674512144379207122956) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443580633) (lf 7231979461982978293816) (lf 16443580633) (lf 16443580633))) (node (node (lf 1237015) (lf 116557158940756) (lf 1237015) (lf 1237015)) (node (lf 103916265447603) (lf 963886876006727764) (lf 103916265447603) (lf 103916265447603)) (node (lf 118211661586583) (lf 6493947546356924235790) (lf 118211661586583) (lf 118211661586583)) (lf 3326221)) (node (node (lf 4228112399) (lf 1135006070465789980) (lf 4228112399) (lf 4228112399)) (node (lf 8523341883) (lf 792714904921833492) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563297027211302) (lf 855787293226024980) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 1135001672419475500) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 124809066807384) (lf 7047159881) (lf 7047159881)) (node (lf 62129454063665) (lf 7674737337554715590692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842263877932630150) (lf 12080021511) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458762415) (lf 117655261069366) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 7674593209172499939340) (lf 14295916691) (lf 14295916691)) (node (lf 14020088513050675347548) (lf 140749837156408) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 204823) (lf 1089648) (lf 204823) (lf 204823)) (node (lf 9002857884217955877012) (lf 138553766936676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832787659) (lf 1153022669206519822) (lf 14832787659) (lf 14832787659)) (lf 3162395)) (node (node (lf 855771350710796430) (lf 622620) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911243935) (lf 1022418280549646358) (lf 105015911243935) (lf 105015911243935)) (node (lf 13282128667113555558440) (lf 8117504222524730900500) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457359))) (node (node (node (lf 1384581) (lf 126452763508764) (lf 1384581) (lf 1384581)) (node (lf 1417261) (lf 837765192095285294) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 140752723673156) (lf 1663171) (lf 1663171)) (node (lf 2007251) (lf 8560118009296671146032) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 125353251864630) (lf 14026940559) (lf 14026940559)) (node (lf 7583703085) (lf 9371900854828492554298) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632852) (lf 1044938477039058956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 17181409374) (lf 2089087) (lf 2089087))) (node (node (lf 32437673631771) (lf 1144040758250029158) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 1022407284762116108) (lf 12416622761) (lf 12416622761)) (node (lf 16913244372) (lf 990869989656068110) (lf 16913244372) (lf 16913244372)) (lf 3211559)) (node (node (lf 88255274378863047984037892) (lf 1144039658134208540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 1022413883442593828) (lf 13356277955) (lf 13356277955)) (node (lf 811051) (lf 7674638250666331865110) (lf 811051) (lf 811051)) (lf 3342685)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 1144001175226859550) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151028807) (lf 140752723427366) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693645) (lf 7674638252865355120666) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 94566926385196) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 102266661453876) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465414) (lf 6493893502061884063756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443547861) (lf 1153030368069730352) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801155093) (lf 13825064965) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 1135032458745249868) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 7674512145478718750734) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 1153049061244076102) (lf 3547567) (lf 3547567))) (node (node (lf 1946329101) (lf 11543085084) (lf 1946329101) (lf 1946329101)) (node (lf 103916399665325) (lf 124807187382286) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280612) (lf 7010555462912068419604) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277113))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 95669054717996) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 1022424879901212728) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449927727) (lf 846773497975144484) (lf 7449927727) (lf 7449927727))) (node (node (lf 81604190059559036492267526) (lf 1135002772535476270) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026184060967) (lf 9372080995515052818484) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027440328) (lf 1153002877862707212) (lf 14027440328) (lf 14027440328)) (node (lf 17248886969) (lf 1153025970560024632) (lf 17248886969) (lf 17248886969))) (node (node (lf 84023517438318590189256710) (lf 14362386518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995733) (lf 138552693194836) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211594469526) (lf 8559982882616152113166) (lf 118211594469526) (lf 118211594469526)) (lf 3260687)) (node (node (lf 52231030431771) (lf 113254932594716) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 1022421578950361108) (lf 4228243487) (lf 4228243487)) (node (lf 131407143297191) (lf 1044938477575929876) (lf 131407143297191) (lf 131407143297191)) (lf 3260741))) (node (node (node (lf 335889) (lf 98959536390151) (lf 335889) (lf 335889)) (node (lf 3959808043) (lf 117659287601196) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 17181728956) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510795824) (lf 8560081975002093977638) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 98964972896308) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 16912449590) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 8117360102938608271372) (lf 1728707) (lf 1728707)) (node (lf 14020088513050675347548) (lf 140750240579646) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410069) (lf 16912539772) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 139653412798566) (lf 34638441930791) (lf 34638441930791)) (node (lf 14765670602) (lf 7231979438893234110478) (lf 14765670602) (lf 14765670602)) (lf 3490079)) (node (node (lf 237585) (lf 113257214492700) (lf 237585) (lf 237585)) (node (lf 105015844126878) (lf 1022425977131155478) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638257865) (lf 1153042460818767892) (lf 15638257865) (lf 15638257865)) (lf 3244369))) (node (node (node (lf 1646737) (lf 139646903238684) (lf 1646737) (lf 1646737)) (node (lf 11068532859376786292772) (lf 9371783754641110941742) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132727140421) (lf 124807858077766) (lf 51132727140421) (lf 51132727140421)) (node (lf 1728691) (lf 936852088397889584) (lf 1728691) (lf 1728691))) (node (node (lf 936845489248256140) (lf 139646903238710) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524526761) (lf 12483166266) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510599237843) (lf 855760901323079692) (lf 121510599237843) (lf 121510599237843)) (node (lf 14093884496544365527102) (lf 8117504245614475083838) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10404224882845128286226) (lf 810734797835190300) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638576050203) (lf 124807187365900) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364353055) (lf 6789077440436839301140) (lf 69825364353055) (lf 69825364353055)) (lf 3440941)) (node (node (lf 125906229436579) (lf 139646433361948) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 1022425978070679588) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 828744801116946454) (lf 1941731) (lf 1941731)) (lf 3342687))))) (node (node (node (node (node (lf 90119) (lf 3506533) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 9371720695450234617886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042086981) (lf 140752723410980) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958059) (lf 7674701301061115166742) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 1134993976442454046) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 963865985285799982) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827885064449117683724) (lf 124808529166416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389566517) (lf 7231979457584931782704) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 9372080998813587701818) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510599237781) (lf 7674737324360576057356) (lf 121510599237781) (lf 121510599237781)) (node (lf 17181958334) (lf 891820484667686980) (lf 17181958334) (lf 17181958334))) (node (node (lf 10671579275) (lf 963857187447488540) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124557991190806554) (lf 1022435872064864268) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 7674539170375017906196) (lf 843875) (lf 843875)) (lf 3309873))) (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 8412643126002923978782) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 936845486160740400) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484325) (lf 990895282450038810) (lf 16980484325) (lf 16980484325))) (node (node (lf 80999653353768227677749252) (lf 95666437537838) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 116560312827956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 639588119208902668) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800631) (lf 1153040263674527792) (lf 8523800631) (lf 8523800631))) (node (node (lf 83418980840616371656237060) (lf 1135020364721520718) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 125358150811726) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 6493929531958414721038) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 1153049061915164752) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 11677319196) (lf 2080595991) (lf 2080595991)) (node (lf 138551150198964) (lf 1022435872199081998) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074085041039229092) (lf 7010591491709087449108) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506491))) (node (node (node (lf 122887) (lf 3506557) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 102266124582956) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 1044959920468590648) (lf 5973286983) (lf 5973286983)) (node (lf 16040911055) (lf 1153018272636338212) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124972175) (lf 837768495663366196) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 1144016568389681206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027391120) (lf 846761401736445964) (lf 14027391120) (lf 14027391120)) (node (lf 140753864687800) (lf 7674737348549831868472) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 118208171532435) (lf 1135024762768031830) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 125358687682646) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549287205720621080) (lf 1153012773601722382) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3293461)) (node (node (lf 105014032031887) (lf 7516635164) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705591) (lf 1022438071625023508) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 855765299369590804) (lf 1908841) (lf 1908841)) (lf 3342663))) (node (node (node (lf 1106053) (lf 113254932381703) (lf 1106053) (lf 1106053)) (node (lf 12550774955) (lf 138550008840236) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 140752723623998) (lf 15638077641) (lf 15638077641)) (node (lf 974947) (lf 140750106181670) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 113258623778870) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 1144040757645852726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1153022669072302092) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224522429) (lf 140750777450566) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10268893333) (lf 1035953267547095140) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 1144039658134306916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1153029266276384782) (lf 1810525) (lf 1810525)) (lf 3326241)) (node (node (lf 12013838499) (lf 14362001436) (lf 12013838499) (lf 12013838499)) (node (lf 516153) (lf 1022424877887946778) (lf 516153) (lf 516153)) (node (lf 909421) (lf 7674539171474529533974) (lf 909421) (lf 909421)) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 9371729702649489375262) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 1022421580158320678) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071986468854513834) (lf 8117504223624242528278) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 9597722763) (lf 94566925910060) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 138550143057966) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784587) (lf 1044959922616074328) (lf 52232238784587) (lf 52232238784587)) (node (lf 2072821) (lf 7674728336952530599984) (lf 2072821) (lf 2072821))) (node (node (lf 10403111059) (lf 1144016568994218042) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 14362001484) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1153035863212032012) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249059068) (lf 990899676470018116) (lf 17249059068) (lf 17249059068))) (node (node (lf 837756402512576650) (lf 86868935032860) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 140752723214348) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859779) (lf 1153006176934510612) (lf 1859779) (lf 1859779)) (lf 3506485))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 125354929586206) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 96763667791920) (lf 118211393151171) (lf 118211393151171)) (node (lf 1957999) (lf 1153035864151556122) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 963865986695086126) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 126455917625396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416623758) (lf 846758103201513484) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17248985321) (lf 936852088934760504) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230218758660702340) (lf 14228185172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716797751741530148) (lf 139651802185806) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311441748167) (lf 8117243010447808053262) (lf 119311441748167) (lf 119311441748167)) (lf 3195149)) (node (node (lf 2080563215) (lf 927840484519739420) (lf 2080563215) (lf 2080563215)) (node (lf 4228341815) (lf 1022399588717477908) (lf 4228341815) (lf 4228341815)) (node (lf 57731273252903) (lf 8117396136133673811988) (lf 57731273252903) (lf 57731273252903)) (lf 3408193))) (node (node (node (lf 1171591) (lf 3408255) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 11543347244) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 124807724630084) (lf 7047028805) (lf 7047028805)) (node (lf 16040714415) (lf 140750106165284) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198828687) (lf 963869285229969460) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 1144030862041055286) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 1153006176397639692) (lf 14430150867) (lf 14430150867)) (node (lf 1040507) (lf 8117540271112959230008) (lf 1040507) (lf 1040507))) (node (node (lf 963857191877664902) (lf 15436128358) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424759972) (lf 139652339056726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368585) (lf 1153018271159943182) (lf 14564368585) (lf 14564368585)) (lf 3227927)) (node (node (lf 104464276209814) (lf 12482723868) (lf 104464276209814) (lf 104464276209814)) (node (lf 69823216672815) (lf 1022401787874983958) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243881) (lf 8560172037099036901396) (lf 62129454243881) (lf 62129454243881)) (lf 3490125))) (node (node (node (lf 1646727) (lf 229383) (lf 1646727) (lf 1646727)) (node (lf 11745452171) (lf 1144008871808729132) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 1022438074846249028) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 7010591507102250238000) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 1089590) (lf 5436219409) (lf 5436219409)) (node (lf 3288719401) (lf 1144016568389828666) (lf 3288719401) (lf 3288719401)) (node (lf 51132995510293) (lf 936852085981970444) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060609204256956) (lf 140751985410136) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 14563877013) (lf 126452763590758) (lf 14563877013) (lf 14563877013)) (node (lf 3825655849) (lf 1022398488668962828) (lf 3825655849) (lf 3825655849)) (node (lf 68725718491165) (lf 1153035863346249742) (lf 68725718491165) (lf 68725718491165)) (lf 3260709)) (node (node (lf 1351717) (lf 917532) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1044959918455324698) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 1153006177068728342) (lf 909411) (lf 909411)) (lf 3227993)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 10603642910) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276495052932) (lf 1022431475763118118) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584194637) (lf 140747555454998) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 11543814188) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 1144009971320356910) (lf 130304007577765) (lf 130304007577765)) (node (lf 61029271347279) (lf 127558583386206) (lf 61029271347279) (lf 61029271347279)) (node (lf 16980549861) (lf 7674737344151785357360) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 8926396492) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 917580) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 140746884366348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3416479) (lf 972886377472131142) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 94563100622876) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844155546) (lf 1022407284896333838) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 64328477483045) (lf 8560027921910960783380) (lf 64328477483045) (lf 64328477483045)) (lf 3424567))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 8486529181489698734110) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 140749300523056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 140747823890458) (lf 7584210991) (lf 7584210991))) (node (node (lf 94567664820356) (lf 1035923580733145134) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941189349391) (lf 9371972909123995729972) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418185) (lf 8117234002149041668108) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443580601) (lf 7674701319752812838968) (lf 16443580601) (lf 16443580601))) (node (node (lf 47832447000599) (lf 1144030862511161428) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 125358553464916) (lf 101716973740197) (lf 101716973740197)) (node (lf 118761685926086) (lf 7010456380421731205134) (lf 118761685926086) (lf 118761685926086)) (lf 3162383)) (node (node (lf 6375596047) (lf 1144013269854748700) (lf 6375596047) (lf 6375596047)) (node (lf 4228309039) (lf 1022413882368851988) (lf 4228309039) (lf 4228309039)) (node (lf 131407277777095) (lf 936852086518841364) (lf 131407277777095) (lf 131407277777095)) (lf 3490115))) (node (node (node (lf 139271) (lf 3539327) (lf 139271) (lf 139271)) (node (lf 1400875) (lf 113261241024556) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 124809335242844) (lf 13490512069) (lf 13490512069)) (node (lf 13577312605488510992464) (lf 6789194543922755797030) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842271574581174406) (lf 1026919680013271092) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403519221903) (lf 15301640246) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761491) (lf 846773496364531724) (lf 1761491) (lf 1761491)) (node (lf 1711436586065756268) (lf 882809993186279486) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410071) (lf 917511) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 139653278580836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832787611) (lf 936852086116188174) (lf 14832787611) (lf 14832787611)) (lf 3244315)) (node (node (lf 253981) (lf 125351037075484) (lf 253981) (lf 253981)) (node (lf 140200551866543) (lf 124807187447830) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282160193960214593576) (lf 1153035863748902932) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490127))) (node (node (node (lf 1646725) (lf 126450682527751) (lf 1646725) (lf 1646725)) (node (lf 26941055131661) (lf 11677384750) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663115) (lf 1022431477910601798) (lf 1663115) (lf 1663115)) (node (lf 2007219) (lf 1153022671488221232) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 126452763508790) (lf 11879456909) (lf 11879456909)) (node (lf 7583703081) (lf 117660227125306) (lf 7583703081) (lf 7583703081)) (node (lf 102762974708232082422267924) (lf 140750105968652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14093884496544902529118) (lf 140753059151976) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 32437539397651) (lf 138547391594608) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416622745) (lf 1022408384273760268) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 140747018584078) (lf 69825364418639) (lf 69825364418639)) (lf 3227943)) (node (node (lf 88255274414891845003001860) (lf 126451354222620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 1022418281489170468) (lf 13624713411) (lf 13624713411)) (node (lf 614443) (lf 792716004097916950) (lf 614443) (lf 614443)) (lf 3162463)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 102265185058846) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687899719) (lf 1022418282294476848) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 8117360110635189665818) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 1135001673023848492) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 9371783757939645825076) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364581849158054887438) (lf 846754804666581004) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16443547829) (lf 8117504237917893689392) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 13825515598) (lf 46732801187861) (lf 46732801187861)) (node (lf 837768498751226002) (lf 1144040757645852748) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232775721043) (lf 666610816484802574) (lf 52232775721043) (lf 52232775721043)) (node (lf 3383707) (lf 972891875030270032) (lf 3383707) (lf 3383707))) (node (node (lf 6241361941) (lf 1035922479140667420) (lf 6241361941) (lf 6241361941)) (node (lf 139100906021045) (lf 1022424877082640398) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076771388835266596) (lf 7674638249566820237332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359035))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 9371729710346070769708) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 1022425979412856888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735119) (lf 7010555471708161441828) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370651179753903570950) (lf 1144009971790233646) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 102259682132022) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912791167120) (lf 846759202713157644) (lf 114912791167120) (lf 114912791167120)) (node (lf 17248755897) (lf 7674728341350577111096) (lf 17248755897) (lf 17248755897))) (node (node (lf 84023517546404981246148614) (lf 14362001415) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 139652204838996) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1153006176531857422) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 52228882882575) (lf 117653515976732) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 1022424877485293588) (lf 8523341871) (lf 8523341871)) (node (lf 1071984270166999238) (lf 140750106034196) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3342661))) (node (node (node (lf 598033) (lf 8925921308) (lf 598033) (lf 598033)) (node (lf 3959775267) (lf 963864885774172204) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 1022424880303865918) (lf 14027399365) (lf 14027399365)) (node (lf 974965) (lf 1153018272770555942) (lf 974965) (lf 974965))) (node (node (lf 139279) (lf 1135006071070359604) (lf 139279) (lf 139279)) (node (lf 8781505959783715651750) (lf 17046683702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 1153018271025725452) (lf 1728659) (lf 1728659)) (node (lf 1711436585663037532) (lf 936856487249707076) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5972893717) (lf 17046683653) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930775) (lf 16912449648) (lf 34638441930775) (lf 34638441930775)) (node (lf 14765670554) (lf 1153025967741452302) (lf 14765670554) (lf 14765670554)) (lf 3178785)) (node (node (lf 1297053187236364304) (lf 1135020364117164060) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 139650796044462) (lf 1022431474689376278) (lf 139650796044462) (lf 139650796044462)) (node (lf 15638257833) (lf 140747421237268) (lf 15638257833) (lf 15638257833)) (lf 3260753))) (node (node (node (lf 1384601) (lf 86870344515614) (lf 1384601) (lf 1384601)) (node (lf 90673421184014633310388236) (lf 11677564974) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1044959921408114758) (lf 44535388872717) (lf 44535388872717)) (node (lf 134155586912434) (lf 990895283926433840) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1204243) (lf 139647037456438) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 138550948364346) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311307530437) (lf 1153025967607234572) (lf 119311307530437) (lf 119311307530437)) (node (lf 115457101795695841518534718) (lf 1153035866567475262) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10404224882845128286218) (lf 86865042718748) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 11585104751532957909034) (lf 1022421578413490188) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1576312102153994270) (lf 7674521155976508391444) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3457325)) (node (node (lf 99517413531813) (lf 1144052852273938460) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 936838889090973732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941707) (lf 855787293360242710) (lf 1941707) (lf 1941707)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p31934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ef40ce8b7ea1430c7c33f509f90ae400a824d0492135426684c8886a13b096c821509b861e0db41b24eb58f0a1e926e0cdc106523ad284cc1d710f51c6638c8670a12f08bc60d507da0fa019284ac2cb05a60e6a849c06520fa02b2848c4c30f5920362ba8f628fa7203441b87d2a11f152429b480590522012846c6390b611c9641a872500c91d9e3f081df0f561d9a82cc4bb20b20192831c06520c607ca845c803106e210a844d0810a89421e0b48084a10b0b3411250838a66074a840c7eb0e9720e43a5482d908220b4338506d83be41b43a7507fa0fe048c3f6874390761d0a83fc44d0a8d41f68358722a0f7040409e472f82d605220bfc17f0e5d41e621d84b0a0ef0d9c4288797906e1e5a417c837105e19c283ac73b0fdf20d43f750738ebe1cde41c8736a0e3077c837c7ef20db20d43b14ac5876a0eec562506b90761cba834c4650d85419e0b886c4a0cb01940fa90638ed61c8a830cf590f29417e223905d8a8e1c9e03287270fe1416682c8724a0b71fbc82cc8350fb9415e02782e68edb20d43b6505581ea02127a0cf4107d9146e0b88084846f08dc0f945138a2619d428d50538c961c2a828c5610c0a1c2a827c6230db51c163268704a06f1ab481b4fc78ae63f1a3f4c8370fd1413607d8084a0971ed43d450498f32203e414880e9f931b441e38fc89097212c3cf86f98d9e1be4335837ea08f17fc2ae5045898620f2821c6d1075e3f22820cff10c1d40fe30c8fda9f9b161c7e6503d8d4618e437b503b81e6034a81cc6090cf2158a81bc13906d140d621385b0a067172432c4ffb88c6021279ccf3507323ce418d8ffaa0631d7c3aac8390ea940be39380649e6b183413882731e691c7e38f877aa05b064c140481b8c661bda2fcc81b0bf140ae09c8e16a0531b3435286faa04f0e6c812c67d06360c747fccff90ac920fe268855c8e2f1c5c41f5023896a1972810c71f107a1b5a80fc26d0c1d407606784aca01340243f4501587ae405237ec6cf0df9406e139818d0731406631f86fc8f5f20fc42087aea02f1a9c37d50158c9a1c2a809c10f02a140461cd900f8cfa157a269c4d309aa00ca3c0c3d90e150c1e7e1878086070c1c03d8302a01b188436a500b8c821b3c35383cf0df1402641b8850a00f11cc23780328dab1b3c36a90059faa400e36786a30c721be22dac5870b691b7e34286de8e0b0f5c38250018492090c2d34fff8b1a16441124f479e8e1bda40bc71f102e17e27fec5f9107a213440b4ffb863a3fe623b847500653fde1d0862b05513fd617a86589fe73f4c4284ff18b1e16440194fef8d4a15dc37b4fed908a1f3641487cc9fd7186425a846d014a12227f4c181030a00ca7f3c6591fcb20fc42088229fc73cfc4104fe1896612b27efc6331fbb1b3c37c4fdb85ea19727ecc58b0d2e189c2d34fd783123d2a7eacfc310951e0e3c18fd3906e20327e8c25d05893f3e12c82ed0589206640c85f89f9b109c2da4fcb81ee0c227e4c31306fd3cc62688f308def1b3c37b4fc78d321bb27e2c25d05e60b127e1c84d10791e1641487849f83088c32482269f7f01943ce8727903e1c9a2dcc3f508710b4602985b905a208921abc04104860794104434d869a19dc1ab4fbd80a609141668222816300f414c80b09f771d0c0bfc83b0ec105f626b855e821b05fc006817c82170434085867e9f730c541c94fb7807e1a4c34a81329f6b19f429b4fb38b7611747cf4fb18b1a16f43074faf83ca081a7d6c69506a13eae2c5858f08253ea6122824305513e7e0298f9e9f4f014c12380849f4b04240954fa387ba19341f04fa1821205b40954f9f844e00c421d4f9d80aa11740424f9b85320c2a7ccc58d0cfd3e5e14f8f8a9f2b0de47c9c69506a93e461a083789f1f04241a2812a9f1b0e2c0c74f8b807a02c23b5c83b0ed53e1e0298f869f13090c02981e5044d3e1e113801b0109001e00780070002019421487210f8320e43e0428383e20a0a7c2c6270d2e1bba7c1c6cf0d4e0f4437f4f818bd21b743e5c83d0efb1c7c3cf882b06fe17d433845e98bd217b4338837f0e3320bc41b87a28917041c09842838ad6101c34480a50b0a167c40187190efa1f2c14185f70915207603c85528e371f3c2fc871b10393dfe32784b09efb152c29b4f7b8306061c0194f7989ae3d342b28f7788ea10e2261c84d0f3d0e1e36783130d4e0e1c7ad86f8897b12f403e84c29eeb11b42444f7384e209cc799cf330ac93dc6217803299ff029467f42838c4a0a0a7a9c5850d16187c7a94f6f823e13d27b6c0b903a13dae18a83549ed3073c16981cc8b4b162c2d24f678e9e20d439d47b384b60e0a38ec71d0f653d9636d85ed06fd3d8e26b8f6188e215727afc4710ac93d7634386230dad3d5e26885628f431b3c7ab871f107a3d3c3d08717109e1bec37e865f0bce1b5a7a7c3810cca3d3a7adc84f1eb321043d04f578d9e1e7c42583810cd61bea141c0a505053d56188837e9ea707c42cf4f51880e3b827a7c3830bda1b5a3ecc73710721f627a6c4711e97135c2b24f498d9e190412c86f91e8f17e44278819908220627a2c3f508ae1a4434984149e870bac32083bf07da1be47a0c7ad1e7f21344254f3d8d321bca79dc71b10a93ce62b1867d07313cde26b855c9e6b158c799c4dd09be00ca798c5730ab93cbe03c807f0615) (ReplayFast.packedGroup 6 0x1b5a895c6490b7d44a60f38204908f047c27c86dd0fce211a893c1e50b4d44961fa8436a2471b5c890d0450701447e322845b08d216fa88ec4cf0a21446e1248222a233042c19c812aa22f189c34b86eca22b116c22e86c2a22720b4427511184da0b9a878c62721e1443e04b80d0a21b1a3c81a84690d8d442e087910982d20522883c2550bc9441610185e4a20709441bc51018e461de410b50ff82da04aa87ec311070143ee18f8029031d43e604b80d8a1ef042c0954ed59daa3aaa7cdc61d1f3543d631186dca1e71a742d250f18d2e169281dc097207543be04b80d2a1d717fc37650e98a7e1b2a849c4711e61423631086daa10b1934381507b8c421b7283cc25d0dba413e8228382841b092c10650358d1e1b1280bc2530bc93f3e08781489f37101c2cd4f9181e6035a7c7c2590bf112ae30284aa9f1b0fd421d4f818c961c0a388c7110e253de602690ea9ecb00d48494f558d9a3e027a7c6cd1ec93d0e02790e88bd7007c83c45e98bd617a279dc6cd1e9d332e3678f42909b1aa481a484180aa3de21c3c3c7070d20ee2c38f3a9073067c66548378da23d5241ac04920f520ce2c3908c9063014c84247b38da21eca11bc039046d20ae366904e905305a41bc48278c6e3f3a40fc6cf202d20560b68f8e902709347c8480981223e32401c0f71f350e0e36883828b3716142cd4121806e04822d8c5870b6107d601c81f483ef00e40fb41f3807207ca205c03b0815102601d8408881b00ec20640ab806a02aa053c035014d02a601a80a8815b00d4056413f809204fa09ec0490279050602481408277012409d4125806e049205ec0470179030602380c0817f011c05f40c3808e030a10cc04b0431086e025821a842f012c10b4127806e049a10ec04b0439048e01b8122885701342154429809a10a2216c04d08591bee36786fa8b67161c2d9480190822002394c84d0e511ffe42688088f2721343c94015903e00523dec81f0f791dbe40f876e8fbf207c409473d903e1cf23e2c81f0fbd1f0e40f87c48f7720d43dd4777906a1dda3a7c8350e9d1ed641a87c28f231ed43c843f38ffe0fca3f3c7ff0fcd1f3e3ff87ce8ebb1ffc3ae475b8ffe1d6a2fcc8290bf11ff641488268f1720dc3c547e5906e1f923fdc83710051eae3d587fc8feb1eac3fa47bf8f561efa3f9c7ab0fe51f863d587e08f8f1eac3e347f78ff620523c3c7fb0f0d1de63fd87788ee31fec3b847b990761ee2388c8390e211ede41c87f68ee720e43b94671906619c2395c8310ce11ca6415867087e71edc1f940658e560192391c72900c91c8639180648e271c8403240158e26005238ac71500294066367901886ff1b441bf43818da20e021c2c6d107091b7636686dc8db71b3436d46ff8d9e1bfa2cec5850b39167e2c2859e850718941414f7780aa3dda86dc04f21b51cbe028872ea077013c81d42d1848a0b427e0c0531f8102c607b80b0a003162c80045b980aa16e27fbc2671fed404e02890129fdf18fc7f74faf84863eba7d0c03f1f413ece1248fb29f4b00fc7d24f9781223e5a111c053044508960298224844f014c113422b80a608aa21dc055087510fe02a843e8873015421c443780aa10da21ec055087908a60298228840f010410340b5807a02d2059c03d016507b62c881ec87ff163c1ff4131807e04c2096c03f025904ae01f812a81ab013c06a40d9809e03622e2c58d0b89122e01f848a829701440a5414d80a205320a8c05102a1053e028814e81af013c06b40d1809e0342069c04f01a502de01e80b6825f00fc097414980a20522099c03f0265169e2c585a68b53162c2d445c38b1a170a2e0c58d0b8116fe2c685be840b0104102420d80820832104c0410411082e020820a8827010c20944118086104220bc043082d105602184148833010c20c4f5d8d9a3d722d5c58b0b55008e02080229fff014c7ff4fab80863eaa7a2c0431e8943b62fd87028e231c4400a50eb81de111482c50e981a2026404dc09b0c1d439e21d858f07fa19fa872c67f0232437a871c60b04e609c433f84db89b2136c01950df8c16437a870cc6118be2ef483fc15f007641fa86fc60901423fc286eceb307d63a1279dc6390b651f5e367863f09421bfc79d87d6a1b7026c06950d9809e014c17050d78d22162c2d386c5049a432286ac61f03e209f26e2cdc500aa14ea76ac3eb1da9434e59685771699389671283eb21a3388c0c98cde9c4b36cc0c88e24a19f14e433a86c6a19b1a4c2a486c6a0f300ac23990789b8b14ec29c83fd087133ee67d819d1b89332e0c8819d1995432e0b581690d8d432636186c502e20de2863c69309a219fa6eccdd9033e068465c4dd99bb20674688402380da008c104509f9466075c4f847a98f521ed484f50218d9a4082861c5870c7a1aac86150c590be15b447450c3842a16ca7e1c6cd1f851e7e480856912051c7e38f879ea1831a0c30d86d78d9a1b5a85fc3bb076a238a802c3c1200942f63c6877f90521dfa85dc3bb111d42e63cb8842a16f109c63e50b5807e0104859c6951ed542c643f81d710bd42be12e90428db31b3436c4f5584ba3d52856c2890c1d3f0e36b884b9f86212a3eac8290fa9331e0c8819d198d4086810879ea157212438e83eca00b1b3480286d6a0ff13b483f50a98a5e19fa853c20f05bd42960eb8886a147)) (q (ReplayFast.packedGroup 6 0x34846b38d5506ae350c194859911b14ab60268d6b175a4ab40b5853324694ad623884aca55b01346b58bad256a4adc956804d1ad6012c9538d46a56f14d433f52b58096351c95a804d1ad607a49538226a56b091412392b39a9e0fac6aa52b18ec21d0c09052ad8096351c02692ad1ad53e7e040807f1f3d4ab67d992ad255f05a436552ad829a3ecc01686cb2557091c11352a9820e059c0a652a78b761b0a952c1e504094a8e1048357049e1702950c31b04e20e4a88dc5c5223616fa94fc16f1f490756028804f03a94a760c4902525314a6e7b98398a53306241cd8f738c1a3dca403c407100d4a5e3538fdca52b00b410452938d1e4662948c39f231546462679190a51f1a3c377484d8b0e2132946c64b0f014a2e3fe8ff4a51344c47f28ff4a50f0bd461a5285805a088a3b4c23b0ed14a0e0b4814ea50321143fe8656a4ff44b47ee527d83f2492a93dc4350a6d49e67eb81890c1a0e6a93bd12d0ded49d62b98f3ca4e7412c42b8fdca4e306247af526f87763f72936c5c90c623fd2935cfdd0be60dfa13ec2f504f93fd630c8ff4a3af475c1878790a4d344d420883f50a6d201e2cd84850f9e201a933c463083149962318412a4c717643645261884e3fbc2bb88530faa127292fc70d0e0549763868f80a4b70dac29f86c6a12342441f6525985ea0fb292bc4d10abd495612d837ea4a7096c4c852518b8e0ba432c524f88ea104a920c2e924814936924856f14fd492e18a8f6b069e05b409652498c2a1b6a923c2030c520aa2922cf3f1fb9490e7f186f6a48307bc154523f88e220fa91ec4d70cfd45ce31491728227044c397523b897a131c07a84b08227044408984db8d6a19fa0a1c02d004e050c26d52398586085a91bc1690d7248d60a692338226044433f5231811e03c4059473f8f8e1cfa917c4ed245b0404092476781da1d9c25c506588860fc409190650811169e31485a6a457039401a804902021c843a18786815b06740564787833a048a3a9c1030322048a257c7c70ea512ae25584ae8e47191438542fb8e461e1c17d4ac7877e0ec41db8ac68ed3012c01c81e30b9a08643b987690e2617440fa47bf88121efc39a522981f6131a913c4c71d49489607c84c4a33f01fc8cf52238276004410b47098c9a0f6c38450658f7e1d22796c6551e59173601c85cd0b924192910c4d70a6d487e40982aaa43b1724205521b821e1cba90cc507242f46fc096869502153f9e30a8fe6a42b1124392521381f61314908c0830611483e30a920d8d0e1b5a905c5ff0c1a0aa234dc62b0d361bca0abc239007201240ab902ea413154c349867e8a1313fc284867ea40f009420852058a0e14042ae5203822a19fa900c101024547fe0f382088ee30cfc09547478486088a399c50b0259018e030805f00c607cc3b887470e6647f6090800d014d47ee299814ca3f31a442d351f78a3a154a8fac10902591fe639e87f8a3e7024405951f1a0d61ce28f7c6290c1e0a3c2d351ed824246cc09e40c1811203028f5c50702591d5e082817b027a1d3c3ab51e98116029c8f3c17b0eaa1cb2069c08f01e2034a37ccf3f09861be28f2c6d123c617e43d288530df1478e333866f23c33f748efcf5b06fd477607c80b2a3b7092c1044fe79fce1b728d8d007236147661268206a3af0c3c1b6832e9ff7010c7fd505988a203b482c51d5a116166a8e9c66b06fd474604680bea39f1d3c09d4d95806e00ec01c8d949833114464447f798f230642d78c8e8baf1c8c3fb85d6a39b135c29c51cb8c461a1436b47ab8f561d4a26dc4db0a71211e3438846a3931a8c8018ff31065471e08c8032a38b09741634f8d88ae3e328e1c1e303e5470614a8206a28f0e648a38394a377099c8dd9198a37f05bc09951bd84ce0e5a8ddc677073146e67ea86daa36f0c741cc51b5824246ce3a1874ca363191c30751af81e202da8d6c78b066146ae3c591a98d1a469e1b6830f234b047c198519b8772466a8d1c23b205d468634086d88b3f18742cf519f80f20c222a1d02f0a8546763208a8ca33704e435691948a871fc42a150e3a1c60e4a8ccc62b07421bba8cbc10f029546561b6830f06cd464e31586eea3231a8433f518f8c8e10d42df43d387a6190437e518d8d0a1b628c5c69b0ddd462634786c6a30f098c171518584c6183a8c1c1f1065d294e3108a528b3f101c2cf518183ae27ba8bfc38d0cfd45f636e8fd50df545ee34f85a4a0031a4480050f58d0e43d28bcc621162d2aa63438685155145de34386dca2eb059c0a451738406169a8b8c2150589294e3118a52a2df3fcc861516d8b0e1aac4174f8f8c863e3a8b5c273072d45a62e385c0a2cf1a1c36c47298e5220f28b2c7250e7540de1899036a2c71834156516186260e028afc16b029d1e463c88670a083091c1144391831a062c1c89040a2bb01f4209515b8d2614528acc4cf0a29455e03c84c6a2ab05d41c05153862a0d4289dc57d22754546150860ea29f080c8a6c6290b55452e1c583e0a2930c5433f514784da0f928a2c84f0e2e1b728a1c61b0d061b728a0c2671f7144fe138827309a544f60fc82a8a2770f0480c51398bb21b0a89bcf310bfe3f1a89ac3f9082144ce3228702a263188c36b5009a01214aa893c5c7083616fa800c5d90b8716fc2e185fb0c9240048938222a25f1344288512d9faa) (ReplayFast.packedGroup 6 0x19ec31586730f521bbc38686f30c16162c2c685910b1e0abc15692f517b2092c1a882270d7a4afc33c867b023203fc0c58183177920062ce88011015077697c931f03ba40bc3a28bbb189e31549178bd6815b03940565327852a4c4a95fc573082d42de4f389ed13b6109c85b51c98c5619cc3d486ef0de615cc339932726564afc8e4532b8c164c643048679055e31842b253278c164c6433d86730d7a3e7c096835125a62f649848c6125fe26c295fc131025a0d140b786c8a393182433c8c5b0aca182c98c858b0b1a318497a90e0a22b025c7f850e1a22a27aa85bc9f313d627b488a91c898c34bcc85b4bd98c164c9a5dec3e1177a438456f83af16012ef698f8bbd18ca2dfc62f8c61181e2f6422784ed257d43866a390e0a6134c2461c4b318c0618242548bb3183e311c6208c3f188a1954598532981be2e92993c2af23b60ab2992c50726194c8e0a99321820204ea982c46524514c069808c730896322284bd305212e301298fc16302b62f1298ed02f0e8a048a98dcbe503262df298cc041007a0aba987c60b0cf6162c2c88673055a0aa4874930ea62f039498ac08b014d4c4e61c83eb1845476e2c5859123b54c462308412a61f0d44104530d82ce041c096530b87b61c2a984cbbb06522fe2983c0f511994c1611d823517e54c0e01d803917f54c06229844f18d5418e0f19062a5ff2eec0c88be4824f049c39052fd81ca03b45c251fd8e8647f2093c743024d4bee2878416a5f300dc01d8bbea5ef0b4c18452f596fa06745dd52f3803e01a405952ed8c06182425492ed17914bc61a2925ea5df012c0238b98a59b023c06a4c318caa4b325d9cbb3186208c460d4bb3847e08d46044baf97962f0c5db8bb3175e2ef432a836315b53de63a8813c9663124c01b858d166230240ad8f78a5db16345e58bc3176e2ecc32a8bc11663124c2d78b30a5d706445f352e98bf21e941c252e7827a42042a052e5821204c202dc16700b505fe0bf81dea4bf162c2c8925ea5c7130c3c452e1988230f423f8b7aa5bf129c21c52dd82aa04f296dc04d00922f7296cc3eb18494b5e33c8538a5ab16342c88226a5a7162c2c8824f04114b4612782aaa59f162c2c69107202e4ae2966c2bb05f54b2e18983af218609744058f5906fd412635583b72186085482452c988be104a874c03f21d12d160b681329687117c9604b418b1616345a08b450b922d0a6a1c84f1eb20e023d4cd430f521b9c6b94bc7a5922e240ce8bc6a593067c0d08b6ea58f3e7c3644d47876a351a962cc4707d630c295ecbf70b3230f28b9d173171206740c98bc7253e2fb28b9c1a1032a067c5b9929f16dd44564f685c913dd3df6649819522e51ea67be87a9076a319a834d01721911ea61d186030c1223643d480770106443441492c5222a41a425492bca0d319cc2339068a22b19cc88a52c58cf2152c29c52bd9932236430486790aca4af49568a2d258715dc51252ad830e4ab295ec57b257715f459248d98c06182433c858d00a2013c02a89510a7a12c44a088d912411ea637a83a107c20e8c2c5859125761ea492fc24d04111ea695e92bb075a19cc31586ed0746162c2c691070d8605c43d4925f17991ea6315860b0f520aaa960c0f9098d1ea601e83a30f5226c40c88bf101224ab60c18ff08f533df431587a90b1a27b408f8fc716711ea618892ad0f520e0295ed2bb0ce60e8c12892bd21914afe11a922aa57b162c2c69106a577162c2c690350bca4aec81a525f8a0e04ca7bec3a124be3df481a910d255e4aee12992b998920fac61a52af8b1616342f24f7d875a3df2646cc7d191a14945f14f7d8b162be42c68afb0cf22bf42e48c9b193247243609107083632447be852115ed497e1d08c671a8f0eec5614d438742180c6a1925f1601350e6a38d4313e5351e6a392ad82e648de30486790ac9351e301925f1a8d47ee12a83789a8f351c6b9517397de324c0cf81a117962e34874c109216f02447f84f9f8b161634040807f0bc935ce30486790ab9351e3738bf10dce0e8c55a83110c56351c87e83e907ce30d462482991f422e3c0ce8bcc9a8f162c5ab8ab50d1619cc3d1878b1a8e0cc41b586c7179a355628391be9a8f047c7e38b3e9a87180c92f493382e6158a46cc577216d233604780b28fe71b9c2ae45bb81f61312092c69f22e5002e0248d33175a01340258d6b1a8e04942dd800b0d861b1429992368e9307a418f46a18c521692092c04b1a8e01346b58bad024a089c01681e900164adc7cf814c80171a4c00545bd82d647ea092c04d1ad6020c03f81251ae614cc21d802f029904960258d47048e0924874405b820e04aa02cc6a1256e0ce4866400ba55a01346b5800b1e8a359a005c8d91a4201346b585bd0a6635cc28e92ad0096351c2768059119a002c2c983571a8616641948d790d6e355202cc4ed0a3a002402c805b064204943a487f30a812366956869509151ef61fa84148017002c02c805b0a8210343de87f08b7b4ab40258d47009a35ac7d98d7911b235cc49980810106053401681070b7a089a499c8d91ae601346b5804b1a8e3ecc6bc8933255e0532499d2ad009a35ac017802d020e10ec2decd21009a35ac0258d470b7a1a547a286912546359c6a184ed0b3224ca46cc04d1ad6012c6a38fb31af24ab40b5814d020e1a547a286b90d22))) (q (q (ReplayFast.packedGroup 6 0x40b27fcc67d06323fe2816c2eb20594fc62af856109be4fbe23b8032a7db137423a855ca23700cc02a911aa7d700c41fe911aa7d307e40f653e78cf2183a974c25d0c7a1b4497453e58c660bd434d53e385d6096486a53e184ba43048229042a7bf1b5c41e84c3076a1a9c82185f324fd4f4641e85f327a14ed622e8436a0670bcc81953a7805209945de48018c2617244009254a73f48348228836a4ab17248615155862245523acc31124a9005600a87588b9b173c2e652098b1a48228d8c58d2361451630a9144a25b1854896538d836a4e7a7ddc15b1f751ed607487b4a68705b49a1530f8bfa4c3a002c04d000947be2c591eea0b3058c82c50e780aa439a939c6a724e54e2e30a93a6a0db04148365379820a4e2a930c15526f1050e0398142a45705549155175820e45d28f1c63f24c117be2f791e2a237191488d52978c664a5a8bdc44722f54c9e0ae9326a67f038c9c6533581c64cd299cc0e326714cae22b933e98c305649954787807a31822c4c15b0f0d0fce2c483f2852b03dc14a534588ba4ed298bc24d26891cce0b78732a38708bc8e14bd98bfa2f62966c193262d213631d884ca3770e848dd40c181ba03028e0c24b2381294e30a8a5290771a8c41d483582a620d2419c6a3106520c61228830902b00fc40a480384a2200a005c04700151ef622b87bca29f03c4966469f8d3e453a892c457224916e622b85b89f5f01047d753dd8c9e033c1735273878e49cc7e453db85e64f526a9c1af0366354a9ecc2f32156483a8a2d145252d4ece18c93b2a25b44b494b4da5833a36929ebcb3b0c2e2c329eac3b121224cb29e9d04b10921b629e8c4c306fd462e1d1918a8bcf179c2f691e08a37094428d429584960a54185434982da04cc1a48346a79f03e405b53cd8d3a16a29e5c1c321dd45ee290849308510816102917b040d4f26041807d061507d611a859903c607d29e3c5ff09594f160b28724a78703dc9cc47d981ba022424c93390fb212e29e0c6070c1a12c29dfc0f923e54ef60d48baea77717ec30382a8a773027c04e860ea76f140c9b953b58b6e129421c53b3862e00ca9d8c5b70c1d1d1e0f2874699c30fd467053af81ea12fa971c311265a4b8c19853ad9e66062c01953ab862e0c6480353a988da12129d3c2f522624e967f2865ca747163c2c686790a6e4e8622c8438a73f037c39d83bf01850b9639b874b017e003409d42dd85ca181c16e539d8c6e0b1a9cdc84f1eb2458220ac58f0b1610529ccc0911f154a6633e9298a1a73c7c4f0856913a93c7e2b7856d16190e1e12e83869e2f434c5b14d719ae23c7c24a8f16a6c305ec3aa8740a6430404990534f88960fc42499360a403054c90047b5a69e124c3da47598eb205ea9cbc437267a10ea147c28f0c1d4e561f8936ea727124c9b753918076112c817417f82fe02a29c7c45b01094e360469334a717064c045803501da05540d380490e261d540bd53898d72042a9c3d02f0fe215129c2c7c108594e0e16c910ea70340bc3b281dea6ff119425f537d8d6248ca9bdc37921b94de60c881a703bd47de27091f6a407065c04580e920fa4d6208bc11724050ac62318410854f0a9c30082b0a6ef12bc21552b1a562077a9bac2050d4208229b9c3f508ae10429b8c4610aa54d66074847f01511f6e04580a88f6b1f743ed87b520d64d649b7c445085141b60aa81a720da04f2990c15323664c829b6c24706f14dae044936981ba02fa9b3d23302954d9622d8436a6c7043c0a653618a5210a29afc24f1f394d7608385bca6b7041c0a65359801e02a29abc10923d548560269214a6ab00640108084a6a7079c18f5351802e007c0424fb79f6e04b21a3c10b02590cde1a383370cfd4d3e2228493097147f683591fc8f7f004c00684830f7e02a29a6c48301514d2e0958fb79f6e042a9a4c50308214d1e23384c6a68b0cdc1045343825e0ce41a4867ea68306cc96e533f87ea3e3421b933d8c8e170287fc34321fd1d4e0ad8752a6770d0c7d04093812602543075339893206dc05f5337858602f2952c24325494cd624a80be837706ec8e8531d806e4c72999c1c7221d4cc614d83028e67042439946f18d321bc28cbc16b232d4cbe23284c6a65b0ec441b506587b6088a37cc3b504b61be234dc6a707760db47a08fdc87f30e8c34d42d787f2105a165c2cb05ae183a0ccc103033213bc832532b8a4a04f2993c10306520482142c0310862089213dc27b0bda0a12837c1df20de150295fc03902b2012422a91a2a45f055408281a720da04ea8f5c16f23d5207603e881c83ef08bc0f181f6a3d3133c2a486930a2d46ce8d98122800b1f0c817800508513eee0ef8fbb0245472601d844d205d338622f850f08212ebe04680bc8f5333841f38ce883bb09d43d491c901fe07740848107175e4c6c5f28b7d17ae069c07291e8975f077431587a92392009c5d7860b177a0d149934bbd85520abc5ddc0f70165077631587a92392009c5d786730dde19ec0ee86bf06a12ebe305858b0b222f64059807b01ee082415441dda392182433c81dd021e15920eed31f239203fc010862b0ce61ea4377870d0cf2182c33d858b0b1a16442c78119177647cc03e807b01b603dc07880f908261794154930f25f24c0492f8321044e062c0c18bb325de0f848178baf0e8a07740904bbba392) (ReplayFast.packedGroup 6 0x54860b4814ca28b18cc8a2551f84ba544a8e5c25b239641141bf4fb9873e3ee430092909bfb11b46fe527b886a49ec90d853ca4f306248129278aa3b2a348f0c3cb0c8209748f0551ba772063aa8cc6190c2e293aa8bc0cf0c9e407430682e2aa2b1c2c3028f36aa27190c2368816a2cf15b48b355118c0e0ab29f7d3ed27de1572a87cf3f098649aa2dac6390b69413e82786d8aa1b09741c2550b8c2617e2974c58725d15426339858b1f5e0d3aa83cb19165a12d45af54f3a9e62a82a82c56920f5540e3848fa2aa03079c33f54ff93e6075c51a54fd8c8a2d623d0c3b50f4153ee306847508ee4c6401954f98e0e1c0c1c594f78c0a3d2aa7ac4d70dce1b8c8bf817ca9e72ac425a8aa4a9e302d4a0180950ac553be0c4817c8f571eac2bf4fa38e0e3e8c38154ed9e6e05f4304847728b153ae37c877aa9d32754a61c40713d552e6a5c94c31601539e021803f1aa5539619d867ea9c7117c254517184b20bac8b85433831250cc7eb54d185ea5342a70cb190ad627c2a6fcb1b16ae27cc1418ab4a9bb135c29c81c5292352447a554dba79e4ad2a6cc041007e0d529fcc16727f1535e1dd89c0a9ab0efc96154d3a9422994a68c2eb1519533e0c49406a99b08542da54cb9eb61caa338c6cf0ce153262f393dea94f1b447ac94a6a58719047ee52bba57615ec96152bba57628b2a63c6330c2a49fa922d245107953162b686d8a05b096481654c3a9720f0450f54c185e628322fac7a30be919c62f78671105e412c2fac85124d517be2fa85eea97f0efc53d54bd83a6073c04b80d4a7a74f4c41b54bb836e356aa5cc3b5076628d2a5bceef1dc613b46df54b58c4649faa59d14f039952c61d88a90a03f193480f54af831a062c7f854ad862a50c2908c07d242152ae6ee819d1a2952a677a8d5b037e3812a46d48d073550c61ec81892861529ea42882ca94b132c2f454a3880e2be2a50c2f505e628f28dac10102a646d28d3c3db20a51e461878791234d527e32285bea30b18ac0ee9184a8470bcca11549d88c2106238dc71b2751526e17986370cb9526602180410b554c2e326930aa56306449585497a4624ad2a4ac4d70bfe1592211c4230e21524e12c82eb1c051f2e25984888bd31b341d783130d5a17a43e586d6a9233fe4a47c6090cfd51c6189868528e1523613383aa9ff30c5c7fc548ba76619faa44c1750e55511e34286cd288d521e0b0817ea88f132ca2354858bea19bc1bf5471899651c29ffc5c72905088611093fe872f0e6c1cb83150755520e1b586c89ce7496473954818cea1b22a3fc4b528fb101c9d4547b8c9e12b22d0c5a10c5951e613683d5072d29ae53585c914d951de33b86c893b315a42b689d8a8eb4114898547388da17e27dfcfbf06e551868e8816128c151c63568f54a8df096c17a87b303265032a36c05300aa1712a35c60d055551a6179863728a606a48e2525987ce3a2a3d7d1310f5e4962a33c0bf28cb41cc0ef417f811603940c9817ea36b46d409d52b18206056c95854638fba1eec205546188a64592a2fc6350cb1511e2c394468ef3042c09847158ef21c52a2ec4710ac1428601780312141516e25a93a8a8b3045c0c7545788e24072a2ac47708ea4ecc01981f9069d514e1d8825d0705514606280fc8e570ebc8b044f189e21f9c395544fa4620732a25c6352895513632784710c1d512e25a8656a893080c158802b177945a61d88e78904f18dc3c287fd104e45a47fa54478d5220ba3c1c2c50f0616caa22c7850ffa0b1432c9169841e45a2848c25d05e642441bf54438b8e04929f4c31727d1510632285c09b5f12cc95a4dad88c210426a9cdad1aa636ba9f4c26527d150fe256943d8bfe1834157542784c6162c314869f284e0ac2a1dc041007a0a9aa1cc4ad08d617e2a1bc4790cb93b06015802f031d0ac634f82b102492c7630b86131639380e0528625050133c66dc819d19e137f631285f89b5b36bc27584ef1d8136a66ac8e031a5706dc6954d59836606bc6ac4d539b5213a46d64d299aa637f40db8d28a86b05b48fa542f84ce0c541ce8398a2830e748a050238c6a408a7b9cf73285d50ce3068398a8630e6c303870aa85f40941cc542d812602caa15cbbd01220abaa14c4ef1b61509e1fb860ea84b03dc05b541187ee105a70fce1f033e5042a11c6370cb150862ec85c0a83f0fdc20853fb87aa4fea70dccd70326386a800c6910bb2400467dd3730b5132c667d819f034232c2a08c1951b05387e6d081911c3d2a5e54b941114dd50760b7812e886701542198032a83719f4a0cc70b0c0a1592a0bc7ff10414f9e129830a952f0bd41758a969d9f4f9c2ae4daf9d9e36bc2768ec2a82b014402781d2a82703ec1855011a02218342b0541185e628faa07c67d071a158a397cfb50e5e14f2a06c6190501502e03f8247025a0d4a813cf73204d40a61e0857b20514076327901ca8130eec94b540784da0f541cd540599ee38a4a01c091016950067fa8817104144f612e8313042a1e661b282c50f0a1e6257ac26522792b3e0b4814a95832b041da83af159d2b0657a83bb15814ffe32482df24a217029fec5c70cb14fee1368fb8a537031c25540d983124a6a04cd0f901b202641cc53f9820e052a941d283029e059c1a853f78d4e3cfc26193f59fba17cc82153f38c361a0c2ce502d8c3e)) (q (ReplayFast.packedGroup 6 0x62452981d512aa4a72529cafd07aa294c0c48b591552213c38b895512b2409452d4aa9951a402c56d4a5b94b62cac2bb8b4b29de54fc2b391a094b70624a2e8f5f0ace134452d4aa389a23d7a529c1891552157c2b3895512b23dcc81383ad2006213c38b86d90db61a1c3108a53073a2a8a554caa909ae1344588929916161a14591857716694a664a2857712492c464a1857712452c2e26b8aa90c721a8c94c83ad24fe1884585857716212aa60c4945d1ebe159c2689621075a400c427871714b71b6436d8aa90d0a188ca178a5aac4306247af81d512aa4a62b0ec3a7055d50c6a18961d2301587e34885d919f558761ec8afcac3715242ba56199ee64094374948ea4fb3fc434a867f09ba134493e8032a86350c48c0d181146150c657e941b8312506ca185467833a0224a33561787d23b729c7c055271d585610a8fcd1016584e7ac90aeac2318ac379554f86f60f72a95c4d708e2553ca954759876a1d62b07c63d2be558363208fc2ac171a348d25609878e51c281bc3c5206d33a60ce8ce8ac0f192c258560588b210eaa9ec3110d0e54f2b01c6a50af61bfaabfc6650dad3f363548fcca9171a5430484772915523ea478564a9231a5426b9490aa5b132c3528670aa171aaca9650218b0a542a7fec6192afe09f27aac5850c363ff4860466f907a1b6a336d0210709199e33686610cce19bc7aa5601a096212436d55d784ba575a9a3c0f9268d57fe996958f284557f6a82908b0b3d57ee2b3923eabf31a0c9ef51df876a3f0e7e195f90cca477aafccfdd0cbe3f0aafbc3c7252d45561d99154abeb185436b526b90aa1e9c18986a724d54ed62e285c107f64ed2af9c3c3215e085475a82c4abe3093c1034271863609c41cd4093812602c2af7c40f0a313f3631d8fccabdb11d41ff51b782624b948db51778ade18848bb53d9876e4f621e8c3d124fd550e0488032a7a30ed42f3954327a21b5aaf5c695008200fc1a943558d2a0d3c1a4835494030bd4500540b8486502a67dc645293e33ec2e05045a08a55caaf4c7fd2845579e0259062abcb05d44f055e38f66411486055dd88ba10e2a8fc6d12a3d1746aee8f9a860f18dc2e88047060d578674a85991c8d553e32384352a9e070c25855df876a49faaeed08b2a09576e1e79144a5174a2c42955d98776207aaebc3c90705474e07b91f28be71bf437d85f323a50f4e42983d29f9318345de47198d9e0c4c38c8fc8abab19ac8914fed8c2615a42038fed2a09574e31986fc860f097417990c1060e0b1aae8c5c910993fb67f6945aab9f15d47b045d185e618dc36686130b0a0ec412e90c1108a20f442487850ffa17e4261871d1fa24714a4d942328a60fb411a80e3092217448e8816122c9532635394c8ab9b0624a1755cb809a012c2da55c99fc63f72ae3c6930d8d571632584a8ab8712a4ae0c45b087556fe1799022ab7b100428850198afa4062addcd77035e385aadcc4712af556de17a9022ab6b12f47924f6f8d1a3dbaad9c56f0db556c6135944cab5f0c3c346882cab5b171c7cd526f8d4e49baad5c7170db556a626785490a71569e1b693d8ab4b033c2388f7b085e3dfa831c22f20c5488e3a787772445568e04480bca7870a649e155a18aae19faacfc68f0dd956767538da309da3a52ac4c3a12b1128561dc8a149d7b0fa475e559b816a02dca019425004e01e40958e1eab3303dc1854273816a500c1398398ab2f009c03c812aa7e74fcc8459142ab2b07bc2e38fd8ab2715cc1fc507da0fa4b32ac8c2f90ed1563e3fe87a4a5cf4b9c0018542ab1b040498e5475a8ea4272a84c67b2a11531634294c4828701ac0a1554d8d4a55322cfc6890b3d16d635185b4aa0b1a14a824f9b8d123e6aac5c61516394c5e0f39316ab1318ac79e5587a97a03cc0e9552d862654b4857525384ba494a67dc74719f5561679b8f631eed560e3139498ab0305cca93557f8e3e0dfaabed403016a11dc7a5557b819e3dfa38dc46d0e3555e633f853d1f6a05acabbd233029155d620085c721e147b608091ecaae709741bf50238c2e408a890d1210db155c679885ff1e791eae3d59340aadf0fd4209556d8d3a1a82ab5c12516a955a606380fcaacf51747af84d10ae95596319865694ab185c52a52e782b24b9a928c04b00920da2923c12524a2491aab1c2a9055a07e401994fb0122158aa39c62128e555862098518aabf0f7c0e8555d88e612b2aadc4010a31462e315918aaaab193caaa555988aa1c927bac0a50c4a3dd2aabc5b90a2d555606782e0aaa705ccaa8c57324ad553e21a853ca1d7157c2b0867521d5553631f85770dfd532618983c72991139627284e31ba1552e13182e0aa9319242e04287850e0a5c30744f18b0a101c27843878c820e1aaa3c25905da380aa7bd4f70e05551612e80a505da0dfc38f940caa87179c93f55418c9e4612a9fc58d24794ea620093a882a315b44f7411182220542a9ec37f208a1b72a9dc569228954e6319912caa6f185436e524b862a0d54084924a84ff185c176943704fd54d62c28729228554ce21783feaa6318cc31f8b2aa35b46b442145c38b4a4dcc2e1552f84b649caa96c2150f461e5c1b254dfa9be29a2893c46d0cae449c24e552b89ae49ec7a65529a46605427eacfd51fdd549e2ba817c844309ac11055258ada4512a91c56d28e1) (ReplayFast.packedGroup 6 0xd644b98c4d072223044fd867303ba03bc33d858b12ea0d3cb11931292eb2a7c5208ab7213a1e9455d87fd24d923060778c391182165e1b68ab4872303bc61c859706da03bc460867b0c160e6461c89750c0618242fe88e10721230633d860b073230e44ba858d0ce657ac1a7835113b23e24460459793f6165c5eb80ef187225d42c5858d0b220f840d281c503922f949898b9d011a20c406f8c0d017a1cec3b68a6d156e2af454f91db0d062fe4a3a91c294db19ec2c585910ce657ac1a783512382589a2cbc9fb01de30e4305867b0b1617f42c685910ce60d8460682271f1209247d4834f17f2316c5208ab7157a2a7c2cb947493f703bc1b68c3892eb01440298c1892e716344b9897501de19ec2c585910ce630e4626836d15720d3c1a88f89181a0d845eb9175020e07140e493132382437a460d17518310d662c68591056608ac46083df181e08540778c3b17fa0d64ab987a50efe2d945b481dd14da27eca498b1e96cb16342c882b3045623041ef8c0f0b1608545b293e117f928ee1b681f117ed230691b858d0b220acc11588c1181e0e2c60648c185661634460821512e6276451d81d713f530761c5923698332f5c1b08c0c97fb2bec10a8a7c97971aac31e83c322792d9e040808306f1257e22b8faa8fef2d5c2e48b6089db162c2c7931081df162c2c784ed262213b42c5858f01de115c20947278e4e11542298c808e4f306464740ef81de16345ae40ef89da29ac077858b0b1e1fdc5e5872725922ff2393ca6b01de2d9c84b84ed0b16163c20b8447009a13840b180ed0a8e257c3934c178b16163c9644bfd991216bc60b4bcb89da162c2c7841716ce2ff401c80ef18fe1154535909709da13845358c1300963eac22f8c7702c603b482e4b6796ce497c1a08c5c96cf09342c8858b040e07743874b41889e11546364a6f82da409a535c58d0b224aaa4dbc9f3167e15b45b14963887231a249cc9d9280d230647f8975042a2302276c5910b1613b4126820703ba497c1a0870f18b924de128941289db2d9c49b8bcb09da162c49c493796ce2d8427686bf2c5a162c5a0870f03ba29ac17a893712732fe45378c4e926f3074373896310062f1a276cb6701de31cc27689b719221c3c0778c5b126e24e43738f7c992303bc5b38c5b17972f2c616c6e70e1d2f2e33c86730d7e14424dbcb6701de31cc2768c050cf2162c33989e517961c3c0ee86e72c5e14641a189b6979703bc62d44ed81de316c2708c1d179613b435f8c8e983b0d0c5a24bb7993631d42cc8c0696cf03bc2c58c9b18ea301c537c59916ad27660c081851fe1258e5db8c2c90272d9c5378aba81df58ac12a8b610d7a03bc534830b250d03be12a8f9f06f20c842c68b5d16c218c42c5910708ce11045ab896312be1af43608591044e171c13a81dd16c6324460e8c8b13b203bc0b1906318ba204c60349d98d06184c7f386592b7a2762b20c1c7291d58fe0b493552211283e53c83b9141d3fa6305867b0b22163c45f8a7911820ebc53e8fe9073558f62c5858d08ce441ab1dc19d03262ec2b11c58b0b22588ab1ccb81090231aab1bcb7d189e11fc6295635840e0d0415650798d0641e2b19cc1f17ee09e45bd56318802145a61fcc0b0b5e30fa78fc58d0b1e14cc21d4bf397e6166460844158a1610524eccf1f13b22792855d0ab218158be4d181f113e9032e06584acac5b162c2c689fb0b9227d25efcb7117be11fc5ed55bd90461c5c41287fb0cf219cc34191430b36159cade4bb7976e13b4612562b8b161634a68c07d29a157762c6858f2bb929ae2c5858d14d510562308414986b195461a56298e1e1b12b13c10721bd58962c585910526588e125820694df07c453756218ce61b12197c3110d16096c0f890d5217a0cba601cc030b3231ba83ecb8117ce03940ad907cac0f1b1c2349016a22b043c88a557b88d21792a68c07b0bc952360ca81a1199d50c60cf81a1197941562329054a7e30efc1798e8ca78f52341ca535f8bf64f1a94cc6290bb247e293dc6e70d8546b617582f5117146868d686dca2931524361502786860de278cc18f09a200a49f74d759e4235d424a8f18a01b35bc24d8f149e373c9478d84951aed335626b8f70976b11c4b034b2388da478a585c64528d92b5622d846509512ab680e96052af52aa69f68f7b27e12a1e020935e94bf116c2de8533005e10da529ccd519ca091c11147918d4e0eec84d43d18c460efc96182eb04b2214c427877f0e2e0a040d086da831750c457e83d103162d845af879114a606245544a5392aa25647b947918d9e0e841cf8aa90312554452986a50aee25544ac89ef14ca2ac459d8b2b204a1a3408f84cb1ebe533c33a86790606534456d8779176a1e42529c1891286251452f8aad204a533c5438ad50c820bac34d418b96c2135c52984711e9a3f5c0c5818d12aa25645af8ff10d1e2c8c33f4a5389ae294c0c494ef12aa2564b0c8b5e94a728c42be8b2a87a32bf4a188a5307a22c2a7b8c05100aa14f259ac9350d0a2cd2591c72f00aa2c8a59ac917201a25ba1e8c3d114612c8e18d8f710e5d0f465b0857d16563d344ac818d12aa062c7f88b2309ae2c5c31083d124f62d621e8cab10d0e2b6c31c86a307a12c8e26b8b118d2a4522585d43114a62d84554cb4b0af628c252dc4d7291d294ea188b6115fa)))) (q (q (q (ReplayFast.packedGroup 6 0x31ac0ad87210723114498086c118d90ae6159821d18be094441483210572094460880370c061c0c35e896d0d7e0c246398c6d01b6057c4ba42b985660f940d281c517ce1dcc958421d982208741c882b9173e3094079825105660c22507c6550d7a31ca10ecc75182208746128231009600dc35e8c731272056c0758720843b0eb4301821d0e1603ba10ec21d18e91dd65078720843b09441d681691822012c3ba80370b1a1af44b68c7306f21afc11a8c6d02be1c8406d80ed18d624dc1848a1d228231a42d7821d078e2bea50ec60b0b1a163c22c935508724f740a44a1581da077a507c235121e31ca503c51d0b1a163c291852918da570463449fb93f62e7c07982d32666069c5f349fb837e31c24bac04b046a1c82487c6bd18e9085e5df87f3182219ec2c6867306d602841a8821517f60d4c19489b28143058448780a112ea08cc025858b0b22085c8e091db17020c8401a8fbe842f012c5fd930303c64402050c975042e00fc119804b0c12182c2c5859106c20d745ed8c5f00a2041c8ba8ff1034a07240e280a1173e2f9c8e081610ee62ebc981916492eb08cc2c5858d088225b45ed8361202e25b45ed806100be11046399301089203ec63484c5091a129c6388b9f037e030c911873a8ee7037c0728b9f17020724169808f01b6034210bc36b06a2085c1b08bdb177e2fec19481e30ce6057497c82330096243c4b6871320c61dcc13a821912ea31cc2d78c6913f6116c36449fb8b1a163c21d8f1f0a3a4e1c636496d8b1616342208939202e31ca49cc441168211243cdcf1f18d10d4633d86732c4a0d448ed4217977e05741198bfb03c60ca410b87730f360dca487c0eb184a037c0728c4f173e2e0447fc08f01612386978925f177e0c840ce859782b60482171d625189d086e5cf80dd0146011c0d2801105c623840e28bdb18e204040aa8bbf11461cec3bb821b0b2e3042451c0890b1a163c99c936918d6123424d93a118d1086e01a821b114630f210dc74f0cf61634339823306c2086c39281410882147420f88fda1ce31a2470c0ff17ce040c0828bbf17b600fc02890de91474cec627459794d61fcc1ded2d918790b8e301860b077a0b9c3f982e2877b2e7c62f8391011203740d283bd0e761ddc008858d0b2208ac608859717b60414080836317ce2efc10b8233045e30f440a8bfa8b2f2e7c62f839101fe028c028859717ce437c081803f177d165e0288c5f0c061c2c07785970776229a2cbc9d9076a0eec53a43918b1a164415982c307210ef62c68591017a4cdc1598391845630421acc0df01d62e6a077c39106b203bc1dc8a348727013c02982e681df0d641c88393077a228c07783af153e0db41d38c38872723f41ac83ad1fd206941de88a3072203bc305867b0b1617f42c683930b2e25b403b8043008200f447083ab06da0aac95e9017188d23f61c883b706b10ef61c88359076e0ef41ac83ad1fd2283a1dec359075a180c305858d077a3e2416f962322820e441ac83af11f90ef6077867b07220d641d686030c1619cc1a983bd22820ebc48788fd05c629cc91b48fd8b162c0c4518b070d06186c2c68afb05d22c142e486310cb23f94afa43bd81de19ec3398353069e228c1ac83ad0c06182c1de80530fe60b8c539839b07510ef6077867b0ce60d4c1a788a306b20eb4301860b05be0b9c02783bc914707741c88359075a03bc33d858b0b1a23f447f88a32bd60e7c57d8b0314920ee41db8a2114fa24e44fd9625152927ee305858d13f61fcc4ba93dd188e30fc2dc92bc93f7180c3058ab905c524e61f3835891470774451839106b20edc4fd48a391fa0e441ac80ef0cf6228c55b8a9f0b2e2852451c59103ba162c10588fd1272182c33d8359075a0e6c1c880ef077225b451d88a3140e22844ec496d8b1625b42cb8a3892730e44077858b160628ec52448ff87220d641d680ef0c1619ec2c5859107262c0c52483b714fa23fc1058a3b153d23fe301860b0cf619cca84834f2c460b7a47ec359075e0e421deca73212a0ea21c8c3910e1e24e41de4391877a07744ba88fd077a0774b118a4506b20eb4301860b0fe60e4453c82e711fe162c57280ef0cf619cc60281f11936316c54d86e706a6324c4e591af14e62e340cd8bee91fb1634573858b15ca172457543bd81de0d641de83e7183d0ef61f48358872323f447f8359075a182c33d8ac7077a0e6c4ec8a1c86b32b7c1c88359127303bc2c5858d0ce6581c36247f38b1a164412282268b2f24e402986030c160f5482b89388723165c38743598c0619e4305867b0ce60d643f98a4107220f8455e964105c12af6077897325890e461c883590fe630745204ab9a35e58ca51fca3f181124e633d89388fe7165c2e3870f0fe52adeaf588e0952b182c30190d90cf219ec2c685910b1e3e241a582e105be0f8406481c9038e471a539c03f0b22163c04b8109006529b61c583a69483180c30582df12e631921acc359152128fe1b08bd293f728fc2c58a9501de16441058a3b14e5204e0ca81912341165e1c88597073e07745808a690b16163484e87a516ba1ff45ab926d16c11fce07796208b2f165c0ee8a688b2f165c3f983908233072408c47f38b160774077859104162fdc40982f5183e25d407786090cf21fcc81a4975ac564f9a4b9c58d0b22230612482268723) (ReplayFast.packedGroup 6 0x162c2c8832106522fec627829f041502860088bdb020201240118c6b01f630f40ae811b006e2dac2c5859101d2018c090832106522fec1a8835725a6082c6128c1118e64c0413a81dd06c219547b28ae305f62ba423c82bd056a3d52031c101009231ac07d8c3d02ba00dc2c6858f0e821d143a5902f08824c042228c690876147409f836112e63042008c02318d603ec61e815d023600dc0288063029e1e743a280ed01422e7c02387210ed605245fd8329264e04845f380ff002207cc11b8b8104f2309410b8372846f16442c7803d2a8505260118c6b01da00dc03180fb187a05740508b9f008e1c84835814f0e8a014408d86030c16162c2c8858f00820d4461281490642048407f800d020600cc5f380911702029c13a95f11f5e31cc60882e10caa0aec4d4414981f6046c1a88c25008e30f40ae80370b1616441ab92d3041630446398275186102860118c6b01da053c3a2806300a203ec61e815d006e162c2c88149184a08dc5fd8041222a2f9c081812106420d5c969820b189e30446398275053e25d45c0906b014108de0a78745029230940118c6b01da018c02880fb187a057401b8329264e04845f3800900224454390803d0ed62e0413c81f28293014407d8c3d02ba046c1a88bfb06524c9c0908be701fe052488a414f80461ce40a741bb848a0b3c7ff414f806e008c635806301f630f40ae902f0096304407d8c3d0b16053c1ab8bfb065221720a7c11b0cf616343398f8906a5018e2208451088a1e6c636402381f6046c33d867300460d4c1a883bc804703ec61e92d900c62f9c08180fb187a057401181210e8a1dbc08d835117f606ec5cf808d029d06ee2c6859107ce317c41882d30606304413a91c2829f018c5f3810301f630f40ae802302421d0439b80df277a06a415980bf091a484a050c08b01ce029a011c06317ce03ec61e814f02ba046c01b86790cf6162c2c685910b1e19cc1948bfb189e01041a8820925a6008c1058357053e30940418c7304ea30445c080e700964c543988725242a24e463492df21c9018e07d8c3d02ba046c03180eb01ca037c6128b81173e0d4401e93c3009e44549848c7117b6281c0d991ec80c703ec61e815d006e16342c883e707d6313c62f8c252c4a4f0c4188bfb1702304419481e301420acc181827500c6579a0a7c58b0b1a08b41208c730233119c2f240fb829e41ac08c80fb184a0ae4075830102b606ec3b5874307d2317c627838b05c64e647cb827503ba2fec1d38321046e004409042e3837603ec6128c4f07d2317c1c580eb0572056c0a7874320d6182c2fe8b8105c6029c8fe800d064223841c8c2ab07490c0607c80f517022e7c1718089014d03ee07d82b9837604640ce93bf170103ee0dd80fb170208769e18c4e81f704640a7906b01ca03ec5cf8089043a029a07dc0fb0376053c3a1804f012e056c09080ff02023fc45ed814980e6070c0a440fb81ca053c83582b9014e00343ba80fa845f0b4c99940fb8642497c5fd81192c7a31cc11d80fb04a208bc08d86790ce631b428b8b4102be4c74275830b18de07742ba42b98232087613a893683772f9c0dd8b810232053c83592cd04ea0b8c49b8c2483772f9c081822f0232053c3a192eb02b60484190925f17f606ec10e823b2c7a31ca0ddc1190b1a163c220805f05721b04639893908922f6c1c88c690ea210e439e848d094e06ec5cf42b981f200f46368b410572111c639816918d209547ce422f809608ba10ecc4f043a200c612422f94d6304210ec03702b603ac392876317ce4bac63881ad03bd046608d80370cf219ec2c8858f14d630440258739045e3094118815b07d2317c3b982b305762e7c0278301043a00f4078808f00660464068421d860229ac608822f184a08c4025821d006e2e04171907c860308bc6128a6b182200dc02587390462056c63583e918be1dcc15d8b9f05660c040e390f9091a416463687758d7e31d23b9cc6b06020874392873b05f609d41718b81235e2e7c9de940317cd0c065078c7485c7162c2c8827504f247645fd422f8ee62e7c1808b8114d6304439c804b043a00dc0ad82e3033a2fec11787250ec6077c0da8c5f034a27ec0d48bdb22162f9a180c773173e09445358c110e72012c10e80370b1616448e080f717f608bc627829927860c045f382b3011a056c0d487250e7602f22cbc1030b2d1dce3b9814f0e72056c3a1906b170206743ba827503ba02b40539639001a31bc09184e10ae91dd6079825106151dce47f8c4e829f29ac0a7473981da31aa1c8cbdb0b1a163c220821d05721b04639844918d210e421d84a70a3a31c45cf81bf10690ae6220867b0b1a19cc636844725ae23f210ec39118d5053e0a78bdb02a604043a6821d036631c210ec13d140e31c20a7c73902d2087462f82b9121e30944b187731702053c5cf81c905a6034401381488ee7243c612825102d2046c33d858b0b2247044018f94829f1ce410e8c5f0572243c6128773088205a4608804b006e0374ad181a5029e152c636815f0ee91dce4b1825102d20144b1f8085034a072401e8b9f17021dccad149638b1a163c03e80f301f603dc5cf8c6b17020304246849512c5243e0758c11006e243c639893902b625d215cc21d18be05a4608804b006e0acc15c8c2504620aec5cf81c90292009c06880db01ea)) (q (ReplayFast.packedGroup 6 0x3f8ca0448698ade21a2495ca6b1256283c2b391431472256a507c043007e1a4c5074a798ace283a53ac2e90d3522062bd888094e72414268927094d723bc41e84c31e7e26a43538a6b078e4fd2535c9a90d4e20f479f83bb0df63f7c0c54a49907a3cfca0488f4948b1b9c6804a41921624e444e4a3baa563d3251cc03f00861a6426885730a3128de308861b0c2a52644b44a21807e010c34a95eb143b19f428c4a0f89a21462436c1d710d9281e11d844f245526a64d4896093f71a14a5249a990da4c2c4bac1d7110125ce348914c92db0e7c85a4967995e064c6c2496392121a5c486495f91ea1a5c47d49398742201a47fd0170d8923f61ce90b4829f022406e814f2b45205e2c288170ef64352466c91f0aee24f2418c4390a79204630a86d48d2f1a5cac1480784c618ac98c47f380a6013c306860505cd10267fd869f061504be04180810812102c2708593252a04ba3bac4572add1dbe0c0831d280d0e6e7e0918704450d660719390857b1404286867e81f7187440340c981923c2c24a8f068193126c24c8f0480bf0084095405d83ba4f3a02bc011080216645f992bd06c22f4200ac05f0022039406f835900ba4bf45b683bd03762e345bb88cd17060fc42d7801516e2015c5b98105034e032421584af25b903264668b830a522e2a02bc011119a2e0c1f8814916de2e2c0d9852926ee20d200ac0e500ba0d6497e83bd171a037c5b681bb16ee23345c185af00ae013c88a801480af00442c5858d0082015c4b3401580ba039400a8b7c80af16645ba4015802a00fc07d805d01ca0d6406f8b6d03762ddc97e83bd171a23345c185af0022162c2c6962516ea166402b81c903b628da02bcb730c06182c33d858b0b1a2dfc1cd81ab15f628dc064870b057a2a4a00ac0e500ba2dcc1ac80df16da06ec5bb92fd077a2e344668b830b5e036c00886030c1619ec2c5858d16fa58945ba8599002a20c45bf839b15f61c2c3b78ae0802b0174072835901be2db40dd8b7716ea078c00892fd16de040c0c888cd17060fc402b803b004e021c3ba8b7f035600523bac011077a2e345ba859916de19ec2c58673039244245c58b7b06a606b41948a1280bb0d64076805d0eea23fc629405d86b21fcc06f930711fa23845d0801106b20ef45d585910b1647045cb859900be01745cc85af09f21754408876b126e09d40fa48fd88ca489498388e10c06182425848e188b24b02466c4a70b1a163c9d0483183920b4c06843bd88ce0ef239cc3f108510d6607580ed06b220c49838c2889db08b411f82410476233460f421d8d764ae2008c01109da0872393c445205d0876008858b0b1e499410e8727046a1ce427c48cd8c16162c2fe859117ea58d492f473994d62ecc53590972c4a3032393c21d09f21c9c92f834118b508be079822e8e4f29ac84b4417832641b210ec0111ae6162c2c792fb0022162c2c78739082e2f1498f84f91272257c0088c17190203b4393890f17d6233410e8b86919b105c0088c170e4e4c7c5e28c8101da13e449c895f006e1c843a18c8f18f248543b1819d245616240ef8be101fe069488445478e4241ac3ed441789f2004460b87271272162c2c78417119a151c4af816309c20dac47e905c8a8f35cc0088c170e4e13e449c858f0b16105c270850f119a2384209808100fa257c0b1821d246202cc01380870a8e00dc48787250a862fa45ca873b0a3a149499a8bcf034a052a2a3c16317822ec45c8885d0a8e1cea470c95f02c6004460b88e1178600dc2a147db83261f6a47ec037007200d447e8b6e92bf29ac3fc45478fde151a470c011182e238463b490f8322243a466c011182e036c3ba88cd25f924e64af8010921f040c98e48fd96ea4bc45bd48e18a42321a451cbe5032a315a07dc05101f5150622884b920b6150242ec1a9267d20c607580e516f1200e0b1815517c11fe6026804b18251e6e0b08c428eeb03b4994477386964b4a3b7c3c701dd1d160a991ec8e83180c30484ac8e73138420b44f98ce61b2223cc1532b190ef62c5858d202d0c0622393c485c7132c27c42cf993630d464542bd879603ba10bc217190e125463e42b9991a0ae4290852317b90ae663c852917c108762c5858f01224574059421b80a2043c11b42178932126c63b414fa3e2029a09fc2ab075503ee0838ff0814306844ea40118c1219e4008855c804706840aa81de802331c401180a118da04fc0088bbf0cf219ec339948f277e2e040a480fb173d05260278a72827f147429080cb18d103ee638858d0b1e03ec9d18b25087e126c63440fb98e212340db88a30ff215fa065c58d0b1e5812050c011177e018e33c867b0ce603ea011c6790cf619cca478c6b18e200445df803f02124d5c636816300c602843f587370e96008c02891151fe22e7c0439338804731c40118011177e042433c8bdb0a72032c96e40fba6ae523a065c941145a08dc539821b170102866358c7100222efc2288545140e018c0838bda80c731c40088bbf007e180c304858d0b1e1474503852117b631a402893f9087e032c7f8402380222efc01f81b3036e2f6c5cf80512229004607d8c3d25b2008c0088063033a2e02031c02300220874975402381f630f408d823d047230941a88bfa8023008c07d8c3d02ba00445ed810101422e0409f81210e72018a09fc0fb187a) (ReplayFast.packedGroup 6 0x24ac4d480190d121a144af806712c625b418a89772bd60c8e1b5828280cf26a44af83bb2a5e4fdc3198821153625a200cc11d1352019c18a90bf00ce133444b8067023a0c5400c8071007e010402180750616139417a88990646257c1938e85069a39ec35e85991d050c8e2048697023a24ac4d4803f008254bc141890906d60d34191886289cb04744d484e509cf54bc47c44cd823a26a431984cd09cb0c5448544cd935218fc319830d125654b427284cd128513964d486390c6625ba266c67d124611c4a958564881300644d488fb121a54bc319897680cf26a444b8019023a1a54a6c8327077624ac033887b12da218ca9783130c7254b443a953f10d5019e44b811d2bd60064266806685070eec17a8f412811019e44b811d0d2a01cc0388067007a0104021807512320a0c052896b12ee16a420482f50d7a337a266c9a912560474af5836b0d2a536400c8327099a1a5c4b6890906470c8c48044cd87761a9c12d85ef2a5e427418981d70e3218fc3d1904b2a5a13343cb885706ce1eac40f43279256257c47d885f11ca0c8e01e8043080e02942b58a451a090066898883d06460c9c00c88e3299e42c200cc11d09863cfc34a89a900e600641da87b30df217cc0b981ad0c7e296c43f88e7029a033c0e64327823a24ac4d4830d062a238c1da91ca864744c441e8f3f13521a9c1dd94752a72062c37d42e38bfa182c30485751d9d04764a4811d112d0b367a086fc823b0b8c19189491256224c34489a900e600fc01e807506f20c9c166885310a2213c402878b0f2e3d6408e88fb118624e4403885f11c61b9c08f83b521fa064c65e411d9eb224ac34489a90032006c1dd811d11be1a3c49c88c7063e0c4c1c0952d02e6296c467411d93521a9c309863312561a242c286cf056600f40208043061e0db43c895af0662139c08e8e490b36338c3b480e70d350c9e495803f11ba25dc47c836d100e21e4373811f1b650b36131892b135200fc01e801900360104a0488fb11861a3c0ee862b1272201c42f82ab063e238c373811f076a0c446e590032a5a0b5416688f711d6171433f852f0d8d0b8e19185671256224c34489a900e601c403a80770c36450c422883d101e1ff479f84e504c6164c319940911860b8c47b8f870d462044802903d0b920eb443f95650b624f7424988e685c723948a188430fca24ac344858513521b3c20395fd0ba23fb42e388e7231e23ac35284cb05c60c9c4174593935223e435383bb27ee062c8be44e5912625241918567228620f479f89a9113a50244474323864613941918893125600fc02184070ad237342c987fb91ba047c43c459392560c8ca82883d1e7e00fc0218893080e15a46e695fd135201cc03a940906f2230c1948ec289cb26a44648917241e20f479f940911c9138e31986588647234c191889309c625dc47d8649125626a435383bb1fbe214c42888050f2e1e4410785c12b5a2462271c92b007e010c27184e50c56567c35d86bd1aa60db447744e589c6252444e89491256224c344858513521b3c039803f008601d41bc888f0d4e0eec187836d1fbe539c42886bb105e139476944e38d1e0c8c324858d129224ac27080730032006c03a80770b7e0de436485530a5e19fc18f8939112d0c8e449859300ea01dc2f2894f11a629044d486a31256224c344803f064625dc48686130b920ed418886710bea1fec2cd84e709c6376a191c9a90c721a8c4a4892b11261a242c28073007a010403a83790646172444e88f904c618ac53a82aa864724ac4d486cf007e01040218a491bb6365c6e78db109c60db4191882f11c60ed42fa4a499256010c08f8a4906da217a524ced109de3b12520c949112624ac039803f008601d41bd837914fa24e45208a49111d29f601f804312ee23ec524c5c906da3b44a148ec49293234c44981f1113224ac344858513521b3c039803f0082010c03a837911f21a9c1b691d71b26139c724489b9e7e1e2244cc275125626a437a8071007e0104021807505ea0c2c7238e411c7a36442778c2d1c89224e49589a90082010c44988d70d2e1a442d4897311be23742e3888d0d0a18cc9444893935200f40208949112622644b482630c66226c4b5862b05560ba434d88f4913726a4524920e912724ac34689a90082010c34b86910b5217644b98a931126226c44f8569217620424a4c9a914fa252434b897727ca23ea54dc9a90082010c34b86910b5225dc2e38a7894fb01040218f5d108a203c3fe8a9b0d2229f42d54a9b935225a49f288f494fb1b4c13a892b13520104021862d14fa1a442d485690b8e29e448b4a7d8c0217ec3698275125613844d480710082010c03a830b0c5a1a442d485d90b8e29e459a896f075a429c41d4a798c663fd24b9c041008625ca535d0f521163d4a141c92b1232101c44f803d008621ec14180a511be33ac1d48315299e4292495ca7d11de28e453e8693125629ac549897712d226a43538693008600fc020858b279a17644b783bb0c7252d4a9786871216237418a84d109b6145a535c6930082010c5358a7912d6453444f4a798d2626a401f80430c2a5024427871714f21b6a535c9a90082010c53585c7279a2522549c041008625a42d58629113911e6024847894fb24ac4d48041008623a44988691126a16a42d585c70c522254535c6331fea))) (q (q (ReplayFast.packedGroup 6 0x10c5ff8e531a82334c05d8483110a41ec422883d28e6547c160890b07b239423b4c07100ee139c260847b002e006406a84cd0036010403a84b5056a1da45ff8c011a8202ec443879f1ca2419471d83090576390a3cfc617057e0b04811951310411da63b4801900e200fc03a830905e6367a3b4c8d3003201c403a83290ed20c241798e708ed31da4266801900e201d418482f312e63a944b586bd0b323a8a3b4c01900e2010c03a830905e63a3a15ac61711a61b3434382b50dad1c6601e80431ac6120c65242b5896a185c321846d00e201dc27384c108f6005c00c80d5003601d4422883d0faa1ff432e86570b8e1c6424f8ba30836544ca4f82b5044a351238cc4b50c2e006400d8075056e0aeca89822318291846343953689cf11ec00c84e70c220bcc45846ed87b2506a273c4e7099a25dc00c88b90c22234c8d6889d12e625a430d939f12164a3434bc86d1109184646984cd003201cc03880750612184445e89770d2e0de447d836d076e39bc1ec93db12191a5e30884cd2131184646989550c2a483c424871d09ce0fb41b690b10c9600643c088a7273e238a273c3ad20a5133600c807100ea0c2400c8611235a139c2668e848c23133401e8041054e2274266803d00820a9c00c888909ce0bcc74244e78e1a11ea266c47b09ce1c3426644e789ce0e7c48244cd88f644cc266869700ea01dc2f244cd89ce006434a847b0c221b141b584cd11f222e44b786d5875e542a266c019116211ec308894f09ce0e8c26686370d1657cc477468b803246b417988888c3f06740c88cc48c23006400d80750bab088ca20459b8dda18ac1d2459384ba583a273c4e70d1e11ec386869700ea01dc2f290c889ef1a2c8c144e788f613963869132899b006412e825b111111ee1998960819303246b18d6509263582199c4f706660974320927311dd0cce27b833305e60efc00c807100ea0c242ea8641099a1bd4020804308f625b42c9896311220f7c4718e3f1d0e402c2cc928a88f713dc19982f3003201c403a83090baa1904020847b28763fdc2cd861088f711ec27b833305e61904446869b111d11ee199861909ee0964179801900e201d418486410d9e00f4020804309ca38f466b8e7b1842139c0f88599280211ec46444e78baa0ccc34b84cd11ae4f944af44e589ee0ccc17983bf003201c403a83090baa1a5c266803f007a1844272896309ce21ca308c4f706660bcc1df801900e201d418485d5007e00f4463885b09cf139c6d18cdf27e2065c1c58e2289cf00fc01e86e719620e2c70f44e58666186427b825905e60064038807506121904367803d0082010c0f8881719a2390423d89128667006403880750612175434b84f70c821b3c01e8041008625a4199890b12da3fdc46e889d04b2187c0f891ad19a2390440b847b122d0cce2ea869712d21a3c27b803f0086139c46e868b265a0c443d287a30ba220143f2878b0cd21a944a1887923d224d43fd91a506660dac2728f9b122d139e2ea84f70c82164c273889c8bab184400c8071008201d436a83090baa391a36ac4cd12ee0bcc27b4611899a25dc27b82f30baa13344bb84f7003201c401f8041008601d418483bf1b461b5446f86110652227c1f689730f6225ac3fe86132bc2138a36ac03d003201c403a830919be00fc6d184f7099a25dc9f886f500821a541ef8f6b071621ec0cb8e228c231754266897709ee1904367801900e200f4021807504ea096430c81f1060a25ac74a8cdf18661a442f98823123211ec40c45f38082010ca4c85a90c224ff22f7c4811d1d175637a870e8ba30c448f0459b8d36238a27bc4f70032133445e88b90c66164c44485d1073e166a2e8c019099a22f427b8593111222e43198695007e01047b5859b914e54bc4544593803201c403a83a3061250ea27bc0191172006426688bd09ee28e445644f78032229426688bd0d2e22d4038803f0082010c03a830909ee22240f882f51c8e390471e8d910dce13bc72244f7803201c403a8309099a22f4319803d008218ac7fb82ab1152095c93988a689cb171c2cc86c90a7e13da266c59b077e139426689550b2623f418a95eb06d6174434288e9050622522e8c9550c6644b43d7888e8b27174426685930ad221a22c9c5d10b261a1c26689550c2a0104a9b86d5228a20f447b88e91e7e40047ef88f50cd2101c423885e8ba313344aa891111ca1a14a9288648b37255400c88ab099a22b4a82883d1e7e502445344e5899a255400c859b115622b44549505107a3cfc272459b899a25542cd89030f3e238c34295da8b37255430a84088b2713344aa88c311961a14a9d440987961022272d5f7114d1336507856712aa185401f804323d246e449e86a5003222c44aa881b1fbe233444083cb14e5102612e960c864f08543c8411dab961752033c14d03a5006649589a90d9e010c08e80190d3e23f403390bf064e23ec4bb896b121a1a9ca0485850d120c4c429884f105a1f347ac84cb128e010c34f896b0c2645840b98f4d124e05f448c856728fd0c9e08e801911fa1a5449589a90d0a28dc193890b27be23e2193c019023a1a5451b89a911fa42fc021869f125613841938845107a1f3479f84c328123f7c47188f50cd61a94475838102e643147a688e528fe239a193c6852be9019e00c811d0746201a00cc897023a) (ReplayFast.packedGroup 6 0x558a474c0171ee5239e00b8f7a91cb005c9f748e3802e49e246fc01729b9237600b94548867005c21948d7802e4a72469c0171ff1233e00b911a81b3005c06c48cd802e4eaa465c0172765232600b93ac918f005c95648c3802e44fa45fc017204922f600b91b09173005c87148b7802e3cd245ac0171e7122c600b900689a7005c26948af802e3fc2456c0171e6522ae00b8fa68067005c0194085802e02122f7c8ab0bde3a7c23f8e908bdf120c2f748ab99ba336c23e8cd891534d440c748a799ee09e472748a58cf2556c00848a19f9a3fccaa6489f8452410412486ca913b19e433a95289133005c232904c860f0ec41834727809a1c9a01ec45100791f6e0db87da912f05bc90b402381ca008a180c04d0601028624080a0912b1b347aa472f8cfa1cba449c0392bcd224630e947c90fb1a0c43e48798d2a502a2eac61310f1105620a85d488f712d423d4359808e0d62447c467255d223630d95f891130f1c93548878c0a4ed2436c68d10d904860a981208e73110c39c45978322165a15fc315057d006e22d801a910b0374ad148818d2a454a1a7c695069d21fe33986750a1a4d0a13fc5f704fd0f261e4946889e31a24278487d8d9a54d243dc629289121e6318903290eb1a5494148738d2a492a436c311234921ae34393d290d317fca7d427d8c3209f2432c3eb24b1218e1dd93f690bf185ca2d412182020482393c0ed0e4d216e23f84e6837f06fc0a981010a52003c7bc485990b23c0c0da8d7690b306e40db8d5e908f0f9c759481f8d4a4f4240cc017295e40e23d7c04f00aa12ac3d746f38d1e1bca40bc1a91a5d2046267854922b51ebe3d78964900f0e3c0c747af8f5e24823fdd1170d7643c23d7c8830afa1ebc2be804f0fb635b448a848125e6329a3edc05500a206bc3e9ce0d092a38423d7c055009e35d23d5c16f24310d4e34a83528f3f02340d693608ed341c42a247198a5241b215ec16f057a485a38ac04b0e2a08622a3c0350a8d1b760d3813c801f1cf43e180bf001e10a234bc10118c110361f8844308191a2e225803b01da05843904621836e077a2f9c03501ba1c4a2eac50b02de11842a993892686136420845b1821e0714404451b899e423a27dc5b10fa61272279c0cf0c9e0f5488844e781ca1f6a266c16f0a02485a260c6350ffa1f5425a912688f711b431a849c8667025c2f5432b96c615bc4f943058d264522160cdbf033a33da15fc695073a0d3a15dc3eb1d79057e00b867d1ee254cc0194077946a285c1e38a1e80eb071488540738072468a038c1590279010e25a8af0808313ec33184f2807f005c042851b04a61b1201ec15f0a4606fc2a290811069007600b8051210d006e29985bd005e10ea00cc5fb0c0e0aba00bc01d002e1a5400c8041008600fc45488a7003622d42d4869f00e6222445c909d0bb21e9445b87fd0c6217ca00dc01d003200fc45488a7062601dc00d8071007a010403a861b0d060c2445c95f5224651d441e81731112130c8218257055617fc7a588af0aca0ad626485e880ef007400c803f11520ebc453403f8036005c0218077007e0bcc03988f90d3e4f844b4403f8762006c12e80170d2a28dc01f86db21821b5c2b386650d0a55cc3d284c30ffa1eb41f6836b144224d449886370be501de00e8904807f005c41e884909861c741bf83ed061a0dacaf5401d8036005c34a803f00823dac1ce8333003a2284311887d003222fc48d856f29261dfc42286da80e700648d6868b1139007600e897510da216200ed4ad002d006e266895a802f244c273891f00e6006445c863511a6133445e8687096a005c9c58888802f11ec00b801900e622e425a8635099a22f431088d3003601d400e88450ffa195c2e385d4803b18849064017803201cc45c84b50c6a133445e862111a61a1c038807709ce130400b80d5007a006c00e804300ea089421c88b701920ad415f849b1a1a39b424182ba857f006403988b9096a18d426688bd0c42234c343807100ee139c260801701aa1c646a282bb8dba16bc94042b5899a006445e86210d0e00f40208d071caa120c36e88450ffa25cc32b8599116901ce15a8073096a2552039c071003201d4039830500ee139c260801701aa234c01e82bf05da1e7c13c82bb19490afe312825900e2006403a8073060a190c236807709ce130446984cd007e01046158d9f1c86309c19588191bfa208c422865d0dae25da15ac073099a227415a889e8577006401f803d0036010465a8cd319b60ca415d8a5280e701cc15f83ad058201c403b84e7098211ec00b801901aa00f400e80430e4610e4064847f194e124c65142c1875a11ec27380190036007403a8077093212541618723044a10e473542bf8ed201cc26689770c4211ec469803d00864e7c48582bf0176126444283d919fa11fc77c42bf802e01c400c84e701aa0afc23d83d90d2d0afe01e80431aba11fc65040738ed2234c038807709ce130400b801901aa01cc01f80750f3e0afc68e832906f2354215fc769099a25dc31088d30d9a01c403b84e7098202ec44287ab057e0b043d79513107a48323d7c01900e201d41848c268f5713344bb862100e201dc27384c108f6234c01f803d273e242c1ec887919f206746e1479f899a25dc31088d30d0e1b34321807100ee139c260847b002e006406a803d0082)) (q (ReplayFast.packedGroup 6 0x39407680df194930d673883e71d1130265d58c08986306bc0d98d4c985735bc0d78e12985305840aa8d7c984f0f6c0e94c25809e03c40424b1f97562c7a610c0e501be327260fc6332aca2b4cae44c1d88c60fd43ba85d9087110ce18b8319119610cc1ff4c19a1821a0c8ea4c179572293a60ac46912d648244aa85e498271924a364c119c5e069c7094c0f87d63b32467c6452772233a604cd1b035e35ea137c26f01360b821cdc0c507b60e6a570cae114fd089e1138f891f252aa607e808484f309e455443fda24a10dc1fe8518980b4c2c06a4c019c3206bc6bc4bff836e06bc70a4bfd836e06bc6c04bfb835e330a445c2f505e6222a5fbc5910bfa19ec102835297eb4df40a64479889e11e25d7c0f5175d2fce036820697df05ac0a6468b8e861a2a5f5d2c11686119428b4be98d9215442a4814c97cf18a45f0c6910b492f76024803708f21c4c270874b0aa6147441a4bdb8896480a5ebc33d05792f4e0e29174867f1a5419f867e97a3143c096423197a22f4c11f82311cc52f4e5e88e57046a39d25e8c233048208f472e4bcf9cca08c473b4bc582d623ea5e1d16b0065244635289109783191ca3688bc92cf331c4b34bbf9bca06bc69b41ab835606a40d38d2c9763064c0c88cbc975706a40d381ad1a6106fe24d81be974728440eb89b0933f2b2c4cd836d1549266e5948af115021b545654999888a124c0df419999ca35447648ec71d7e26646d5415d9c1637ec6bf8e091982379c707815d090606624ccc44301bb126c06e40c99d1e3c140648e091ac63c2c07081be932b26544cc8d1508fa34124ccc47f09023c424cacf0d1a1e120c79149939e3612642498d6a93231c244cd8999133e264c4ca9615132127f611c823d1c8d229e4538e8493970d4c1d249c7883648824cccf811331247e4f789cb138e07bc4e9891f1396274c4ce81ef0e3d247e319899304b6247a4e5c9c113de271c4e982032bee214c40289eb13aa07bc19d862b0b3e49d44f049c793fa272c4e38abd8e1a462a4e3c9fd138e07bc4e989a5061a264c12d8ffc93fb19ec33e8337067607bc4e98ba313fa1c347c28abc93fb27f438f89a29747462c38689f28e3f096c84e871f04f9274e18a89ce934b0c544d289b917460edc1dd89a72616274a4d2cba317564c2c1d783b113492eae1d78baa975f117c26345e18cee1b142f085e301092eae1da89ca97472e8c1d983af12fd2e8e18a8981077226e25cfd5ed00652e7619c8fa09737096c311957f06fd2e6623684858c2e1ff43e684852aea195a5cbc2630b1618a43074b9584b63f0a5c8c69529c92e06324918496ff45bc8054909809e242206ec0dd037d2dee082845112b5000602482e5017e00043894b79892a001c99a4b6d82c641ba5b5c52522f612bc9a04b698896518c25c45a38f8e1cd2168c1e505a2118c2d18faf249e0a1a567c10f159d2d960809340903f0c44343881e9683478c32a891a966b1924a104b1f9a6a06bc6f14aad88e256e47af83fd1559089e0f48226960f15442a78fa52ac12c160d381af1a7100be873802f087528de2b98a371f8d2c0e016812a95a71a9c35186a515a52b9e1888ae695d703cc0424ae98b922c52573c30f15850926029824901092b963ba94e308312b8e0f3820a95c32a3425a8a80958f27bc4ea84b513b51676344859c957b0c5caf89034957312d452b4ab799e606746dd4aa98b32298254fcafd0087010c5764a9b9c4638bc32a8e38952b2b2c1e38b2e872718042fd839295270f2ca588b00879752fc1e583c714ed0d96353836494a3079c2d54a4d85da2c542c98ac88d97171c3654a4b949629444268a4c94fb140ca4e4a758aa20212017c02f00620c7a539cdeb035e34ea52dc08300fe154a2ebc4490bad294e52985991b81294e6e483291d751bee352857b0df529266748db4948b07ac3074a41a996502251ccf3d146f17fc7ab4a2186220dfa507c47511f9144633f8511080200424ecd39b2bed26a692294c4868f0d5434a807f049a0d1c7d6497780f20de21cac31d03020e524bac63d2999091e111824704921b124b9c63304b60bd41da86f91272479441094368cdf0eec353831310c6179c337496f84b6477a4b6c08122ad25ae127825506a525a634f8b5692c718947ed4961876a3f747ad90fc92bf0d0c02d495b82b21514840807092ab162c348867e929f18a48fc494982de142c9b849478932030a4a1c0dd28ca221249ec5d90d221b123f1c459094e4eba27ac7e30f121a3408f886d24b613d249cc25b0c660bd4a75940c85af1dd416b949d0a6d24d612e863705e61854a2287a5108a55cc33295f487933d9c9b542c58cce097436686150c6e0bcc36d8845107a21243c287fd0bf2130c38e939d058a526ca11945307920fb40718491046a5182498c173154524ae048818e924f09341bc46d9876a3f744278f590e2e1b643328f4e92470ec4848491f8df21dec13e427b85ea00d401c827a923721347f98fee922315ec09c9009122124667c491f8922f042ca0e4913884e15e46b446cb86d61b2a488c57b1f0520063448800921b18a4133839d285e080ca15490b86c246d200bc0171529242600b9054920b005c4ec4903802e5242480c01724f923f600b948a91f7005c9c748f9802e586247bc0171e3123d600b8aa891df005cad248eb802e) (q (ReplayFast.packedGroup 6 0x1974021950d15c110ee28386bf06a619ec186958b0ace1c2c30783ad0ab2234c02781cd12ba2eac44141278156140c2838cb309fa14142708d2706421aec35f854f0aa217cc2c7867b0cee10ec1a9948f097a07fc9b18c3d26024b6c96a8c2917664bb48178b31024e1e740ce837316e20d845bb45f381561b9c69384fd1a721c2c1d685510a9e140c34f958b0d7e1aec1ce85070ace13848638bf517220c3418c83171a3615940b985f3096612f491d83330fc6063c6138d519aa2526c4118f590e2e0e0436d8afe9aa32a3c5448a7b0d0644822f9c5650be64ad419981c7031d17ce2b28173075a10f41ff895d0066239c04b909f0db620f42618381153e17cc6a6c3eb01b9257648383812096212436d895c9a7317ec303860317220aaa693c0ab0dce13f42828d23874e32ae655867b0c06523c1c5870a995719fc636838d28312dbeb1d8b6f03222dca06ac0d5057931e62c786091955035619e80d486af557405940ab86ae02ac2a792c10c96525a1abc0ab06ae1dc62808f608cef163c2c68609087625421abc5510d7e153c35d86930156192c3b88c791a464c1469387750cee3eb4873933d048a0d5c575943e9a4f5714255943d04962baa691c2a71a7a25443ba86771f5a439c1ab933c92a3192c4a84c798d7655b427f8f608ee302ac3498a1d0c961c2c386854f0d761dc46a24c6b9c3e348c32a8c792981254691d95c48ee30494ab683a709fe31b2285ccb503423752057cd391c3e19544a840ab8ee21aec0558be7129e08040fd858b0a1213fc28581250aa2153c63592f3010a02bc678811524ad31ae25e86bf18d6331e6578ac7140d31ae2c5870d0d260e9c636838d20211dc635d80ab024a2f9c285894f052a331c6578ac7097a08042a7855115d644942c58693246a33ba23cc35308f102ae05586bf18d64c4c34980ab1a9a31ac3b8920b107d330615382ad0ee131ae2a88d4d17ae182441f4c39958e387c32a8d2281bb06d47508d9f1a96336c74b80dd1be9286e4a88c348ba7387c69c85d30caa0d7250ccc31033e33024a8cc3107d2067c77e48dd8216237430745d39436172450c45bb9f4a11e69e383a68157154435f854f0d761a4c13a8d271a9a1404055855f0aba027c2ff8fc8815714049ad850b0b76092c3b8829518c22bac23c92d50b1e16340089301025231ac21b803b18a62b1c5898b791872174c2e4816112a21c94457808703ae02aa157c5fd0c160aba6a6c54f0d26351626893ed2ac135061a683291745349e2a8829b0512349c5eb86090c063b3a5ebcbd72695349e144829b0a9e1a4c50e8cf30e02183c2688d2699e71c2c676c605107d32fe34e858b0a161dc42d54b13964e12d458942ad8bfa182c156477182de042c3b882bc993f007c0c74b7999ea068477840ab8e761cc40558ced193e32fc679852916f102ae0d080ab08fe3b8269ec5ff22c534762fd951099e3134c68e4caf99e2067c0d08cae9a770a94a164d399a7238c40c88dda9a73067c0ca8d8c9a6f447c1fd4d3580860ebc50b443d88b610f2697c28d22a134b60b5923481ab05bc87b409b8e0207341ed80d504d2026a693d24f0a310feea20949f07f63ec2692c3eb07d23ada691c8391bb632ee0cf81a11975347634e95ef0065169e34e85a6882719341704025804a104c2f78914851f0a8c1474d1b8bfe51aa677cdb71dca3bac7008ee91aae33bc22480dc9a0f0bcc5704cfd9c9a3bac2cc8ede99f300cc26983fe99d70bcc8b44cc5998a3aba674c5c916b533067398655198133660da8d9f1d2e336470e42b784ee0adc0a743299d5e36dc1948e4c98e705ac9b14c31986231ca671cd9f1ce20ca47214a558c2a186452a4cd9809a243e0ad890e99a7476c1258293225219fa668c293060532ce01b803b006a32ca637d37523fe31ba663c40100220a4c12591290a1133161f38ed8998753cc0218ae1062218dc12e86592b1e0e12660c3e907d63aea655c43b2b8930f60758c3c994b00dc01c80351955328ea2087491f312ffe5ff81a7035a38525ffcded036638d258fcbab163e2ffc650c65518f13276255845b1919287633988a486bb0d7475b8e0706c239a21aeca1d1bf60d746f84a1d86be0d8c73046778cee2872648c58f21412ffe5ff8d3c980b03c40478c0501a531e663c81a7035a3842635c04918d5323e0db8d22940f281c7574a0185e62802646c64b095a12ac237843a98f338b40d98de698eb378c0d68df698630fac1f48da69853056c61445a18b4230c40db8df698e736741f38d9898e3040c7dd4c6d871219fa011c1b300452b8e17a8f648183022401a872501821cc417680a6836b31b40da420b95c6082c637c5910cfd31b622584531d25281e1f58e7c8be737ec6d58ecb1d7e392c5038ce487f70fec21b40c18be61cdc0604c6b8096011c6924ae995d22c4a634c47d162531868ed824b2a024dd262fc053048a02123cfcd4f035e37e22d0cc311a4d049e01b8126852f0a5c2d0459782061e7c2cb41b19b3e3a8c7478e71036237d2485c90b1b3d2efe0768ea495d7013c575447981b630ec0278084836b3a8c2278e8e8363090423c41ab83562efc0da81b11a45313e1b19320989b414c387490b9ce237d44858e5a9887310c79384491e29310e22984451e3930fe1258251069930f607280ed19b522c64588f7e9877) (ReplayFast.packedGroup 6 0x30e466241b18e1a1afc35d869300320ea41d59015062a0c0c145838b07b2457c0d884fd291d06c625e8c3d09c2229461c8c6b0a1206c417989a685171c3400c83ab07520c543858603218d09c61d482710c160e5a138c3a907560c5413883971622142423c8601118643cc5f9409ba6122e8a00cc2e30136006435f86b1103a296c99787a9052a05bc8fa83290e020d5c6028a1914364fe4145829d1b520e6c62988dd122d0d5e0b788fb0d6212a425585ff0c12025423792f7122e042c57a803286531c342ba91f520a10a5600c881d05c647cc00c809b05c61afc40e932f12ba0a5440e870124620d5a14ac01901360b8c35f881d265e1aec358895d0e0222a45f38a5b180a286450d8295069a457c6d4839b065233f45094a1ba626281c6968da9073528660e6930b1a5a3f2c989495d94b6207438590530c9a3f2c6628ae123e646f46758a9e917b31cc0e948a9a93a0a848f747a980de01ac2a9462f83f200ca171c01905c605bc8fa82e302de006440e8a5b11520c24985915f013617cc38588fb0aa6119431786bf112e4c6c3d448a981360b8c3588cc08737288c25a8a2485c7006440e932f0032026c38686b10d7e1aec1cd82e31a590e6e40e8575195e296c2f9870b27da1ea423892b50c5e1584ae081c707351ea65638a0706124bdc9858da9131118be25595c525ee34f22f9c64d0612347204dc09b03ba0064171c60305c5174e0ce8ac68ab705bc8fa439b8c8a527ca20872326ca4e0c25642a188c2507a147c64d0e02192ca5e41e7862e0d4a0d5c6050ac103765828de8815f2ffc65080dc8137006440e809b23e602ba0ccc461226902be00c80af2616026c326870b0d62045c80a889714b61aec0f38be7033206ac14d951a8357006438686bf1a3615d40d58a6c851b336c0ce8d9e84d311142298e9a815f006440e809b265e02bc325905326664ad2057c0190136225c38686b10d7e1aec057870103ce2f9c40e8a5b061215d453681991a3606ae1a9867d0ab90666697855b051d02be00c881d265e296c184809b112e1ac435f86bb0e161c8c2fd8607087a0aac0578c73297a43bc3868575061252f40cc8989158e353469441999432286a057c11708c2527489a81250cfe0e349a9409b8032026c0cc864d0e021914325914f03a2225c8af914f0032296c1148019103a07440d586bb0d7e0a649bf829f129e1c342ba80ae8333006440e8d3b013505761f48eb8815f174c4c4409b8736026c380801914b6207432683090c961c340e780d70356262440e937f0d7e1aec44b8575015d026e00c881d265e026a06ecc750366069c71040c989de032204dc01914b61c3435f881d112e026c2ba80dd05360a2418490152c3a403c1a940dd8aea346c2b0409b8e1609a4150828d052634bc2388019103a225c38685750d6234b435f86bb013634dc61c90db087a057406e83eb033110ee14d90ac873705ac5fa428f972231ba134c0190d76079a122c8391b12064c65b41e788c25274208894f07ee34ba055c4fd0ac9006600c839b0122091435d80ab0a062f9c38686bf0a0a141c27e8beb25e648c48f9807b01ee1564987867f022e079c380838f256a063c0d2930b051e36541a68ca304d2281a0f3c7230e16414c21e93bb03ce33e21cdc0ab0032141427e85030d762f9c12292f30aca523c2ff860d012a234c5de80b300f631ba122c5510156141428384fd00320a7c14882a5073609121fdc60314da1c2a1cdc0910e1a1afc97992311a4632ac2ac835311964d8c33d8ec10c1e1c040e942458156006428284fd0e1a4bcc69188d3291d090e3d483e71b49089e30f8d82803302ac27e850500323e6488f86bb0aa251040f4822718be091417f8222844f089c05584fd0a0a00647cc86bb288207a42818be70e1a154435f830d0c8a2c2c88f858d0a0e159c15392a304862fd444080850e8e0e6cac5872311a60eb416c8173213e0a1c4e98da922421a0c4c54287850e58041c04227815613f428280191f321aeca2081e91616447c2c6822705360a2412283fb117a513494242278156141400c858d0aa213f47cc86bb288207a4a4f850317ce1c341868b0b223e159cac58d23073a2e4468d872311a60eb40b98227097a10c4473909f0db620f4261838113a60a1e0eb8a1e844f1c8ca2086451616089c1ee821f05b22aa2113c173075a562c10783db038e12b46a88ae1008618dc1c087a50f0a3f12093ccf5033a36f200cc0ab0a0a141c09380190d761afc7d6831917d2089c1a683510aa2153c61f8aeb11024c1464684130ab20a1c38081d3198a36a45638d351491104e7d688d3039a36a44414019815614140938bd909fa140c35d822718c200643858d2d287a19fc38685510a9e55b428393050aca08bc1c78117191a10f420983db05fe0bf4454441387ba32cc0d28cef04d32b84ac594f31626010caff830719d1089e0558505024e0ab468e870b075a0a9c27e867f061a34f438685510a9e140c35d956d0a0e159cac5856502e60e3c08b843b03fe089c134930b0be612cc6a84269831e0f741348097082517ce0b983ad038e03f44ae808488770e3c9a941278156049c149829b05121aec4a786e70aa21afc174850709fa14142b3958b1a4632ac1a9830d0cf62fd421d86050c5e1934380864b0aca561c0b9909f0db6211441e87fd0986)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae00c87030c0a02ac92b4bc3958e0d725dad2d10109284e0b78bd68b4f287434e81170b4e07ec67845d38ba650c45094bb38cee0674316479f98021e7c32a8c2a949b29fc5268aec96f33a346fc8e5f189e368a5bbd1f3053e4534a684b718ba62654a1889d4963f181c2fd82ab1a724d4a582c19d19bd29560c28a4b863600ca50dc04307622b8250cc091071a063a509c989158e30aa504c59715c1280e03d91f29343343c0ce8dd68ba7345479185d31bb9267e32a8f0c92f325e46ee81951b1d245e0c88e28872b245c756420b9536082c0c8839493030f9c73b447388e6397a41ccc95032a2fc2122c839048a06540d08ca892f306440cf8e3292bb067466749519c3237e432a8e12922f397c2d78e9c84cb0994155490f8d1e464a46ec6c502164d0a461c4610832154c348906691530eb41ec83db29e62b84021886b15ba0bcc1b693d4914b1d2418f81eb05c1205e1698f90900f03dc01f4771849a44a2286c50d01a919de66f8d190caa343a316cda31bc219546eb461f8d2a0d0c36245ef9e463aa432a8f2a8b2f12f417985ef16122c3c58a84271d3913be7548da309de3a52284c299284911be2378d3f035e37ba282d5e11d59140618583090c9a461223cd03102f50ff633f86c5066a4322171c2f327390b6625e801922be0b64608898885b30b6417140dd87362b1c1fe80d31812067c06e432f95c2010ca798b1305e60cbc60b4473809632cc66f8e951cee368c711823317b511be0d481a71a6503ce079803e87fb50c412243979572292a1cacda30caa37821aecc0f1d490d5e1f58db285c738ac0c88dd485b3067c0ca8d86850f375c0c88e2e81bb0374582881684172a6c0c88dd6825b338c48540d1921e368a040c4b5133d00be6d181911c4500960cf81951b090066012801902de0d5a012c01906ba009200cc08108ca0ff4386802f01a213f4282808108ca159c096919702e6009432580190d761afc38583ad045e082c7608471098e295433b895101ea045c86395c1061a328c1a681ef213e36a4143846e84170e3c440867f12aa082c04d40d1810211941ca83fc810300bc09680250c9600641cb870d103a0b8c35d80810d621c2c06892b5012e443c16c944118f25162068d01501a10e5e017812d004a192c349854f0e1648fc27e8397012e11cc08a880688e719fc7cc8c7881a3192c33b92b51e86034467d862c81a3192c64e8f4301a217fc0158ad52b822542237c98112f21c7c4bf4357a3ea04b2017c02f06ae104e23283fd903a131a1cbc64b256900be012835d005d035e73f81a119ad00be386839509fa14141ab8465004a04b400c80d7189a1aec35f83db07b2071c117856702e6131c33b8a5500d2045c33f8bb5030e00bc21888cb194500be186802f069a07bc1cb89d324a60e143d2904b0efe212413e86db13410e5e18194a1051f0a3c6cd4395a47e00921aec5070ee10d5e012812d08e203e632584ad038e1c2a06bd1af06ae03e406b4357a35e192c256847301690b8e2a9847115a904b6096870d0aea5174012412d9546009206bd3991f16009c1384025804a035c0b791f5004a1ea406b816f1f6e04b414ec5910c120a5601388ac851f067466b420d838a465a06bc019004a207452d830b26fe1afc38680d7041a4e64117829c841b0064012881d01ae4e6452d870d0d7e08340b5855308c20a54171420d804a1c342ba8025103a1c2c00c86bf0c9a0a3c52d87230452207452d830b26fe0834563828a841b376465881b904190ca670e8d9f1a96165c75040d7804a1c342ba83290032009440e8a5b06161c3435f86bb26fe02dc14e83a9202a0f6406b915f163e26240d882f514090ca600c80250e1a1afc3858607103a296c185937f016e0e5c1d4829c85c7207452d830b26fe02dc1d5829d8aea331a14ac16b0d7e1aec5fb8bf48517349461a4273862a09ca138cbef039908c665d8ddb033a344a0d8c1b10342067c6564227844e187c0c98cac844b3a040d98df2841b0e6c1ae828d14060bb450441b58322067466441b199ba06746d0414ba5420e545e1402580320094a0180b5012a052c2838f5682971aec00c8025016a00ac9b2949f004e00a405b80db00f650948d79403097a1c342a886bf09c2052c0a681cd163e0e6c50383a9075640541c4822506a608c4103858b140a142417a8cd88297006401280b5004e50948d79403097a1c342a886bf0d7609c40e8814b163e0e6c5034025897a1c342a886bf0a9e1aec00c81b10a02141c0da8fa5041a08bc012883f08ea23f403680690616281a012c22f0a0e140425e8ac716f2195441f84750bfe23f465f806d00d20c2c012422f87160ea2106c50719e506d60d885010a0e157a0d8c4bd0aa21afc35d869309c200640d8820d05164d8c14a84fd0a0606d414e901507b63b049b2822f097a281a117c22f19dd0a761818a06836b2b1c0da83db03ae0e6a0dac3ad097a0c0c57082f3036a0a74186838f153e42447418df319ae366c120922a853b308c33f4295897a153c34988a507fa32bc08b8ac7107e431c04f838f031e071c677428b836212f435f8cc5158e090e1218a48841b06c425e86bf0d761a4c00c828b24ae13f428185650bfe18248798d2d12ce2b1c503830307b60b4c6a0841304190a2e385860501560064385864d060606c425e86bf0d76) (ReplayFast.packedGroup 6 0x7242f784b10c0619fa040c08102f917be1c485ef2abd22961c488a52abd264e0a98bdc932344d49b9853c840343c49038200931b0a845b8498b87160ffa040c0811e6e17fc9f694ef09ae3354acf88fd074d261e95983eb029e339a1afce8d1bf20d7c73b4985838a260e15d898193023a324bfc0f526fd020604081c3009e1ac42a586bb0306135c7b18f3727da231c472867f0a7a10e430285a583d21702285c4ab0e8242a2040c0810a92156a040c54927da36b47b184bd1e6e1824302860d0bfe4fb4a7784d7030e060c358854b0d76335433f85a5006623f49a981e90b820b847bb853d038a545414580811a0e142a482c38d120a19fa4bdc19f18612576789899f1d29247e22481be84d309a43b3490ba3e607ea47bcea509263a72454cf251e5a3aaa28cd1172939142ea798b130a16294c71f44d380aa00cc26983f50a3118063008f211a2211fc787480193d6273c87089b1134e184caff479f9fbe3f8c27145db8eea176c7c646078b1e163430486032b8518063008d0308fa3432300c48109063c2a2f9c5fb0c020b7a17fc0fd17690bf617f82fd010917be32793c1116207a417040258bde00946dc45ef804a0644713434d869a247c7d645e58e8e08ac18b834e8b3701a499787ae85534d4c18f81eb0551142e28583b507762afa285cadf075e2bba14ac50b033a067c6854201929e080414f8aa8850f490c32e420d81ea443a0d5c8a9034e06b470b40dda91a34540c98e3281331c24a59402d993e23da00cc02d00321c0c30187ab00321c0c016860502de06ac41f91f4805b02640b5805100321c1c381814d041a181401682948133006438186050bf6026406e828701ee47cc284928f0aea11be2688564851b06dc0d98d32850f00647c08099180a1c0c3018707051a037425e82870b361e7c237459b8d6a045c495838f0aae136a237c099051a00647c084bd003244cc7c0843d180a1404512428780323e0404c8c0508de44cc21e9085051a0a1c4c68987130625ec21382f31a923a6424c8e96850f00647c08099180a44cc21e9085051a11bc1438a0b05e600ba143c993050d0b6636090dc81bb006438186051f020264146883f103a47cc06e82d88a03264c8068f1a87ff0ea41d3829f06a50e5e0cf8dbe851b02649188099051a20748f981cc851b006404c91331f021c0c349854f180a10f42fd86050c0607340488117051a47cc28184fd25e6568403d8cf907fe232c8648a510bc90a3600c8bd883f750c4a5540e987164372073c0e701d23a92096cbb112ba363a064c0ab0d320e9a055c59b074d02660fd869500321c0c301812d051a03247d18315210a3e0404c90b303de1b042fd8d2d015644cc2808be1072e0c0c2f789a705e616844c6898512fe20044c540c980323e0425e8019051a1b040fd9085072e0c0c19081a5187a18b49588a9b0e0617ec34a812d0dde02ac2ba80c88a031b042309135293a0cdc8fc439780321c0c0fd812d051a0dd4055881d0be50cbe789847f1a310a3600c812d03f61a541a686c5226611a412785e5210a080c18190dc84e3563c32d412d815600648428501065e07ec34a80ab00321c0c30185fb22663e04842870714b612f41388173041a181cacf918b0aae0ff433f8b911f46171c360830d045206941468ac713220bd4096428d80323e0425e8707075a42148998397181e0a321cbc04315c20e043d2880f072e5514526460784e202ac52d832f03f6006438186070bf644cc1d4857501920aac234910484e302ac3d4832f03f61a5400c88d3291e137c7d180191f0212f461e81fb06421c1c0d282710392242c360820b15362b1c9588dd6921700648998f81210a02ac52d8229034a12f40fd83211c4a2b1c607890a865f07ec1cf80190e0e0e2c0558575065d2fbe30a93a52be92fae0e390f88bdf0a3c2f78a0097b703ac6104a09903a4dfa461c461226a29f46d68691192117be6ac8d2b156d07ee00c81fb01564214280d211233e154a0fdc0190e0e140438186030c0e17ec8998bdb08d21ad408b88c30bde1bbc1c583a50556093c2f281fb063e56822f7cbdb003217ba461c0190e0617ecacf8bdb0bdf1b04280870714da43722cbc44f08923c22064c0190e0e083405591331f0210f4842881d097a230c99985ef1412165c6218dd701922a0a5edc50100321c0c30385fb0e0e2f6c34786ef206a0e2c0b8921f07492f6e0558575003202ac7c08bda97d301ec9bd4bdb897a230c5b8450180321c0c30285010cea159247fc15b02c236ca454cdef036638da280c0191f0212f40558a5b103a1c0c302832f0aea140486486c11c4a2f0a0dac8a9036a361a454c1b5032632d2445ceb523890cbe00c81ab0e0502ae00c87030c061c1c842832f01562f6427e8b1107b902ae197869300321c0c30180ab022e3e0425e8605226610f484288a909a2061c863883f062e140c5cf806d00d20c242f9888b051e2b1c75248a980321c1c1ec832f0d261c0c30180ab022e153c302913309a244dc863883f045e2c7c19a85030d3e23fa197c01901560cbc34987030c06045c3838bd909fa19fc1c790fa865f02ac00c8707038e0f6434987030c06045c1068f81097a181c2fd9133087a42145ec856709fa140c33f93530b5644dc536942b060622a41b586c1065e33ba454c4bd1152281a5eccced0e05)) (q (ReplayFast.packedGroup 6 0x3cda146c5750ab614040fd89da8493377c0ce8d1683574c14003415f85920b5430740fd8c2a4e94924408185fa0f8a003c0811762020400380fd059e11945fb92c10b16163464d8b8f179a067487040fd800e11a4967409d86360c5c1d24073886654fa003c07308d202042a486bb0d821ad404e815f0a6214cc0a38007258203f40e181c522fe12ac91e94030aea462c5ec82bb0516286c74640fd80e6001c04e815f028e14c402886b50d7619fc91881d11e9653dc46986051149001e04e815f028e14cc04093250a62014403986b50d821aec2a6854908d2001c0e181c522fe1c1c2ac8575030e48f437580fd057606aa07ec0fd09560a3404285e105ba177c9338651148a2e7a0d5c14724762c7c1d28e8d071a2692003c09d02be01cc36086bb000e072415d800700e61b0435d809d02be07244c040bf81ea4cba003c09d02be051c2998081264a14c402881a500e61ad436086bb0a9a1524234851d17b607441ab84bd01fa0924042822d0bc6093c9338ca5017e23fc28081ab134203ac2228006817f089c05f847306510d5e7c085ef0cfd0ca6671832885ff2e449a9428d849207a4a28824682bf01cc35a854908d20204146815f0aea500c4c884d70ab21bac1488b77276214f20afc081051a027403986b50a9211a417f8575097a135c0c181870ab248f4375853d13221294522815e85ff01cc3608081051a4d5c35d82ff071a0d5c1f5819d19cd0e365828da285ff02041469357013a01cc35a86c10d7615342a484690aea135c0c18189030e156491e8cd50dd614f44c88bc32ad2057c2178a51150e07ac1c8428d813a513c146808100e61eac36086bb1c490a3604e80730d7614745ff8f4d039a2b1c918838c83570bd41798986813b01cc35a8549010206ac06d8aa90aea00ac04f8097013a0634375860f149a135c66a86c10d761534234853d0b6e4d1421c82ff1f0251341f1828d140226020d5c0730d6a1534abb80730d821aec36e8f4d035628621c6cd0f1c263a942028e2e84d32eac53981b3191d036e08b818f071a48f2060c6e70ae9003e41a800f0ea102fe0ad81611b3102b6026872100ca1ee43e3826880e7152c04080ad258201cc2998bb517ee152428e932f097a036c07a848d085602fc0d288fd206a15d205fc5970182337c74e8e95017e353a2cbcd191e3a3c4c05f8d78818332cc2cb823f0182001c0ad8cbd1ba2348405fc73901121cfc05f400780161c9400387130e761f0405f87391acd03060058dd31a1203ac6b5815b018110ae7c085310a9229f4150869112aa1b1419a88fd133e45fc461432f9a0a06746e8426987e2487421540eb9ba6067468440ad80e62ed42a680ad034a3f3c47740ad976a01cc45485330a6202045fb85490a96147405685750d1e0ff403d91f3016602547a540ad988618b40ad80370cee30f45d980ad04d203ac47b8e9d009a077c9c0875f0b9e4e12134cf271e3a0cbc20881df07de1d7c3e0939281d708fc32a8f15242a1cc417a83e9181e4b3477f8075153502b6621862d02b619dc61e8bb301d602b475288f704d103ae79387b51e3902b611f86551e2a01345714073976a0204039854901d64cba039cbb512a201cc0d988a880e702045da8bf70c5a00dc4a881550092147441a87510e9602b45df8ea51d5a03b4229871300e608d41208e471cbe39dc1a0829f25492efe5da89510a3a02045fb862d106a1d2c3af8155187a2ecc0ef40ad976a254428e808117ee18b441a874d0e8641ac5df854d0a92152c05691f301d715d403d84d70d1e0ff2056c0eb0c5a04040aa86771766162417b82f5015a2f725dfcbb501022fdc36e8bbe97ff4cbc07a81cc977f082c5ff80eb177d2ffe4a8851d20da2a6a5fbc61f1aa91b767a684bc880b041436e874d20d60bd496640ad815a310c202937312b92fd608286dc97e7420c2554bd98e920b725dac08117631b9cb0d4b89861a274c4d2838095df0bcc2c94a55958e269477f428d851a56ea477ca9b035a22a2310c0df0c4123360ad88cc8bcb23bc7a644ffa08217920c0c18114a9066627f8198928f186c60c441781ca105a071c0e3128d25ce30b89728dbb055436e4abf82a648b2509c45f0821263666a890291bf18dca22481382b24b9a31dc687102509fe2f8827e89f718ec27d454781ca151a46ec68723412336072946686bb1a5446f41bd965e12d458d40ab9d1a388c0de8eaa81033d8c1ae86c10d7e282c16786b90a92020426b923d015626340be40ab8d821afc19a86b9059e2374466917f015523f635c8a4c86bb15241ae855b2072284a2d2c19503262e221aec0811416169455f817d27da500c9799231054a567c26b8f630aba23f41ae8a6d10b20e6a55fc5a501021ac40be940314a60774554c4d7131928661cd835c931b19fc08b8a188b4b282c2a4808109ae3d8c2d28a53131a1572529c4d727da33542ae88fd0abe18242a586bb0d621c3c08b917f19465614abc48cd931a158a2d2c4d70b4a411cacf45a582fa1a3c7b184d71416152c04086bb0e1a1ebc2ae93ed0c0a182447e867f022e45fc397831f0b4a3dda256c4ab0a1612b402a88cc94a30214465896a949b1534abb408181021b045268a0b0d72135c16794ef01560cd433f4a4d8d7e02024cfc1d1039a14c42998147133d282e7b184bc85bf0f5416f499f80a2) (ReplayFast.packedGroup 6 0x8fc75848318b161a7408b480d91564e5a400c6f30e1d1f9e30a91788d6f06dc46646b38d6e19fa0b4c6b302d24d9a3dad6171d091e9e5fe8d1e8f272fec653472f8e5e27ca3c7d25705c91d6e29084470a891cfe08f8aaa8e5f279c2bb89da8e03042401646f7aa621bda375d07323a11ba65278ab914c91b7657c8a89070e2b5a252cb5f16b60e442e48b5485cb434c252400185ca0004389873b0006473a35ac6a7137d1abe3278b968cef1abc33f466f89a2456a328c5c9183d18b635286a715a1188e4f789b127ca270230ed52f15b517be4e789f313de27544b9899c8bc70c44a5345e18672431a2e9cb090aee1e822d2c1bd16c1166e34289e08b2f1a4c89745198c4625ba284c56f15d91296a708b3c86570cac58d404186ee0102039c69509ae01ca241c3d511c511ce8d794da886b535c4f944339c6e0654794442b963602945344405880a362c0c98cb8880b06740c88ccc87232b745ad8b7f151d0e26008848308fa2e1217fcafd076a2d82132c31f05fe09920aec86502ba39ca17ecb63128e2d5a15dc011089e110c63f4289925e252c2038914807f00fc2a480070022162c144429b8c12231c7a5428996762d4c2038b1682a30c4c56d403f82a21a3c91e84d7000e256401f917f117d00fe0a8800712b2152459d868f247a0c3401f854d0a962bf414483a305fa27bc5588a8d023e1a34971836d15b50a26181828916c21c34a81428995fa299412d82e9076a0dfc3d2877f13de380c58b415182a2001c8c04151807e15342a4854b000e335426b82e916762d7c15d8afd02a20ea414d828905fa2a341c483a7141e2b6c307859329f90e2612e83b116c21904425918c8677013c02a84aa86531c3438242bb8aea53ba100c3d5060502061d8886a807f0aec01f854d0a92152c0038afd01021c3492e868f1656540ca7b8707247a2c5c25e9133151a05cc5f5830d08da2d64a2992e90f4a1874312880f16a6299410085c721862b6a15dc03f09ae53e43588caa85270f64383428d86d61b52040c54909ae3354040428b8d4e285a0e8c66f142d06ae3438aa683471b3c3519113207905d684e8ade81b72bfc547838715b902b65848407164d028ea518aec813b0ec4ab9404186ea021201fc03f0d621c3c373804129de48f4a07831b063a11dc23a859b0065010601f870f0d621b9c0038041247a3d8c18694ff13de2bf45188b2b078205d46a1913a808300fc38786e70d7e1aec358854b000e135c91e8f631e6e05f4505860508ee11d466a88f502e6232c0f482a10b8204d40e28b5905162a7c56d86ab075e45843d1904b0f2e215c8ca9003157500fe003809d0d1e48f401f838923023354471403f813a1a3c91e830d007e152444b800719aa27bc57e8b1700822ac48c5833511a62994a0180a5071a0fac6734041800e152459d856b076a047c020817321fa1e8c3d3878b0eb6582c0d183eb01460e32020c5491676047c2b584d70a9614fc7a58f4d0c0a11d456d86a723521e243c787930fce1e448ca8041041e04d420382a10a7a2d4c360893d10810286344916c813b1524003918109ae3354a93818901030e9c507809c807f2d84003c03f0356001c2a5854d01b6162c2c690172c4a020435f86e70a3a15242848f630b1a163c21c80ad158e16945e391f517da02845b940ad80221004980803b191232146208b8518ee09040b08483002a02b206dc03f0a92182404ec5751e6d020664580110802162c2c686730a96153407990170e822edc589403f81023d8c146857301023d8c003854d0a960a3437386e901e61bac04081ab013a12ac668830300aa10d421783a3007e01ec20885ab20d10276327847105964ad2040c54901020a34003809d0e1a4214998959e813b0a342a68bd70d1e152c04080070356142406d86bb013a0e8c1d08293129e074415d84d702fa33542ae923d022e0bf430288e503d2170440042bb99620a540de83b50085074666a8328813b0a3434781d1013a0cec91e409d851a074400381ab010215345eb850901b61afc1a9867d013a0c647b888e483a30a340d58007010215345eb850901b653d41d240db8a320e42040c007051a1b9c040903504a21ba426b83fc8103152c14686e70dd61ba4003923d01024214899870719a20c0c80b83890746230c2d54081851a1ba491e8cd50d82001c2a6854b0dce03cc37581ab03a202041cf918b11a60c64760830301b61cbc21c864927710206040885907360aea040c38901020e920e8c28d0dd248f466a84d7000e1424360854d0a961b9c07986eb035607441cf918b141e0c0c0af908314aa140415d81bd00860ed45848cff14ad074666a84d7000e1b042e3854d0a960a3437386e901e606ac1748cd3080a07444718173074a230c17e914d05762c4c3098cc2880b48f41c4832907490f8e54a8af081e7013c079428d8a920a321c8c99503f62752146c80d05190d5e217803286530bf41ef42d58a0e377a167c18907510a362a4828c859331b41d342a18b8220c2146c2a1051a15d4529428daa4e156c150800720764f0c0d58575051a14cc2e942a18356001c284857505924c2c387817d0ab60a82164c007233e0b243878bd719a20c0c35f85752a2a1c3c38083d908760e9c1a9867d1ee2283a164c007233e14240d58bd705410aee76683e71dfd0a862ba8b710542))) (q (q (ReplayFast.packedGroup 6 0x3ac1978493015a2c820dec16b0d620a720d8c0d5024e153caa88aa308de495c16a8a1924521c3c23a85670a0e3c5c47f81b526ca06f492480eb107a124c79f94091595035609388c701aa06c440e8a5b06120c2c164862b0416567a0d8c0d5031205cc093854f226e48a450c81b1247e07ec3998995161e2c6c58c85d315d906c60938a190a9e48a406a9137031205cc2b39357134209240d89457024e1a4c2a7855103120a5407982a2854f1adc67b42958aa24d8a118c8471db906c678b88ff128e18540de86330db20ed432f95d481ab231c0c3818902e6049c35d870f0d62035440e8a5b0ab60c24185862b04c65134504820b27da0fe4b089365016244ac0d88231052a53cc47f89470ca606f45698960841715640af82cb1179035635886bb118e061c0c481270a9e253c2b980b101aa06c45268a45074907a681c84fc824f049c0f4881d0f520a9c34784db041627844f7932f13aa185c21e84dd02e21b042a9846112ba43c4a6144dd93e6279c3528ed513061cbc1d68f5f28ae3f7c47b89a710a6171caf4443d8d7e1aec44b89f313ce1a944f084cb0d9e20743d4853f265e275421e84dd1b5a43c44f584f128ba158439788c30c0113c62b386e709e20d3447489b10622273a21ec55f0aca23e437388c31a7a17ba105c1e9112e0a9c09381e90f52207452d843d21d6159c997853f0a02132426e8dad0a1a1b0410590f116962d8459d8b1716a61a9436784f102a2062c57e8405237602da286d10d0aa605ac0e692311c4914060f4881d054e1ea452d8127087a15947af88c3080a23643608e24887b1a3c26d8897087a13f612288c30ac110f634786e50dce10f226dc679130110f635d86bf112e259c05b80b3118650b401580290aca4eec6d6867d1f5a4dd2153c1e90f520a9c4f989e713c227bc4f886330d4a185434295df139e235c1d6927e854f1c3c09381e90aea25e441c84cd0abd049e0f4855b02e610f409389f313ce27bc35282a7080f18cc1da89611fbe26c44278f590f6626748c583a30d7e0d32093c1e90ab62074093840723e60922203c127087a07a42ad881d23e606c66ec86e7156d049e21e81e90ab6207409391f303f6207499788c7031205cc29f85670aae06c4a2b840716962cec0c58b17151a132ca2987a50f461dfc3f2949314ca462c7b78ab0880f2ecc360945703120f7c4c141b1903a4cbc47f88d9128e171c36084db061a1a3c4d08983037a0eb43198a1b070220848258ff510ae1ba47ee918b0cd21a94a7984f51665049e21e868f03d2207435f86bb024e4fb42ad91f3265e36b40d88231052a1fec32a8b5316762c5c203856b1a0206746e64127918e156c40e86e72b4247cc997830d024e0a3c503865516962d8447f818b0d4a515ca8e443d83d210f44f989e713c227c44f786330d4a185434295df054d10f638781e90593156c40e8575121507a60f49551059110ce315959e85ab1c3c71b843303220b52164c70f03d22a8c25e82c914720e5e5638f2485931c3c0f48a0b03d22a8c38784bd072e11bc30484d10d2615441568a0f05910e5e027850083d307a41cb83fd90e21a4c2a78189226e253c0c38573118e1aec06a85a70bdd0e5e0f489f313de18cc167c9f113e6279c35281730312273c3d086d92bf61cba153c189139d0a8e1ef81d283d3143489b850d02e607a415194050342067477993571b7d0a8e16781e9831214342a881e905460a9a16cc3971de50a9e0c184d127da20fc2ff860d1a7a4bcc475929f0be50a8e28681e926ae3bd428184fd0aa217cc15182d90d260a9c4a542a398e615649ab856702e64efc91881d3075a0f7c131901d087a0ff4151830d1f2517ce6df819d19ee2fa404a43fd930e3c5a0f4c3a703d24d5c52841e9874e14340f481fb09a220fc9798a0e83d314343c384fd0ace0e9c0b986930aa2060c46383fd182a2e441868b1f133e098c86c82ab03d217cc0e3954a933f2a4c4cf48d9897a2ecc47f43fd8d8a0dd41fe48c781de23644634787874e0a44152843d98e6024428184fd0306156497987872462183c0e983df289a0b6c32493e9087a2e7a286c1890e1e253c2a786930d76143438786e7074a2914528c33d137d291650e84d11a8a2e447ec450d8e1e07744a786e70a1a29146ec8a4d830e48fc2d38921128215dc4b24a45853e3f646a245a78b4e351251ccaa30e5d286e79f84c307022bdc580954d15e1286607b8094941738a448b81951b7e141c7794a019fbe4a5c3528ad0937f20fc30490c6933f261c06d49918fce41e206dc0db16c5261e3f386db107a3cfc261838116022bf494b8ac291c72d7c59d856d11c5251e57b894716010ab6a0a84d1130248d40e742a7855a55b415393170cfd02568f980b3012a11ba4c0c67b118e523a4b7c4d108de2c5c5078951a2ee2ac247ec603019612c20f4c4d11f6607a447e494f8ae655c2280c0550a0224824a5c6950d891cfe39f8b32927b24f457b89478aee2bc249eca95299215dc568429da46a0a740a648ff96c22d2c2bb8b2a91fb061c0c188f50a062e7a47bc6750d8923be2b98a388fef1fdc5ae48e595263b72471cb6116962d7c59d8adb2c122bf2466cb4b16be2bf456d94711675230e2ff8605285922a6119823d1cbd229633986792c620042432c2ad067e0a9a425c6730cf619e4288423f847a) (ReplayFast.packedGroup 6 0x1e5c429880f21260acc21d8179127624fc5688aab16922c9493991610d364654419826104be05dc17c82f702aa107421141798c5a3f744278f5910a21e5c3c58853101e21540bc95cb123616cc41981cf154a24741098211083e109493991610d364654130817705f204dc3884179929a2abc56c84f116520c44510869b06da1e440bc81770bee097c17b83310e2a198c21083f2887718b47ee884f1eb2214c3bf946f10a21e5c3c5843b127e2b445558b49062649cc34d836d232a097c17c832d02aa173221dcfdd10a61f5484982b3087612945528577084e11ec55044a5aaa6258221dcfdd109e3d64429877f28de21443cb878b155e2b64188836d0f22465434d832d026e5642085c649218e042c3a485c485ff351c31682c907be3f744278f5902a229dc8b090930ae612f40ca8ae11df90bf6189868d23521df43c4429d95064b2c5664221953229c436a8aae82a342bc41b8a98818b0db431d4067815a019c0a88b4f04420eb45808b6316c22b7c1518ab516ba0c4c062832b2492261c422883d02e61dfc40784c3154651bc5978a69109a171c09287f684432d8c5b08b0101de0eb43878adf06261ab41518ab50d2a0a7436386c316ae171c2c2868305fa08842f48401167e13242f0851685470c4c30a868706da18ec891415180ce0eb40a88afd15ee2bfc31986a51fba213c38b85092491054603383ad05462d7c5a686a51fbe213c7ac815108762d6c1d68b4d0d4a3f7c4278f5910a61dfc56e946f0e56410c53381730bee0bfc5568b2c85ff18cc48d8b4105fe1a6c559415180ce0eb41518b5f169a1a947ef884f1eb2214c21d8add0e56410c0b985ed2ace3c5c0a8443b951e42bc56e42a380ce0eb421d84a505462d64801884f1eb21c5ca628f3b12622cea151c43b169602b456d881f111a0a8a252cb4b0d4a019c1d6953111fe1bfc42787e7162e1c5cad9443b80ce0eb430a8a01109e1c5c92485671eb218cc316927f0cca0e040b9878e85ff171c2e4956a85472ac45a9829d8d2a176438786c282a3192459684c1163103165b18b3f136e511c421829c80cf0314056870f00ce2d3c5808b6315be0ebc76e8f031e020ea41d385210a3e3bec2f48f8d0d0625a2033c70f1a8e3b746338f0307520e9c03382a31e2e11c432780cf0876461a033c62d02a20bfc3198615140249fc42786650d0a3d6438b84a515e6019c4a344a59e763d3c0b983918ace1e3a17fc8e300ce23fa151c4a528860e42110c6cd0d0a132c39494c4839f2b4448d8aca80cf033c5519457030625b403341518c5a073c57e81511519073e164862d15263f744278717054649320d5c4db218d036e34281aa818b02b42c6870f0442036c6098649039e1a5436185c70bba176402080c50a1a0bfc5b08afd15b622345a9450d969a2d8c57f8add16aa2b141898edd066a431c2d38b3c85ff0bfc5a78b0115be2d5c1d786831e063c0428f85e885ff185431686330a1a1a0c57c83b5172a1e7c53082e9230d073e05683a71dba3bbc0e78b45158236fc08f84eb0e7e2acc54e8ab52c122a620e7c6930d8647ec03c816d072e47cc16040db8e1e08842c68a931dba0ea41d383410d2a0ddc94c923501b605cc0e742218e1e02b436386950d260e9c76e82ff152608845628b628b4f1a24a964221815a15942188221169e2c0459f89b715be2d5c26586ad062621f2218c6850d062cda110c6330c5a185460995f50a1a49fc93b88450b8e24f43fe912b2902088421888e71ebd1436319862d0c2a49fcafa9277127a21143fe84e30cae0ba4259951681b72a4c06d850d16022d845ab8adf0c2a1a0c189866d04ba2a42286c62d05921b7430d850c8acb1a44931450d8d0649fa280cac314f62a748248afa89fb2b0c1db8a7a89e31cac56c44dd95ba2d6c2c98a8e87d30a3c1f48a48887b514c12444078d1a178a202c30d01390ff64268b5c872f245c6df43838c3a2992197c2450dce259a0a8c15123c10c2e56882f30d350c261d091bc85ab159c92442cb965a56fc58c42a38fce0a8c2048508859318cc8ce42ad855a254458b42ada41e49242b78aa085471f9c36d41e983d22a3214ec6150dbd0a561da8d430df907a654781e9150909263958a76841733dc0d08ef283d32a445408fd5249906f682581b590924922056c0ad00322d2c4f7930b036206d40de801913de2d7c59d856d151a1bb457e83b1119906f600c85510d262d2c0d88b5f0d9a4c2c54689590dda0ab44b78aa324ae2bf41d6883d162e1f9c595856704ba199ca8941b5815a00644f78b4b03624c2c5468173036a2d7c59d86850ada1bb457e83b104ba413a0dac1b102bf057c5af41b1a6162a34386925d0e0e44cc59583d916b22b6cb0a8afc82bf1a4c0b9930b151a256437684db030e2bf48638b170fce0ec412e83830ade54f44c887a515622d4c3bf88cb2926103c34f8a64824f2f240ce8b8a81d720a40e640d582be0f7a056c1270a7e02b44f989e713de1a9406a881d14b6278418484cb01d63da409a8bc52b721cbc80486f681d7278431981730312156c4e7840713e2185434295de81ab02b4093854f24520354aa88aa314721c3c1cb40d5815a27bc4f9863307fa0b3a056c12701aa06c43d4881d14b60c241858f6902d64c345e28553113207a4adc846908c22f9c0de85750d1e464c14c8405036a)) (q (ReplayFast.packedGroup 6 0x15aca2e88b52b362cfc2d284bd19b63394337825114dd062e5b08a6905ea10ac4b2818902ea23a461682012b3633720bbc18912ca03ee1d088e8814706245b08b1b16c60cacab38b2f0b4a12f4236870f014629a47f587cd108a4922051cb6303122d8430b942f156a2b7c8468e2f06da0c3c42288dd0f9a065c24440a180ce0284051839f27f60624a1782730606534c70d40a38146019c0508aab169605dc0c48633074251e41858a8481471a94050806706f6028c0c58ab101f629940e58b3b15b646a444d95d8839725640c490930ae63d5ca9886f7116e2c5c302885310a21dfc3cb8adb29261e4434d8a8d041e0ba416f40fb9562062435286cf0742099c18488ef28f20e648db83ad16760b241868fdd099603ec42840a380ce1a9405080a303960f540ba41cb80ce028434781890c6602b4a6981d5075a3f7c429877f0ffa54640e584e30cba51747af85c7096619f419d927b01b107560ba80668397546431994d30cba53cc3748ae127ca524c56440a383121a9436783a104ce0c2447791b728f20e641d6830d0cfa3f7c7af885310a21ff405184cb01f62a8453895bf154903ee346811f177220ba051ca83161a56fc59040a18142028c5a58b4d16661a142b681d52a6d028e35280fb00ce57340e580ad00ce028407d95cd0d4a0c54a67870f29a6028c5338a8f0c3205e61df8ccb0d961e7a051c6330c2a05e434280a282f32a0c09bc3d114b103ee09b80a11696019c31680fa826f02840bc8b5f16762ac48b388430f1604da0bcc0a100ce1a9407dc17915ba2acc07d8b3c82f318cc06d8615014749fc1d681748143019c05181790141075641e8f3f28122b420bcc62d02f1072e5af8a65062a533c1e88a8c82f30c540c494cf15461c3c18194d3097a07a4752950707a21ba20bbca5d27ca2b42050c0a300ce0624551862d07560284a3c81e882eb06240ea88d681c33bbc70285231de9028e03380ad03122a8ca17870f0c5a02840f4947907aa1a4c36386c304aa29bc8fd90cb039648c409640a1877e4b0c429884f0ffa1c5c15682cb16bd019e0508b0100ce2bf43478af70d4a02b40518a4705ea18645618d4705064ffc3cf40a381422c0403380e115ee0774315817507462bb4051826305fa513457d8af1153e2c8a051cafd16022b0ca0488530ffa351c576861715e629ec1ef82f3284639e42e39211024a10640518ed682eb028457e8b0101c22bcc54e8ac301f7502444d91a8814302845a780e100ce02b45b08b1b0c2e03ec534842b04b60bd4140877b098605d207dcb3f163615ac5b084cb01de18ac0bb83a315be1ab40bc826305fa513443d8b2f0b4a2d5c3fb846d0d1203ea0bccadf075e0c4c3688a9107be0274179892318961e8c2c9836b105e2d74344856516ad05de3158b3f163615ac265868f01de2ad4346811f02ee1b1c36184f506d6171c3ff886d25c61e34548880504c63e6ca268b57165e17641fe4177956a18ac5b08b1b0c2e1a3c0778779014a2a44131944d097a16946db86e71ba902969ed93ff2bfd0286070806702ee02845a583b5161e185c4b98a5d03ba18ac131944d164a12d405283a305fa21ec5a48651168d029659983b515560c443168ad1235617d2050c17701c2019c0508179076a132c352825f162e299456d83830ad6189405288890be254c43e787cb28ad097e3198fdf10a6213c3bf8f5928de290c5278313208615ac33882570bee1a24530858b0c4e1214a2686e881431a940bb86d101c2019c0ee862b04c65134a988d4704be0fe41d1887b0ace3f74429885105fa084c59d8adb16b22d4c26583130141084e40787cd0d4a084c26582fb05fe12d4591889116a10bfe574884d16290bf61fc8b811826155450742fb95962c9c18986890ce1084e5868b21042615dc17cc64904c1097e31581dd04c65134a9886a51fba097c4298851109e19245c08797110e083c17c8aa1154a15dc1308ab085f3073c84d8acc84c3185c260425faa621a947ee884f04be073c1098b3a84bf2abc55094f316462a92109cb0d16422ce425a8b22839f132c2034177859205dc542825d24e62b420bbc6a515260b2436880e100ce05dc5418a8d14fe29dc265897306260bf49398a3d2a5a29c412b8689074621ec544417996762c344b98a5882ef0f7c54986a505923f744278f5910a61e14857945302e62b6c1798f6d238904de8d48ada8217109c27d40e181c2019c8498699015a15cc897912515ee2bb45808af115fa2a7c30b8b231fde2bec42987fd2936559453d85c72255038603380e116c22b7c085959314d2096c17a909d0f4a1dfc7018b1a8217019c0708adf06262d840568ab506da248c5488adf156a0db41898b6101de2d3c34c90930ae62cbc2cb866f224a046c0858b5d026e1e943d1880f0f165744426832d2b2a2d5a09bcadf075e554c87e40e180ce03846a3862d212615ccac995311fba214c427877f0faa3d6409b8177070651bc52e946f14c6295c2bb842708f6293a0bbc4d11826283c2ae413787be534c181843d032a3a2a070c06705fe0acc6a3862d0d3202b484985732a62165c3378fdd0802449408d885310a2213c00887d50f2e3d64085817712ae254c5a58ab116b223fc5958adb0eb2288421388a112361a6c8ca85f709461274108813701c2114c17d41778c5a3f744278f5910a2) (q (ReplayFast.packedGroup 6 0x55f40a38280851b01e466a807d007e0a6c358923d03a6060c06c831f26a61c3c37293a72af901f603c8cd50536135c0e985390a6e051c1468f4b0bfe1834302847508ee230cabe8c2d177a00cc03e80d926a6079442086770b810a3603c81d30e1e062426b8539028e335414d86e70dca1b84abe91f3247a0a0607b82a884e70a44152860e84e30cec1ab84aa84bf19d429c42578092204a128c14506f105764bd815c84930f7c1818a49051e0f2c54b42278a9a152c042422187761a9c83b926e843f2d1409991bf258e1de20e9c07903a6084e38690531e9a071426b95a92b9d080e26795570a6d074e38681d28403016c6aa8538828711442a14131826604c48df814283a701e4100820303a60714a8a82010ae9074e100820325ca01e410981d307b2135c79b8183239a14f422d86b10d76328c7bb41d3a6161c8c0e994bd180a01f4657803f1b89084e2ab86ed0306473429e845b0d621aec6488ca30871080ea938078840301e426795a90a361a4c0a3805b040247a43228781183a328a100d1e90b72146a0f4c4d10a29075603d8976839705c42a941b582e6559a0cbc6ab0c7a065a064c57301921bc20d8c6cf0c8209647a341aba77e0b0205ac0b52b2e02da0cbc215076e0c3c1b6879883270edc31e917081b3062445f80d881bb07ec94f80dc831733dc0c98e2882f3087c2ef85c082bf09741d882e2823f504457240fb862645848308368815b171c5f0409984064a62033c06700f2026405686ed139d02b692e89ef138202b44f6905307b62bbc4d340ad8c96469c05689a68133019c376809881af1c34383409980f202644e7806700f2276c4f389ed2616269cb0a89c0813301e44f789cf00ce191404c83db134e02b4899870d00cd02b604089f081331c8c0334081876224d203cc0670dda019c03c925d01ae01e403380ad01022bdc5a48ad10e1a1a3c98586c7051a2a12040c06701ae01e4056870d0d1e4c2c44f86c3036244dc38186c7097a171c301836b0692266c0408afb158629ec2808043042a0bcc8c583031cb50206386870306d6180c38383ad03621a3c040829d0d5221344058f59039e10f4110817323160ddca698303246a0264113408181022a2c56c8b15215e0bcc30b84b504e103e6412942281af01e427280668147124432d407980ce1bb403c40a186da4f6203cc067015a01e405086952616028c57f8b5f151e03e4179861309ba587c5aa40a3a616028c57e8a8d15b60f0c06b40a3a61603ec0bc811f20a60eb40c580a302be412c42494c502a32bbc59c40fb95e629ec27e86850ada18dc17995f51fce21242e3871d01f5047e9858151075a05e408f818b94ee2a14a918a8282f31854b0f84310dae20f4261815f14ee2a14a528a8282bf42bc05141518e46047c53b8a8513f62a0a08fc0a3215e412c42494c516662c84b0a8b38814723c44768acd0ada028a07ecb1d11bd03eea4183ec8143019c0508b5f1632185c07ccadd15fe4c2c54782f30762097485784dd0f4a191446f40a180ce01e40508aed0ade2bf448384d10d2a4c2c0d58a0f14f6234c179863701fa12cc07c8a9e8143019c03c87e709a21a54985811f01421c2c1d680fb2096212436d85670ade20fc48a8a0e81434c2c30280a108de20fc825815f0ace06d208fc30d062623cc0d540fb8d2a55cc1c088b302e6234c0d540a18c0a180c23790c702e60c34a86824880f3019c03c80a081af2cec2b688cc8143028457f8ab315ba2cf408f868d26162a3c1b692e28143028457e8a9d15862bcc30a8ae70ada047c052c36d11b9028606d80a115562a9ca528a9881434c2c0508b4b151a2b6c59d83c32a45028606d95f5107a130c42180a50e460eb40a880a0814b02949968a84814b0c449968a83288e2a2a03cc0ad00f2019a040c6370c622a2a03cc081074e4c2c34984d10ace1e3c41f89bf0a2a060c0c385ff1f4a01e48cf80b301ae0aa4a694081a616020454e8ab111aa23445598a7101470ec41624081a6161a4c0408a7b151a2a3c050ca77075e0a8a040c0a115fa02045af40a181422bfc56184fd2b4d02861d880a510d6185c58c4067814603ec050839f062a019c43880d881f7019c05089f3014603ec0bbc623133903ee0c4887101f5028e03380a3139e019c4f989e701421a944f783b51fbe215c38e884f1eb206940bb899d05ea24e44b987b3290e0fb20bbc6a513de0ed47ef884f1eb2214c3fe863303ba18ac1fc95930746159c4ea89c10c2e49cc8578257134e491ca2682fd0425053e4ed8ac71645028e03389cf13620c444f989ef0c6602844f386a5015a06941da89611fbe543c0b985d10bce213c3e48f59039e1d6451089e10bee1a6484985731472276c89789d5158e10043eb814f090d028603389f113de18544f980ad0146028418a89e70d4a0624a67942f0e1e269ca6981791339028e0518067139e27c44f989e70d4a27bc31983910db1028e03389cf13de019c4f889f313ce1a943198615059e166caef40a180ce27c44d88067086a2704033868713e654e44f740678142019c0568b1b16c2185c0778189014605dc534842b05ea065c55a818b146e2cfc2b594df15be189c8d4878d0f9a1dfc7f5949305022cbc54882572899065e18a839f299e09cc1818cd683172b7c5b08a6905ea10ac0c48b1b12ca2ad41b6818b0ace) (ReplayFast.packedGroup 6 0x32c01f800108ca180c0078b6f024e005c3738703011e17f43398fc70f52136a047c0ef03ba180c304867b0b1617f42c685910b1e4aec7e383330f52296c0e588c9040e272a00bc0cb007e00043048673002e136c027806911fa4dfa00bc0cb002e1afc007812716de00fc000867b011e0d4c04d80192301026e2c6858f019600fcae086030c1203bc95d84b1009e03d412280cb08ca0ea42ba81ff14e9023e2c6858f019600fcae086030c120fec07792bb0962013c12283a6802f003c0938b6f0002032c01f80790c061c0c077858d0b1e032c01f95c108ca182433d8673257612c4027820d01ea09141d380410d8a0d4c1de8016801f1634065803f0002119430191dd244a023c2f540018002032c304809b001e4c6c2ad9357107d003e06580010136046430480ff0cf2187c007855c8137000433c867b0ce6090ca47400f8a0e0302000c0ff0196180c33c867b0b1a16442c7867300020094007803f1ee2152c97a92ff1f5a010410d92ab01e212b4150400f80f2000606586790b1a163c000803f0a964bd497f821b0a7a10e43a080f123e5000607f80cb0c0619ec2c6858f2b82181c00092f5178e2dbc0939197257603bc38180190e161afc3738a6d045e0d4c1a881ff25aa4bb456d8b3107d628fa000c0cb0c0e16342c795c101fe180c33d80d303f61afc91b821b000203bc386870b1316280c33d8fad0b161644104809a80034b6c0f380150022100498085830b16163495d8bc9190e311463e8c9717522f8c24a8241035e00040078527144e28a41ad8595034507ee06586030e06094407740ff8196182436084690d7603fc0b781fb240a154a0fdc6790cf619cc86681fb291d03fe065867b0b16163407f80cb0d76180c38180ef04464bd4093803f0c0e4aea111c0cb0d76180c38180ef04a200fc97f80910445094630392bb193104666aa917281ff00944b5957a819703fc14492370292032c27c8119111e119c10bc07b098d046600884010cf21d04aee853700f24fe415c8a2d164a2c3c10b8bdf03662ea2065c0ff246e05242c685910ce64bc4a1a933b09c2315495592ef051a046484b80cb00a2136c8ba40cb8022113433c8539002a094406582b882330a342c680ff246e3e841ba858b02310a3607f9237029216342c892ab25de0044144933b18aa1134978943509c200ec61d8741051a425c0b1905c851b180c33c86bd2bba1c0c29b80ef00f24aec62c428981fe19e491b90e9043601547b882b912810996127834f1f490946008803b02c6150a11bc6730d86095453740ff8c1219e42ae80ff25ea48dc45280110c06162c339857505121b9c12284db0e0652e41f090a281ff48dc45286790b1a163c02e821b0a7201e407f843f24621d0207fc679043614e445280110c0618242c584a90572034c5a3894116662c942018237042e03fc5d28ba917422e4c5b58ba680bb01742ba42458c1216442c7818d1191090e97990e8844758ac05941fb8ce6156ca1a86c683d701bc03484c683cf05540b08bd483a71d1c0f38222830b143c2ba414b91522f3a098ca230ade28ca075c39b146103760038018803b56a4182851b08ba007203ec14b030a00ca012c1eb00fa03ac06e8079004a03ac03e81d3026107ae03c807d004a03ac09881d31aaa00fc16041d383aa00fc35c91f3048504c6075807d00f204c401f82d900f2586c075c07900fa0094132813103a603ac1288245038607ac0fd4265ab52051418240eb80f2009403e80eb04a31a3c361825504a24732075c0eb031201f403c813103a60992140d1e9183a146a0e9c02503a607548f941d3a46203aa0a2c14523f503ae03c802503a601f407582550d860c14347828084cb0e9c160424987160e92012c249004a01f403c868f02621b1c01f957d0581092603c807d004a18ac096c68f251e00fc363402584920a341d5829900fa0994012805b02590a36012805101b2099603e8249004a016c1d3839723a60b02012c07900fa09248668131040200942ba91d3195d04b60c4812c849301e4098807d219a092413282818aea25e2132ca6d1305092603e90dc804b15d401242458aea0912121d4950ddd087e114822b00fe2c0a0cfcda3033e3aa2100c03f219d07ae2ab8538828f051c10041d3826201e20c1c4cf0a2104c602d95a90261060614d95b10bc9057623f8540828f133c09840d59e960a6c4614093830222e203ec1d300f2135c03e8f3702fa53bc2ff860d0c0a18240c180d50e1e20043478093007e48f429c874900b6070c0e282e7152632c206ac07900fa05f40c18f370c1217fca7784d703a61c3c400868f074a00fc91e853904ca016c0e288c303aa057203ec0d500fa074c38785730dc2087c19740d5831215640c1807d00f2135c0e9814704920a042b986e50dc24b9466a898103d61afc06a824283d7335426b8981247a14e429b831f26a605149b981eb274e16ac881860f0d924f242db9016849301e426b81d305021b841248cd50a961aec4c0923d051a135c0e2853d0312060c3a48c91063e0f7c0f595552a9210e2146c2810ae64b940a3807d07d10926140857325ca1b8437281470312060c03e807909ae074c66a8981247a14e415487490386071416e82488503074c387414783a630b203ed23100f2335414d807d0d6200fc91e80d9051a3d2c0e685ff1186))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7c15a8b3284232b34494892d051a2964a3a909d0e3e0a24331865f0f4607bc0ec81db16661e5c3f49001027240dc59c852b0a5a084482f428d88e21aba144d09d2096212416a8f628503192caa7870a84ff2a0c566961f02a109f634195f484f3184c35185c90f3e49042ce4273804a2782110c311076a18cc1b689d9034e0882137c17312050996319861904b624e417a87b304fa0fb432e823908a605842a342518e1a4a4a127c693099e03fa0f4c70103d106c613f81b082b30564080883509d646ca125d2b50956191cae04245875e51c2121d60122c108de34885d90c52170a0d5c1ab072d042e354810a81973b0406542238d2a1b1c19a81ba843b0f8442c401d860a433412a801c800300041394169800205a210dc001067d08360009366841300044674207800209ba102c00105a107fe000834683f7000426641f180020af20f3c0010f55077600088968377000491e41a380020d520bcc0012b410526000901e828f0004a26413f80020d22099c0011621045e0008116825f000419b412b80024d0a094c001256d01660008058824f00048c84119800248ca089c0010225044600090c681ff000433f40f38c2a5592077d1750501034e32f9536819700ac0188475115901f6950807c818342e48cd40b5800205b488c86b2816311c4a3d40af9fbe580c35a408f9fca512a031c685298d007600e90cc80bf0edc8b8405d822221d2007c637001d015e324817880a71a4c5834045862a240200bc1630ed100569508bc080231104097400f87623f12000c00f011e4c1404780af0cf6005c02f834f0b1616448e0800f00ba1aec00080530196015415d804500a2015c008935718ae0e2448a4011802200ec00a81e70e4241ac05a405f802e023c057800f00ba1aec000805700d6017a02bc05300a219ec2c5835106a64c2446288db00ae316a000c08f015e19ec00b80c1069e003c058816f049622642fe80630de60174000858d0b1e40e40a491f50e8215242a784390e1e00644f489f713ba109c62840c1801e023c982808f002e003c058816f0002476c09580c1004e2eea031c00f00c602c2065c0cb048208d460540cb988e08cc60d40b58022314c5be885b17c902c6057808f002e0d44984867b06a619cc26d8ba2815f005c00786bf18b9023e00b800f00ba1afc989405d98ba005e6b9800f00c6003c339805d002e00fc05783bd011e1b12057c0af001e00fc047cc2d0002023a057c05d2571005e007803f0002005c047c01913dd005e339805d002e30b43624017801e017423486bb0cf602c41a98017011e00fc05781dd074a15cc3d48244815f4f0c00786730aea154407980ae8163162c2c6824f2af5005e000805d001e1aec047858d0b1e00fcae080170022322c6038bcd17e2312411c868b264d02be0088c8b19322eb45c7844b08fe1f62047c05d043a003a02ec00f0d8204a435f8001002210042c58bb713d5003e00784f9246e03fc02e80af111e023a057c67b00fe0992047c0ff246e02bc02ec001011e180c00784f900ba0ef491b80ff0c1619cc36393470bfa1dcc15586e70e1e08bc385405d8ce6003c36386e70ace03fc91b8149021213e42e3805d00020044200858b016230ec2ba84e101a6275406580b4802f005c0dd87f881a727ac9f989f0819708e497040b5800221bc43880cb010e22ba007c0ff246e4cec00792f1277e0abc05a86bd18b902d649b81271845003e07f800f267602be00080b10022100400080ae816321c4874400f8002003c047409b933a25cc4f7400f8002003c07f809b016205b41b5867b0b160d0c37385bb13d627c408c83ad05d242aa04dc001001e026c058c011080202beb1b89d4813708dc07f400f8002003c047c84b01a5003e09f86bd01fe0004301860b0cf6162c2c685910ace02bc1cc800f03ba1c3405a91af01de0dd4955959905c20f2c1ef90e118c9003e00a800f0002162c2c689f113d621bc4f69143107a130c04784e1002200ec62a809b18b6172c82e408f8002273c07f92f102da16342c88133261a0c8440192ab1382427404740af81fe04fc35e800121fe0d0c4af80270162051c03389ef015e262209fc0ff046e3172094c011080219e42c58673049a0d0463741278022162c5be8bf904f2316a08cc60b0bfa497c09f40ff914a0004069c0110b1653a44f040cb801e0004008803b0e4241748358c8126b22e1a060c2af002210042c5963717f2275c4d681f1132d026e0b18c54811f2fe44498c0c80bb058c3cd4017809a011c5d0400f8022112c2268c808003032c00884010c0619e433d85fd0b1a16442c7800108ca005c007805d02324c6c2ad81090292152404786bf0d764c141a78865040a01b403d80330bd612fa047c0cb002e003c02e931b26ae082a02ec017001e032c000805d277e228a02ec50700b9003e065801702de0004232803f0aa6003c08c8129029a00442c6858f019600fcae0801702de000423285530a0e003c047844302320d2c1a184e10076005496d81e701361aec98280d309da030439087b90819034e5c681a1192503060088401180616640d08b748137005c065800f02320d0c000861f077a4ae2047cb83034231ea00bc001002e4bd49df92fe802f005c5e38679011e0774a78408f81960004232803f002e28740e5867b178e1ea440c83fe802f) (ReplayFast.packedGroup 6 0x50d45ce81828253067c090c0e9131104267538023010e067c074807502123a3428e89b10d2a26940948e9d088e2624753819f01d2070c6a780df002d00c607680df1d4a24246a740238642021c01880231bf2043c0909521007e3a12090c087004637e47d08da31d523a9c27581091022028a084c067159d008e74680871f42368c0cf80e90202008c41a93230a3a0d8c0ea8b671cbe22ac0b88ea70d2e41fc74e8e951e8a4a9c7c640239b46056c0cf8ea901d21d2c3af8a151d4a3aac31080231a9e337c04b91dc817b00fc3da403186423aac04380751bf23e846d1819f01d207545b380bd106a147429185291d4e3a740b886c10d724db449381172656203427785a90a0a00ac01884d313c502f604380751bf2368c0ad819f1d521d2c3af86210046353c9188cde810f021c4c1832121ba09242198a6c810f260c0cf80e921ba021c4be914b0d2a1b1c06e898e810f260c86e838b1cee05840cf80e9038e07146a78df91d56037c310875f0ec21d0c3b581211b46021c4e091330e1204240e28df906de0d8472f8747043e08ac1148e47067a078443c81f3226e09d411740878e6e3aac1ef82b3110a038c05e8cdf1d4a021c8ee419f9d52067c0ca81a11d0a388c66f933b021206dc4048982836f3aa474281951c46067c99d81b71bf22f4c4c141b7833e3aa40ca8e231d0a4cec09a820100cd03a60748df903663aaa074c1a51d5606dc0d681b91a9e388c746810f2212025c074818e850345d4918838c84ff48c46a7427d804a0d0c74242738fa634c2137c25905da237a135c48102fd04ee08283630275094e02380e5006a4e02123c03f1f0a40d412991332af507f631e82150f0504fead4813f219d03be08c80ef221251da0f6c9550d2216a43509477025e1dc20c4c70d1f4504de386813713121c244e789a7226627bc4e08aef13d905461d8888b013904de3868293131103ee9f190bd09ed028e06d8b3f01462bcc37680fa81b7028c57980db1456019c4f08025026e2cf418a839f286504de06d8a2b01462bcc0c480db1456028c5798acd0d4e27840128151150650bc09b415f89421f541e9415182a2278401281d7145505460518af302be0e7c0a8415f83da2cfc0518af3167a057c52c83150d2a06eca678b33145640a4427871705ca20aa0f6c0a3202a2bca0afc0a315e60e740a8d3fb01f728ac06dc1d713c1028e56680a3167e2ceca04884f1eb2036c8578a8281b72b340518b3f167650244278f59213a296442987fd0c66036c55393d704c6054459e83a301f6491c3278649166e2c8459c85c928962c320a8cacd014607b459f40fb959a028c59f8b3b2812213c7ac909d14b2098c42987fd101e18cc06d8aa727ae0e8c8c29247166e03ec599847105fa2c84ae88b3881f7036c553892f09ae283a051cacd014628ac1e283131676036c553869502a22ccc00c86ad027203ec363836b06ce1e547ac948913c103ee0518a2b2bca1c3459e80a314562b340a88b3302721ab459d8019078a0c4c06d8aa70d2a4f5c1c080fb22461e943d1820f0d061ff43cb8b3706ce09fc59a836b0c9a2ce4364815f0c62171c5908ff5051a29620a8cacd014628ac1e28313167607f41c0904b109205443868b3d04fa492459b856704fe19340af8f631641057e59d904b109209f459b87a50ffa036c553863502be171c7fa942714b107f606d8aa7035305cc4c6415f9676036c55387a520961ff442490c1166e049452c95b71619054614d80a3959a2cec36893d702a2171c0fe8a5904b6427417a87a50f0a1ff40d48b3d0e1a1c247c08a8304fe2c8431b815f166e028c81041a9959a07f452c909d0f4a1ff459d82f502a2171c0d293d70352517c8d38b2083fb069406d8aa7157a2cf498581a9967624a4541827f060e2cda0a8cb3b01b62a9c0fe8b3702a2296455e8b3d035209f20a8c1fd166e036c553826b062e2b3459d8695213a412c424827d167a1c343848247150651040a8426b959a0c4c59d80db154e1a5413782730d920dac491826a84e7171c9858a83159a2cec9eb94232c26208a137cb3b01b62a9c34a81bb003109964b9826483db223459b828903da28aa108c03f0445036e19080db167e0ed44f08025145645548258857051d036e14c832101b609cc51541a9907a130c13740dba7ae0a4459e920d107a0a0459f831109862c341d98a210bee0c8406d9123034a2cec0d481ad042106a659084b503510a4638683b3167e0a3c148884e85330a6414dc37b1f450a467ac829085330c841394291a2aa27820d4cb210c6a0c4419093d701b6483c422883d0faa130c1378a2b0766448c0d481ad09410a3e801901916722c8451d86fb16650a261e693d7050220f436d85670512412c42b913b20522c847b18b328513579479d41ed83da20f4261826f167e0a064318acc84df24bc033930b15064cb4a29826f154d07b60f683b507622cfc135d30b150507b60f681fda61609fc59d41eda7ae1b4c4978b3f08121b5c36d8a830cbe199406d85670bea1e5c7e988f503fa0c5c1358acd200207b459c8b3b0e1e083c4ec883b06ca05cc2e3836b11ee157a0bec17d00cd08469eb8a2b0766084459f84090f422a0c0b98f4d08e22ccc814884f1eb21c5c5cd90c114b21abc59b4211967628ac1d993d705022b341898211166e1a0c89181731e9a)) (q (ReplayFast.packedGroup 6 0x37e40e287b4808f3aac03f802b1c46012c01193571b46011c06f801b034a43740b880830d721b04756891f1d3a4edc74a844f132608ec11a8e471cbe07949ba8557025d020e220845b037e3a7203fc04b007e019a025ceab1d4e058c02386210ec61fbc03f8451009501fe0238ea702c618843b187ef0ec241ac3af87370056388c011856701be069461b8c331d4a4efc66f80890152029c4a1936b0c4a0964321871b089a012e2a2851d00cd011e0158e23034a011c6fc81c51d1a3aac0258ea700f2147403d8ea5277e02ac4c1407b82c6126422885450fd61fbc3db938d0b01012e0158e23008e37e475581c51d1a01440128695033e02e4992838d277e3a14752849900f214c43838bf3120a0f8a023c0250d2a067c0158e23008e39dc742833502f1011e0aa8025033e00ac71180df008e0694000804b26ae3a9c0368ea51d0a0d2c72389fd00f61d440a0851d00f101ee0ab91c9088e3a546708e9c80db05540d2845100f214748448140809700ac711800106d605540128321034a368c1c6803726464efc3a687511d4a1d0c39e8abf09c201b4025814a80db1c9c1ac81831d39012e0158e23071a4efc7528025003606940e982b301c63aaa000c36b026a00940cf801b06c20d7c72f804b071a074c16d8e8528061564000404b833e4d5c09f8078805702e40b981cd00964c34015804b02e6037c92b84e1020e059c0d285070a1e3a9c74a814d089a14745b6402b8096041c06f8047033e00ac13e930d23d6143c7238e7709c201e475381611d2a00e411c851d089a150a025cda302b605cc01780df034a077c6d18173005e040c04681a508f100d60d281de805705cc012802f06963a12013c52316f5006e0fa80351b46006c0158ea702ca009c71181a5038a071c6fc8eab1a9e148c06f803d16ca3a943a593bf0ebe0e340ef403580563a9c0138e23045a01fc0d281f5038a071c6fc8eab0046353c29191f50a1e037c2708e95089a095a015c01b06d6012c033402782e601b400d807b0106069401a800b1a9e058401384bf2582123486881f31d55009e06f816102e608b403f807b01063a9406a80b7016600ac013848d23a21cec39b87250ebe00dc01d81e31b462f4474a40b799be4344129402b9d4a058404680b7016600ac21b851d01ce37e42998eab1d4e4ce483a854481cf037c08292dd0ea2055c742829f1c8d0356229844b08a23ab474a8ea70bb64dcc29785030abd00d6036801b045a0694918817321a205843f18cdf01ce00d4752817f10de4e0425b89ee81a314a4755406d8332388c74e801b06d608b403d8083034a01b466f90d101aa353c0bd8ea5088a4de40688df881ab0584913844504a501b60cc807b00da035403341998046066474e807b23e6337c75580e5006a37e400d822d034a14a40fa81c71a9e126c9b5873b0e9e0c045b28ea726ae368a0fac01b06d6260a0ccc01b06d6261209dc04d0076110c9c040d18392260a025c03f21b9006e0d28e77003605ec0688e9d1d4a03b412a813b049a391c01c807b010601fc4558e5f009608b40cc8ea9033e4e040aa816302b637e47538da3020e105443f8e950a0a16a46344199845a01ec8f98e23033205540b1815b1bf23a9c9928da2833303b401c804b0e261cdc42e827e81a339dc0bd8ea501da095400d813b049a391c01c807b010601fc4558e5f009608b40d28199205e1c843b2876b03c647cc71181f526e6143c27080d083eb3ab47238e9503ea09d405b41e3833e28520ccc15502c6056c6fc8ea726ba368a0bdc083042d04ee7568453089e3a945a18e94803739dc00d80ab871a434499d8e84803739dc66f80e5049a391c01c807b010601fc4558e5f00960954756822d034a0864753801b089e112474a8e9d03320fd405593b70abd02ae04193490045006e0d2822d1cee095403d808300fe22ac72f804b049a391c01c8cdf01ca006c9c0806102aa058c0ad8df91d4e368c03a81c9020e10547558e2321a24aa42de8d4f1d2a147474e839502f6126c2d1842c8037337c072824d1c8e00e403d808300fe22ac72f81e300960954756822d034a3a3400d8d4f027637e40e18e2321a2022c10c8ea70452087c0ad8da3082a3a54282817b0e621cb43b6875503ee0c84992848b1d5213843df80aa8453114c22784491d4a3a5474e84a707ea14cc9b2421f81ca397c02593808433058c22a93808277069403d808300fe22ac12a824d1c8e397c66f8e8d01ca3ab40aa836302763a9c95f87510282148c755413b82aa04d47468cdf01ca0954756807b010601fc4558e5f049a08b409d838d16f213843da803f039504ee72380390096105474a844f205e1c843a8876b027607d4711933b114d05ee66f808b01ca4d349928ea88037039472f804b1d5a022416193370e761ddc91c821906c616b41ca8df900363a9c0b195588157388c055817a840314c409541f381be1bac31041e181d2077a0eac8fb1d3906de0338ec104964d920cdc99904fd060e9b98e9482b34dcc74e410981ce066c045848123ce02a2043c75f0ec21d2c3a1883523ee4802011c19f01d22624074819f010e008c08489b100ce1a5428e81591b461d146fc80750a623a344d280fe82b350d440a87330d824f3428289ea8213008c043819f1d5203a475381091bf204a475585231362019c0ac86951b46) (ReplayFast.packedGroup 6 0x502442987fd070e56fc0b98f4d13b5012e00a89ef0e1a27cc01689b10442270200ac9ef008e275430b802d0e1a27cc1e08871139e274c18e831b136227049f286a72812267442988510c5621a43ea87fd0f2e426c00a95411702276c4f6857d289616bc23d401593e62704a0488510f2e214c3fe93e5133a099c4d383e52b7e0c9c4ed801513d9011e3868047139e012c0b989f313de0ed44ec89c0808f011c0d2839f074227044d8899d026e27cc03bd3e513dd018693989c08097011c373817c808f1b9c38689ef0dc627cc01683c1008e012cae988530faa1ff44f3805313e6279c352802d0782011cae9884f1eb21b3c31985610aba3cc40b984c9014601844e7839f07420e2c4d892e5133a318c6e3868d05ea20b419282cc80c343f43d989b107462672029c9ef0c0a11c44ed89d5158e185ca25847b1646171c20d85bf13d9012eae9884f1eb221443cb88530ffa1f54319887109ae3d8c0dd89db009626c4029860513aa270430b944b08f60984353909b0b5e27b2029c30d0ac6503c0b98295139d012e50789331711011e2bd857d13ce3d8c4ed404583ae00b201ed1331f02080a01ac549003100c682286d6805b28c40188a33142e00b401a8a05131200f405184d10262492441e8f3f281228d480a8133141a0284508403d9312220ca6288430f1646a45088695062a0e74a17811720360112018ca17006a2814016826714622624441862b074200c4474942b0146288c0f78251146a50244298851100a1e2c2cf91a914222434517402d805a00f401a8a05008e28d403b8a1f01460a2c0258313142d012e5188fdf109e3d644298989144615ac31586332a1e47843e48a0d04c6051c1bf8a2501d617dc4488485145d00f601680a31462011c51a863300ee262450f8a33007a26a441e866b0d4a130c1c09581145900b60238a351312287c0168a3302620742016c035140a220cac9857301965544268804b005a20c4029404b8d3215cc0f49550808f287c50b8313131228c47d1870d1466185401e883d09861cac0b98131008e03145084047910626344698a2d02220914051403d946628c401e8988806b28c44c482f5006a287c12d8a1720861e94825877f1092215ca069409146a3e8c3868a330342492201aca31006a28d430c82f5142e1a9c14193e50776011c1b58a110f3e0e7c09985c7110207eca404047946628c44c49409109e1c5c01ec131249100d601a8a33007a0ca4506403d946209d41598303006a28cc17a870d002100d680a8a0d14621b4c4c48131249221143bf9547144500c62b99588805f1a7c09284630d7649a2015c633076a09947fa402780ce2622011c1070402053200dc06900de131c3d74013a462062a008c0130036388c0088ea7000203a40cf93571b460e349df92311d0a3aac7528d4f093228942558a31000e03748cb81b7146a37e41c580b11d1a28349c683cf0e9e4c8a00dc0111d4e05cc00d801303ce00ba00ec08b0ead006e00081288023000475580110a3a148c6fc93f9002600bc1c68acf1d0a16c44c1401380020482008c0e9000226240748eab000228b429f80111bf204fc6d1802f071a48c49df8d4f007a3a92008c0e900020a048ba8d4f005e0e3408793bf12563a14752838b00f63a32000c02b1a9e000475287e300263a9c0088df91d56148c00d8cdf01ca069474e853b088e01e400b400180263a9c0088df9034a000471180271d5500060098ea708a2006c66f80e5002237e40d28eab0a46005c055806d000239da00dc02b04fd004e0088df90056353c00d81a500263a94484816f02e2368c00e87e3106a034474e401d9b4639dc0158d4f0e961d7c00e80e5008d00760088df90056353c1f392611d1a071c7114013802237e40aa802b1a9e006c0d280ed0026368c755801d038e3a341f38e7702e2008c41a874b0ebe077c1c680f103360752011c0111bf2004c6d180ed0056353c00e81c71d1a0f9c73b81711d5605540d2851d0a5201e474e81e108b6021a00eceab002237e40098da3020203b40d28e23005e4ac47dd922f0e3241b42708e9d0a3a116c0e5836d1ced004e75580131c464d5c011401382de00446fc8155034a004c66f841702fe147423f89491d29004e0088df90056353c00d80f1184a23ec2308e9d1d2a14a49a784af17e900460158d4f0036069475580351b46059c00e803112123a949928ea90026067c0788c2511f6110423084691d3a3a5424983f108fa2da425c87670a0a1f740b087bb1cee0d1400840138056353c75581c31c46072401a8da3003a059c00d89091d4a4c9475480311d1a069466f90d104d61204084806102c2139c0098e770e621cb439a84150f761d543f087f51d2a043425c857108160df424b848f1129007601a8da30056353c75581c31c4606947538163009601fc7528451003a337c868826b02fe005c754847f0a423a5474e850f26e500760158d4f006a368c0788067003a4c3203fc04b0056353c75580351b46059c0e1804f0036069407a80850882116474e8521002e4c1c868404b8056012c6a740358056353c01a804b81da03947528047a60e337a01ac0470056353c0e18e230322056c01a404782b6046c0158d4f1d56070c71187610ec61d0c3f7875309c2011c753959d0eb60562023c02b1a9e072405e8066805700ac711807f008e))) (q (q (ReplayFast.packedGroup 6 0x1ff44278f590efe203cae5802b1fae26e206ac0cf1372270c9af891909e5034631980cb10a61ff481f84b3018a0eec1df89a728ae26f2065d409138103264ef918f13f1031606289a7077e09d418186330d9e0004064884510a65024a6a865f22622722064c2590c320bd43c287fd058e40fc2488499185e3e3a062c0c5005a18642be809d0b8e18cc4e086a727ca000419186f52c521a0434a92771369031603d80c5137225cc4dd40c58c6649bc4278f59213a273a04ec61905ea138c4108f3f2812027406283ad078200b40ba89b8818b186417a84e310461c5c3cf865f2262023600089f0800b03b42498004800f133c003805b011902f626a831d01fd00a632680291182081a05cc57300d102b626b8f37134e01ac012404f862a013a04ec6330139027e20d9373015a20ca00dd3ed24ae20fc26880ff013e006a050c0a1010d02de34a898d037605cc5c44087a02a269a00dc01b010d01f600d807c8167006c06540a980360602049c01b0125029e00d82268103006c06c407b8036120a039c01b00e5010600d804080df006c403406b8036283a034c01b11e9015600d835c80a3006c4694033803600ca027c6950375008698586ed008e2bc4023802115022ca45778aca80431c34023872307b20f6c3228af1165a0204540401f8d2a15d408884d1067a145a00dccd5003602c4438401b80f60154028801b0a76007c4a085791241007e034806f098a0154028801b0a762504490801b00aa013c0288d7104e614943ed8d68803701ec0d28051009e09a466a8021003e063c035806f0aa6006c5858035014e25c44a288bb0152249200dc069003e02cc0d28021003647ac05b80b912c902ee0f88fac817315f449040b790e2013c0288793033a1e9a058c079005902ae3198286814f0f5c05340a9817601540278912814f1fcc1c98148813b1be44108a7881371524349811101de56a2046d1590a2614dc34e877481131c34044801901ba091c86e40898e1a4622043c1151496063a042d4bb1de9020e17986150da218dc12e83b101061b5c330866502a2027405c87a50ffa17e4a4d846b1fc1020e12e86370da2211441e87850ffa130c9ce949b290a02e4259943880ff0bcc02b93ff179501f634a88cb01fd01ee0f5833a80ef04941d4830309fe396202bc6ab05e6430c0fe8fd30bda03e2029d255282e1752025c9d3024d011e7c0821300cd00562be863f0176057a003c4cf0a71000600a8001004e279c00389cf0766011c4d889c10d5a466c3ca81cf0192028a023c007002a462c4ce8001139e019c4e0909d2096215c7d189f3281227ba003c00100ce001c4d8839f00ba011a003c015000e1c144f989c1252601dc4ce40478002009c4f38015000e1c144f9857b20562702003c00100ce00544d380071f724a4487683e4800f0054949899d05d609644e089b1061e0db40cb80fb13da27ac2ec862721ad0006025804700960004016868f000e27cc00a857d13b63d3408b818f012e0872025c68f002a135c00389f3233204cc0bb4047802a00044ea800713e6273c023890f0135011e4e7802d13e60f0401f82231362011c87e81731e9a2b1cada4047a096215cae989ee800f000400a868f0e0e06eca7b838f031100060d2813713e600044d389ef0d1e0054438848309ae273c4ea8973133a18ac487918b025a001c36181450a7100064f782b3002a0bcc00083030c564a4c8c5812d139e26c41b593da802b1c344f9801500ce012c4d389ef008e21c406c89cf13aa01ec4e0404b802a019c438848300a6276c4f7870d13e6012c4f686a30c72011c43789cf0d1e0ed47ef8853109e215c402877f0ffa3d6438e802b133a18acb0882630ace015c051827913d627545638b9880af011c4a7405393de0054033870d13e6011c438886f1382014c4e795f710a6213c42b877f0ffa3d6438e802b133a18ac0c04053819e0f543b792a100fa10bc458404b93de192400a80670e1a27cc02388710906253c4e789d50d1e015c0dd8973133a18ac131918505fa11dc5de823723fd005638689f3008e00b44f783c113aa18cc02589e70af6580c42988550faa1ff43ae805300fe273c00a80831382451c09c8173038202e404289ed17021924130899d13b636bc4b1408580fe273c041826d0e1a27cc016804b13ce15ec4f786330782580c42987d50ffa014c4ea814f2a82051c4ce862724da27aa041c02d0e1a27cc4f786330782012c4f3960310a21e5c04189b123362702041c9ef008e275430b802d0e1a27cc31983c10096279cb0188530ffa269ca1185c72b7e276c03f89cf002a406c43880830c8e17042df8111026607fc13782850346137c317899c810727bc4ea8617005a1c344f986330782012c4f3960310a61ff4a1185c70efe15ec35289ed21c2161c313812523f226740f781b080ff00b438689f313de18cc1e0804b13ce580c42987fd0f0a213c352804713aa185c4b9899d0c5649d405181cf136201fc4d395bf2846003c4ed85c7041e049499e90e080ff1c344f9804b13ce1a9401689ef0c660f04b01884f008e27544b9899d0c5649d405181cf136215ec42987d50ffa014c13182fd2a8221ec85b404b808e1a3c4ea802d0e1a27cc1e089ef037600544b9899d0c5649d4051804b13825024429880500f6269c13182fd10f627b413c89ea80f7) (ReplayFast.packedGroup 6 0x5cc1868f37070a159c0de400793de006c015802d0032009c4d38007139e575c82588490002005434a808d13de185401440278036000498589ef002a1a54003808d0c2a009c41e80298db6159ca7640278002005426180b6803300040d480148003001c4e7808d13de185401383b313820c4c00089eb0d06448c019804a800300644d3801b011a279c00389cf1382009c1d9803100020ea44f780150c2a049404c85c713da18c4014882510463f4c7ac884d22c200cc4ed40298d3e19345cb83f7024a171c314865905d2509c01484d100f9006600d808d000e273c4e08027076600c400083a913de006400a869500fe4f844f6809913d500c60038031133a009c4f38067002a1a544e789ef05ea0ecc01a89db0af23a0476d8f2f06060b4c1068da8806b001c4e78027076600c44ce89ef05ea019c4f3801b002a02343258083134e270402e81391b5208941698dfe8063019c0188007016600d42688067002a006c02e864b004e001c385807d07ba03346d44035802a006c018800700ce02cc4ea864b0002023405182b121a615d408f8f5113d500ce00081b48063012c4f7401b9382006c4d389ef13e618cc00a8007139e023430a95f72a5e214c4ce87fd04c600c44f58629024a171c32b8147158d00c64f789f3000e273cafb884f0e2e4304046401b800e00d44e74015800e273c00a89a713620c44046868713de18541d88030802b001c00089b1139e27bc046801b0066483c41e84c3076643f40b989d52ace005200dc08d13621a1c00389cf003627ca019d30b005900ae023804a803753244e04007811a270400d899d007a001c4f38027005626c406090f4805727040038027007a006c4ce808d13de185434a802b13e6006441582f50772211442487fd0e3a0fb41b586c90b8e508c0434007800e27bc7b1804a800f00042ba803d003626744f7808d0d26133c12780bd02660c6c4d8805f23d2100453589eb081e27540198007031a3d3202fc08d007a133c09989b1049e0c344e089ef0c2a046c052403d93de00f4025c01513a900f62b3801b00023d8c0338027005627cc8298f6107ae517444e830329a608bc112402b8036267401589ee803727bc046803d13e6012c8a0801a809700f44f989ef011a006c01e89f313de18cc4e086a7075a3f744278717011a24344f59143062a023408890d2807b27044f78001011a00f41d683d707b2269c01695a705e626c4486942f073a27ac02989ed0c8a012c02f85c10d7a1c0a02fc3150e8e0444439404b82660f5c9f58695285e045c1ce831507b20afc05d888103f252048ba803304120a5c04b85a0807b02348a089b1138202844f7403584ba27cc32080608037012c4d840158036001c00a80cb109e1c5c01a9505011900d600380da802b000456389db0c6a185c4ff89e50d0a3fb4a8280630ad24e2c4fa88450b8e268c3e693a917cd001e00d89db08da2b1c003854913e6279c01385771fde2c8c00a885313da0be44d34007803627cc04689db08da18d456380070a3a15dc7f78b2310a61f543fe849d01e6106c2e3802713da005489589a6800f279c04686cd0d26276c2368635158e185c26780070376159c01a857d0a36106c4e0803d0f9a1f543fe885f0912127c079865d0802171c15b81ed204227aa01ec84510a61844afb89d3136100d631a80350faa271c24e4035908a214c069881a800f134479b806b000d006e046805f0d26276c30b808f003600d42e3944b2b56208a01ac05f0d26023c00d803500f6208a00dc56700ce006a01ac05f006a1a4c364808f158e276c25e803d013600b40b4801b0ace11b431a89e700f615e43e88e11035e128204dd30b2b7e269a047c9db00be013c2b3809b2616269c03d88232b7d01ee30b95aa807b1a4cae386c32266171c03d84cf016a00f203dc46d13ce009c4f685790215018e30b808f2a09017e0008575011a276c56384bd13c21b3423686350c2e3fb42b49505190621143e687fd0bf2217c24486570cba09dc20085c713d62f9c4ce404f8d2600d4127851b223a20440038c1d06721b22025d20f107a3cfc065402b8056009c01586330782012c3d68f3f015d012e01589e707821a9402793e5011a018c025404f800202744e483c10c66580c427871710a6203c3bf861905ea1a942bd80ab08a6483c86083ed04f607640ed824106e61e743ef811d205d012e1e086332c06214c3bf809d0c320bd4352857b0156114ca6383ed04f6198c33281d903b6090402588611f7d012eb0188510f2e1a94488925120b900ae015804b0002427a025c02b005a0f04025900310ae1c7404e85c70c320bd437a86d3200a0fb4340836b2c51012e04e85c70096463c4f6404b80960314027404b813a171c06286330a320004064402b818a02742e380cb10a6213c42b877f0ffa3d6438e804b231e219c015804f939a26f49f2804f135d012e02580cb10ae1c744278f5910a61ff43bf887700562bec4e293e5009e26ca025c0cb10ae1c7442987fd109e3d643bf880f2b9600ac04e85c90c6640fc2598785018a03449f2805f134e012c03d89cc8097033c255935f083616d410784f313a226ac025809e81a3032c42b871d10a61ff44278f590efe203cae5802b0d4602742e485870b5a0344319903f096603142e38619137a03544d38f4908d6032c42b871d10a6)) (q (ReplayFast.packedGroup 6 0x11440d58eec8013000c00d4001800a38140058001000a38140018dbf0012118422d8ee7001a20d42948ef4801b3b8c77680051c0a1d443e1934f1de900260048e2900023bb407680051c0a000c6df810102a6001c1608ef5016200b428e8025027a1a542a6875100de1f1400890dd0f6a1b040e38ef71ab6114c32a8499097500260018dbf0322001a000c0011c5211949608cf7011600ac0028e05000636fc0808153034e0024270803c80131194000802b1c52001470292c119ee002428e84128003000428e80051c0a000c6df810102a64efc25e80bf19ee12340068d5b079204f2006c0051c0a002e0d98ef48003000c0d580008013069c0aa801c800700147028ef50366000c01680090a0e001c03c802504163cdc04a957d00d217fc07b8af480130774001c00501c23bbc7028ef503660554024802d000e019c29d825f0012000c776845919c24b040158ee319ee00ec22680e50a8a1fac3f8874b205e002c0a04003800a381477a81b3005a3bbc0708067000e05540248b7b00da03b42288e290a8a1fac3f8874b00e2000c817800b86de006475940099dde001c0028e05036605540248ef30416065471480910012477422b8eed01da11442a287eb0fe21cdc3a58071000600348179339045a00846ad816d184900267798eef1dc6447427480a2800b0014954800500120e5c0118085016100260008005802e001477385350012002c27094b70916041c34a812b0d8d002e00b8eef02c614740048ee3089a15143f887c50fd61cdc01d8013004e00a477680ed097648c40058d5b010a050c061822d05ee0acc7e58e848053009c00288e11dcd009e00b8eef02c614740048ee3089a15143f58737000a3b9c0098cf701ca05747768027094e03d44ed93cb0315009e0098d5b010a4daa004c0051dce0fd422b80171dde058c28e80130eea104434e84e10232009c77680ed08a215042a287eb0fda1fbc01487430ec648c422880ed09c2058c67b84811de6143c6df82c10b12285400481a5221200ca013c0051dce115c1fa84110eea1a747c280171dde058c77a87e31ab600a43af87eb0c4206ac0138185041500a677a8085005a356c06f851d00261cdc3db91d10186160471482b30dea071404988e4800b005c77781630a3a004c20d84470a8a1fac3e0873908523b8c1f780051dda117c28d8410800b147400980171dde111c0b18ef50a8a1fac3e0842d08520fbc39c8ee30fe21f1420d8fb501da001425d85cf1dee118c12784108047070c8ba801ba4620b0200bc549004600a400d8eed02d6004c77a8017006214cc7738035034a38a40f98d5b121208b409d8baf1dc5005e01a801b1dda004c77a81c31ab6037c00b8ef326ae4efc1538dbe806b3bd401681ad243638a200dc54b0a6200dc2998ee702d614740098ef501da006c1168035005a52ec0dc81ad15d63b747148011022601d411f4035802614742998ee70a6200dc076801b045a029c25981a5253600d45658031004a00540e28133165e3b741e38af0806f00dc01c8dbf1c9e086c245401b888a013403287c7003500d60098a150ebe1f0400dd39526de3b8c1f78dac802f05ac00d851d0046005a00dc01b0355008e0b5816102b63acc0118dbe802f06940098ef503be1d7c3db857e8027004c03380131dea00b40d690131c51004e2468ef5002600b4a5d81b9035a3b74714881700ea4372009c0170026123477a80a3008614cc01a8ee71ab6124c4bf8eec80871234a5b80430f7a16e47a2913880873bd47738537092613645098eec802f13840d2851d00263bd40218eef008e3bb424c80171ab6070c1cb4047802606ac0034043834a004c6df80351ab6070c7148397005231c2009c01300b500a607280df005233da00bc0ed08a2005a009d2a9261a004c02c8ee68027001c8ba8ef50936356c0e18012807b4d8409140359dea123424d8a5f1dcd00867598239004100ce01b8eb307d63a140b1905d1d6608cc11c8e671c9e07947de823080430084727403194164c341cb402ba582062a014d2311ab5009e28e8eef0a8a110422892c11dd900867598233047a09047338e85040a3bda00dc19523ea38a200cd5a9286900560038045001f4c2c0078a8d002a1bb453d4015800e00949858a77075e00545478615131a02b40b985670485005634a870d01ae1c0c2fd86ef01ba0152007c00f0dda2bf4003802515b642bc3d2880f002a006c17782f112a6255c56d8abd16be00645ac86d50d564f84861897506e2175a00ccabd16be2b6c04c801880372b6c2c98b5922661c3404c8b5f00334f845a9401595b642bc3d287850efe0ec49858a6529a6011c0c98b2b16b2190c8998fd1041e51042ec870d16a62d7c81695e2801f003c00a86ed158500560038025001e0054010848d26161bb400c801b148e2af4179863715fe026457c868300862fba00dc645076e0bcc00388270f6221141f6836b01122bfca6292490146159c0274019876e0bcc57d805700a608542e38af90e1a01da00ac2f3261644cc149870700222bec56183ad0606015c02985c7024a2be2007c007001e005426187ad07620bcc1f6836b0111005601286950031003e00380250d2a00540078019880a06ea007c2f3076209743d28785001e083c56e8aef16b61914a1080fc802b097400380250d2a263426b81bb00d6) (q (ReplayFast.packedGroup 4 0x94033800d002226340b9801314ca29045214013800a003400495310016001c012806709ae01ac34a81bb061a26340c38173076a462c01782d700e60e048258857200649bc56c4011801a0024a98952f15b625cc56440058016019c00380250ae600144a7400d8016000c007800d1601003e00e800a801b0024597800b000e019c012869516362b7c4c681bb02e60c5c39580b900d21e9405185670f9a2d842d2885f1eea2244200896914d100260058009001a004c033400d8022007400d800924ba15cc238800f001a1afc0ee8051069a005c8f9932f203a006200bc01b00120044007800d00a2061c35f857303ba0d3418c86e5003a4974063881d002e02a49df8018801f004400d80090ae611c494785fb15aa007c997923b001e207200fc47100224a3c2fd8ad5003600248c58473003a49742b9901d26be2a4c1ef80c700820774524834c8023006c004801100cd0076004839f0101006e0058f6300cd00661ef8a931491005e34a8271062e142a009d221001f10bc007401180221b9c1084011807e15d400f851b001e103c3ba400f89ae3d340c3807c801b1afc05d400b808a001a004c025000d0016127833d1021000e00780668003000400280e1000e002c0008eef000a38140018dbf0202256c00280092951002e0008eef0006) (ReplayFast.packedGroup 2 0xe000400a80028003000400180050012002a001c0790089000600080030015000600280008013084401240058e1e003c0088aed00122bc4236800d0c7e001c561800515fa2a7c05194090ad6214c24287cd11222be2008c00b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31934 : (runProg 6 (evenMask 217) (s31934,get4 s31934 0) p31934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h48 h64 h78 h91 h96 h102 h109 h111 h112 h120 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s31934 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z903,Z4904,Z903,Z903⟩,⟨Z1712,Z6379,Z1712,Z1712⟩,⟨(R u117 Z2741 117),(R Z7251 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4094 u48 48) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1100 u30 30),(R (R Z5261 u48 48) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1939,Z6654,Z1939,Z1939⟩,⟨Z2946,(R (R Z7649 u30 30) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z389 1),(R Z4374 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),(R (R Z5571 u48 48) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2166,Z6859,Z2166,Z2166⟩,⟨Z3246,(R Z7790 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z637,(R Z4737 u78 78),Z637,Z637⟩,⟨(R Z1470 u30 30),Z5998,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2426 u48 48),(R Z7050 u111 111),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z4978,Z956,Z956⟩,⟨Z1776,(R Z6453 u30 30),Z1776,Z1776⟩,⟨(R u53 Z2761 53),(R Z7340 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z4186,Z225,Z225⟩,⟨Z1120,(R (R (R Z5356 u48 48) u102 102) u112 112),Z1120,Z1120⟩,⟨Z2001,Z6722,Z2001,Z2001⟩,⟨(R u121 Z2982 121),(R Z7675 u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z461,(R (R Z4528 u48 48) u112 112),Z461,Z461⟩,⟨Z1288,(R (R Z5710 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2194,(R Z6900 u64 64),Z2194,Z2194⟩,⟨Z3351,(R Z7837 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z667 16),(R Z4766 u78 78),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1535,Z6074,Z1535,Z1535⟩,⟨Z2599,Z7114,Z2599,Z2599⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z5087,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z6510,Z1818,Z1818⟩,⟨(R u53 Z2821 53),Z7504,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,Z4252,Z304,Z304⟩,⟨Z1143,(R Z5421 u91 91),Z1143,Z1143⟩,⟨(R (R Z2079 u102 102) u120 120),Z6758,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u124 Z3098 124),Z7707,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z518,(R (R Z4596 u48 48) u112 112),Z518,Z518⟩,⟨Z1325,Z5778,Z1325,Z1325⟩,⟨(R Z2264 u48 48),Z6953,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3412⟩,⟨⟨Z731,(R (R (R (R Z4806 u48 48) u78 78) u91 91) u112 112),Z731,Z731⟩,⟨(R u32 Z1563 32),Z6142,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2661 u123 123),Z7137,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3991 u78 78) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R (R Z5172 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),Z6582,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2916 57),Z7582,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4310,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R Z5494 u91 91),Z1178,Z1178⟩,⟨Z2136,(R Z6829 u30 30),Z2136,Z2136⟩,⟨Z3196,(R Z7744 u30 30),Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4670 u48 48) u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1349,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1349,Z1349⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z7009,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3470⟩,⟨⟨Z811,(R (R (R Z4861 u48 48) u78 78) u112 112),Z811,Z811⟩,⟨(R (R Z1602 u91 91) u96 96),Z6214,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u124 Z2706 124),(R Z7172 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,(R Z4922 u91 91),Z914,Z914⟩,⟨Z1734,Z6402,Z1734,Z1734⟩,⟨(R u117 Z2747 117),Z7266,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4122,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1104,(R (R Z5292 u48 48) u112 112),Z1104,Z1104⟩,⟨Z1948,Z6666,Z1948,Z1948⟩,⟨(R u57 Z2954 57),Z7654,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4398,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5656 u48 48) u102 102) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2176,(R Z6868 u64 64),Z2176,Z2176⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7802 u64 64),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z4744 u48 48) u78 78) u112 112),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1474,Z6014,Z1474,Z1474⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7064,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),Z5007,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1787,Z6470,Z1787,Z1787⟩,⟨(R u117 Z2786 117),(R (R Z7361 u30 30) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z250,Z4198,Z250,Z250⟩,⟨Z1124,(R Z5378 u120 120),Z1124,Z1124⟩,⟨(R Z2024 u111 111),Z6732,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3013 57),(R Z7684 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z476,(R (R Z4561 u48 48) u112 112),Z476,Z476⟩,⟨Z1302,(R (R Z5733 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2207,Z6906,Z2207,Z2207⟩,⟨Z3357,(R (R Z7850 u64 64) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4780 u78 78) u120 120),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6090 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2610,Z7120,Z2610,Z2610⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3879,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z5114,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R Z6530 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2845 117),Z7514,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z321,(R Z4266 u102 102),Z321,Z321⟩,⟨Z1157,(R (R (R (R Z5447 u48 48) u91 91) u102 102) u112 112),Z1157,Z1157⟩,⟨Z2083,Z6773,Z2083,Z2083⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7720 u111 111),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4650 u48 48) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1330,(R (R Z5797 u48 48) u112 112),Z1330,Z1330⟩,⟨(R u124 Z2271 124),Z6975,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3420⟩,⟨⟨Z748,(R (R Z4811 u78 78) u91 91),Z748,Z748⟩,⟨Z1567,(R Z6158 u111 111),Z1567,Z1567⟩,⟨Z2667,Z7143,Z2667,Z2667⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4010 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R (R Z5177 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z6602,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2921 57),Z7599,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4330 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R (R Z5504 u91 91) u120 120),Z1182,Z1182⟩,⟨Z2147,(R Z6839 u30 30),Z2147,Z2147⟩,⟨Z3203,(R (R Z7756 u30 30) u111 111),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z580 68),(R Z4678 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,Z5868,Z1367,Z1367⟩,⟨Z2365,(R Z7019 u111 111),Z2365,Z2365⟩,Z3488⟩,⟨⟨(R u65 Z851 65),(R (R Z4872 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6266,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u53 Z2722 53),Z7184,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R (R Z4945 u48 48) u112 112),Z926,Z926⟩,⟨(R Z1760 u102 102),Z6418,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2753,(R Z7280 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),Z4134,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1110,(R (R Z5297 u48 48) u112 112),Z1110,Z1110⟩,⟨Z1981,(R Z6686 u64 64),Z1981,Z1981⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7663,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4474 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5676 u102 102) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R Z6878 u111 111),Z2183,Z2183⟩,⟨Z3317,(R Z7814 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z653 16),(R Z4751 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1487,Z6030,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7083,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5038 u48 48) u112 112) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z6486,Z1803,Z1803⟩,⟨(R u53 Z2807 53),Z7393,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4226 u48 48) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1128,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1128,Z1128⟩,⟨(R Z2029 u111 111),Z6739,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u124 Z3090 124),(R Z7695 u30 30),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z491 u78 78),Z4566,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1311 u30 30),(R Z5743 u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2219,(R Z6914 u111 111),Z2219,Z2219⟩,Z3375⟩,⟨⟨(R u16 Z711 16),(R (R (R Z4792 u48 48) u78 78) u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 Z1555 32),Z6106,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2634,Z7126,Z2634,Z2634⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3883,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5133 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z6542 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2857 u120 120),Z7533,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z328,(R (R Z4285 u48 48) u112 112),Z328,Z328⟩,⟨Z1162,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1162,Z1162⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6794,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7728,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4656 u48 48) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1337,(R (R Z5838 u48 48) u112 112),Z1337,Z1337⟩,⟨(R u124 Z2284 124),Z6986,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3427⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z4820 u78 78),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1572,Z6178,Z1572,Z1572⟩,⟨Z2678,(R Z7151 u64 64),Z2678,Z2678⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4024 u48 48) u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R Z5201 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6618 u111 111),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u57 Z2929 57),Z7637,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4343 u48 48) u91 91) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1190 32),(R (R Z5535 u48 48) u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2157,(R Z6844 u30 30),Z2157,Z2157⟩,⟨(R Z3207 u125 125),(R Z7764 u30 30),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4696 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1400 32),Z5962,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2372 u45 45) u48 48),(R Z7028 u111 111),(R (R Z2372 u45 45) u48 48),(R (R Z2372 u45 45) u48 48)⟩,Z3495⟩,⟨⟨Z882,(R (R (R Z4887 u48 48) u78 78) u112 112),Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z6290 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z7221,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R Z4960 u91 91),Z940,Z940⟩,⟨(R Z1764 u102 102),Z6430,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2757 53),(R Z7292 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4166,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1116,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1116,Z1116⟩,⟨Z1986,(R (R Z6706 u64 64) u111 111),Z1986,Z1986⟩,⟨(R u121 Z2978 121),(R Z7670 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z436,(R Z4506 u102 102),Z436,Z436⟩,⟨(R u121 Z1271 121),(R (R (R Z5691 u48 48) u102 102) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,(R Z6883 u64 64),Z2187,Z2187⟩,⟨Z3333,(R Z7827 u111 111),Z3333,Z3333⟩⟩,⟨⟨Z659,(R Z4757 u78 78),Z659,Z659⟩,⟨(R Z1498 u125 125),Z6050,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2576,Z7107,Z2576,Z2576⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z5046,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R Z6494 u30 30),Z1814,Z1814⟩,⟨(R u53 Z2817 53),(R Z7397 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,(R Z4238 u120 120),Z281,Z281⟩,⟨Z1134,Z5411,Z1134,Z1134⟩,⟨(R Z2052 u48 48),(R Z6745 u111 111),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u124 Z3094 124),Z7701,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z512,Z4588,Z512,Z512⟩,⟨Z1317,(R (R Z5769 u48 48) u112 112),Z1317,Z1317⟩,⟨(R (R Z2238 u111 111) u123 123),Z6928,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3384⟩,⟨⟨(R u16 Z715 16),(R (R Z4799 u78 78) u91 91),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u32 Z1559 32),(R Z6129 u30 30),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2646,(R Z7133 u30 30),Z2646,Z2646⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3974 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),(R (R Z5150 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R (R Z6558 u30 30) u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2881 u64 64),(R Z7568 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z333,Z4291,Z333,Z333⟩,⟨Z1172,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1172,Z1172⟩,⟨(R u121 Z2123 121),Z6821,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7735 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1343,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2330 109),(R (R Z6998 u30 30) u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3446⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R Z4848 u78 78) u102 102),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1595,Z6198,Z1595,Z1595⟩,⟨(R u124 Z2694 124),(R Z7167 u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4034 u78 78) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,(R Z5221 u91 91),Z1088,Z1088⟩,⟨Z1928,Z6634,Z1928,Z1928⟩,⟨(R u121 Z2942 121),(R Z7643 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4354 u91 91) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1202 32),(R (R Z5566 u48 48) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2161,Z6850,Z2161,Z2161⟩,⟨(R Z3233 u64 64),(R Z7773 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z607,(R Z4733 u78 78),Z607,Z607⟩,⟨(R (R Z1441 u91 91) u96 96),Z5982,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2419,(R Z7036 u64 64),Z2419,Z2419⟩,Z3505⟩,⟨⟨Z895,(R Z4896 u78 78),Z895,Z895⟩,⟨(R u65 Z1694 65),(R Z6362 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),(R Z7237 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R Z4906 u91 91),Z908,Z908⟩,⟨Z1720,Z6386,Z1720,Z1720⟩,⟨(R u117 Z2742 117),(R (R Z7254 u30 30) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4096 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1101 u30 30),(R (R Z5270 u48 48) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1942,Z6657,Z1942,Z1942⟩,⟨(R u57 Z2951 57),(R Z7650 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4382,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5576,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2173,(R Z6860 u111 111),Z2173,Z2173⟩,⟨(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R Z7795 u64 64) u111 111),(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4740 u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1471 u30 30),Z6002,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2507,Z7056,Z2507,Z2507⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R (R (R Z4995 u48 48) u102 102) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1777,(R Z6454 u30 30),Z1777,Z1777⟩,⟨(R u53 Z2762 53),(R Z7342 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z4188,Z228,Z228⟩,⟨Z1121,(R (R Z5359 u102 102) u120 120),Z1121,Z1121⟩,⟨Z2003,Z6724,Z2003,Z2003⟩,⟨(R u57 Z3010 57),Z7676,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z462,(R Z4538 u120 120),Z462,Z462⟩,⟨Z1290,(R Z5713 u120 120),Z1290,Z1290⟩,⟨Z2196,Z6901,Z2196,Z2196⟩,⟨Z3352,(R Z7839 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z677 u30 30),(R Z4767 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1544,Z6077,Z1544,Z1544⟩,⟨Z2602,(R Z7117 u64 64),Z2602,Z2602⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3876,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z6514,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2822 53),Z7506,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z306,(R Z4254 u91 91),Z306,Z306⟩,⟨Z1146,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1146,Z1146⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z6761 u111 111),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u124 (R Z3099 u123 123) 124),Z7708,(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z523,(R Z4606 u120 120),Z523,Z523⟩,⟨Z1326,Z5782,Z1326,Z1326⟩,⟨(R Z2266 u60 60),(R Z6958 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3413⟩,⟨⟨Z742,(R (R Z4807 u78 78) u91 91),Z742,Z742⟩,⟨Z1564,Z6146,Z1564,Z1564⟩,⟨(R Z2663 u123 123),Z7139,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3994 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R (R Z5173 u48 48) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),(R Z6589 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2917 57),Z7586,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4314 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R (R Z5495 u91 91) u120 120),Z1179,Z1179⟩,⟨Z2141,Z6831,Z2141,Z2141⟩,⟨Z3197,(R (R Z7747 u30 30) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4671 u48 48) u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1358,(R (R Z5852 u48 48) u112 112),Z1358,Z1358⟩,⟨(R (R u109 Z2346 109) u125 125),Z7010,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3471⟩,⟨⟨(R u1 Z814 1),(R Z4862 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),(R Z6222 u111 111),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u124 Z2707 124),Z7176,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z915,Z4926,Z915,Z915⟩,⟨Z1735,Z6406,Z1735,Z1735⟩,⟨(R u117 Z2748 117),Z7272,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4124,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1105,(R (R Z5293 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1949,(R Z6670 u64 64),Z1949,Z1949⟩,⟨(R u57 Z2955 57),Z7656,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4406 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5659 u102 102) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2177,Z6870,Z2177,Z2177⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z7805 u111 111),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4745 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1476,(R Z6018 u111 111),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7065 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R (R Z5014 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1789,Z6471,Z1789,Z1789⟩,⟨(R u117 Z2788 117),Z7384,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z251,(R Z4206 u102 102),Z251,Z251⟩,⟨Z1125,(R (R Z5383 u48 48) u112 112),Z1125,Z1125⟩,⟨(R Z2025 u111 111),Z6734,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z3014 57),(R (R Z7686 u64 64) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4562 u48 48) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1308,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1308,Z1308⟩,⟨Z2212,(R Z6907 u30 30),Z2212,Z2212⟩,⟨Z3359,(R Z7851 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z708 16),(R Z4785 u78 78),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6094,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2611,Z7122,Z2611,Z2611⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3880,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5127 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z6533 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2846 117),Z7516,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z322,Z4274,Z322,Z322⟩,⟨Z1158,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1158,Z1158⟩,⟨(R u57 Z2086 57),Z6775,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7721,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z541,(R (R Z4652 u48 48) u112 112),Z541,Z541⟩,⟨Z1331,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1331,Z1331⟩,⟨(R u124 Z2276 124),Z6976,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3422⟩,⟨⟨(R Z752 u80 80),(R (R Z4812 u78 78) u91 91),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1568,Z6162,Z1568,Z1568⟩,⟨Z2670,(R Z7144 u64 64),Z2670,Z2670⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4014 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z5182,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,Z6606,Z1871,Z1871⟩,⟨(R u57 Z2922 57),(R Z7615 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4334 u91 91),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u32 Z1184 32),(R (R Z5505 u91 91) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2149,(R Z6840 u30 30),Z2149,Z2149⟩,⟨Z3204,(R Z7757 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z581 68),Z4686,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,Z5923,Z1394,Z1394⟩,⟨Z2366,(R Z7021 u64 64),Z2366,Z2366⟩,Z3489⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4883 u48 48) u78 78) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6274,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u53 Z2723 53),(R Z7185 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,Z4946,Z932,Z932⟩,⟨(R Z1761 u102 102),Z6422,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2754 53),(R Z7282 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4142 u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1113,Z5298,Z1113,Z1113⟩,⟨Z1982,Z6694,Z1982,Z1982⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7665,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4486 u48 48) u102 102) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5687 u48 48) u102 102) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2184,Z6879,Z2184,Z2184⟩,⟨Z3323,(R Z7817 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4753 u78 78) u91 91),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1495 u125 125),Z6034,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2560,Z7084,Z2560,Z2560⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z5040 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,(R Z6489 u64 64),Z1805,Z1805⟩,⟨(R u53 Z2808 53),(R Z7394 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4228 u48 48) u112 112),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1129,(R (R Z5401 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2030,Z6740,Z2030,Z2030⟩,⟨(R u124 Z3091 124),(R (R Z7696 u30 30) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z492 u78 78),Z4567,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1313 u30 30),(R (R Z5754 u48 48) u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2224,(R Z6916 u64 64),Z2224,Z2224⟩,Z3378⟩,⟨⟨(R u16 Z712 16),(R Z4794 u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u32 Z1556 32),Z6118,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2635,(R Z7127 u64 64),Z2635,Z2635⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3884,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5134 u102 102) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z6546 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2865,Z7540,Z2865,Z2865⟩⟩,⟨⟨Z329,(R (R Z4286 u48 48) u112 112),Z329,Z329⟩,⟨Z1163,(R Z5476 u91 91),Z1163,Z1163⟩,⟨(R u121 Z2117 121),Z6800,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3158,(R Z7729 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1338,Z1338⟩,⟨(R Z2290 u112 112),(R Z6989 u111 111),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3430⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z4825 u78 78),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1573,Z6186,Z1573,Z1573⟩,⟨Z2679,(R Z7157 u64 64),Z2679,Z2679⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4026 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),Z5207,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),Z6622,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2932 121),Z7639,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1191 32),(R (R Z5544 u48 48) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2158,(R (R Z6845 u30 30) u111 111),Z2158,Z2158⟩,⟨(R Z3209 u125 125),(R (R Z7765 u30 30) u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z599,Z4706,Z599,Z599⟩,⟨(R Z1418 u60 60),Z5966,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u109 Z2380 109),(R Z7030 u64 64),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3498⟩,⟨⟨Z885,(R (R (R Z4888 u48 48) u78 78) u112 112),Z885,Z885⟩,⟨Z1680,Z6350,Z1680,Z1680⟩,⟨(R u53 Z2729 53),(R Z7228 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z4961 u91 91),Z941,Z941⟩,⟨Z1765,Z6442,Z1765,Z1765⟩,⟨(R u53 Z2758 53),(R Z7333 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4170,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1117,(R Z5326 u91 91),Z1117,Z1117⟩,⟨Z1995,(R Z6710 u64 64),Z1995,Z1995⟩,⟨(R u121 Z2979 121),Z7671,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z440,(R Z4510 u102 102),Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R (R Z5692 u48 48) u102 102) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2188,Z6885,Z2188,Z2188⟩,⟨Z3337,(R (R Z7831 u64 64) u111 111),Z3337,Z3337⟩⟩,⟨⟨Z661,(R Z4759 u78 78),Z661,Z661⟩,⟨(R Z1499 u125 125),Z6054,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2581,(R Z7108 u30 30),Z2581,Z2581⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z5050,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z6498,Z1815,Z1815⟩,⟨(R u53 Z2818 53),Z7495,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z301,(R Z4240 u120 120),Z301,Z301⟩,⟨Z1135,(R Z5414 u120 120),Z1135,Z1135⟩,⟨(R Z2055 u48 48),Z6746,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u124 Z3095 124),Z7703,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z514,(R (R Z4593 u48 48) u112 112),Z514,Z514⟩,⟨Z1319,(R (R (R Z5770 u48 48) u112 112) u120 120),Z1319,Z1319⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6929 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3385⟩,⟨⟨Z716,(R (R (R Z4801 u78 78) u91 91) u102 102),Z716,Z716⟩,⟨(R u32 Z1560 32),(R Z6130 u30 30),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2649,(R (R Z7134 u30 30) u111 111),Z2649,Z2649⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3986 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R Z5153 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R Z6562 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2882,Z7572,Z2882,Z2882⟩⟩,⟨⟨Z334,Z4292,Z334,Z334⟩,⟨Z1173,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),Z1173,Z1173⟩,⟨(R u121 Z2125 121),Z6823,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7738 u30 30) u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4666 u48 48) u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1344,(R (R Z5845 u48 48) u112 112),Z1344,Z1344⟩,⟨(R u109 Z2339 109),(R (R Z7000 u30 30) u64 64),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3456⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R (R Z4852 u48 48) u78 78) u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1599,Z6202,Z1599,Z1599⟩,⟨Z2696,Z7168,Z2696,Z2696⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4042 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1097 u30 30),(R (R Z5228 u48 48) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1931,Z6638,Z1931,Z1931⟩,⟨(R u121 Z2943 121),(R Z7644 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4362 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1205,(R (R Z5567 u48 48) u112 112),Z1205,Z1205⟩,⟨Z2162,Z6852,Z2162,Z2162⟩,⟨(R Z3234 u64 64),(R Z7781 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4734 u78 78),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1447,Z5986,Z1447,Z1447⟩,⟨Z2420,Z7037,Z2420,Z2420⟩,Z3527⟩,⟨⟨Z897,(R Z4897 u78 78),Z897,Z897⟩,⟨(R u65 Z1698 65),Z6370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),Z7242,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,(R (R Z4914 u48 48) u112 112),Z911,Z911⟩,⟨Z1723,Z6394,Z1723,Z1723⟩,⟨(R u117 Z2744 117),(R (R Z7256 u30 30) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4106 u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1102 u30 30),(R (R Z5278 u48 48) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1945,Z6658,Z1945,Z1945⟩,⟨(R u57 Z2952 57),(R (R Z7651 u30 30) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4394 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1231 u120 120),(R Z5583 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2174,(R Z6862 u64 64),Z2174,Z2174⟩,⟨(R (R Z3259 u123 123) u125 125),Z7797,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z639,(R Z4741 u78 78),Z639,Z639⟩,⟨(R Z1472 u30 30),Z6006,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7058 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R (R Z5005 u48 48) u112 112),Z966,Z966⟩,⟨Z1779,Z6462,Z1779,Z1779⟩,⟨(R u53 Z2763 53),(R Z7352 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z248,Z4190,Z248,Z248⟩,⟨Z1122,(R (R Z5366 u48 48) u112 112),Z1122,Z1122⟩,⟨Z2009,Z6725,Z2009,Z2009⟩,⟨(R u57 Z3011 57),(R Z7677 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z464,(R Z4540 u120 120),Z464,Z464⟩,⟨Z1291,(R (R Z5718 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2198,Z6904,Z2198,Z2198⟩,⟨Z3353,(R (R Z7841 u64 64) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z705,(R (R Z4769 u78 78) u91 91),Z705,Z705⟩,⟨(R (R Z1547 u78 78) u96 96),Z6078,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2607,(R Z7118 u30 30),Z2607,Z2607⟩,Z3594⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨(R u68 Z1002 68),(R Z5101 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z6522 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2843 117),Z7508,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z315,(R Z4256 u91 91),Z315,Z315⟩,⟨Z1151,(R Z5429 u91 91),Z1151,Z1151⟩,⟨(R (R Z2081 u112 112) u120 120),Z6767,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u124 (R Z3100 u123 123) 124),Z7710,(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨Z526,(R Z4608 u120 120),Z526,Z526⟩,⟨Z1328,(R Z5785 u120 120),Z1328,Z1328⟩,⟨(R (R Z2267 u48 48) u60 60),Z6965,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3417⟩,⟨⟨Z743,(R (R Z4808 u78 78) u91 91),Z743,Z743⟩,⟨Z1565,Z6150,Z1565,Z1565⟩,⟨(R Z2665 u123 123),Z7141,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4002 u78 78) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5174 u48 48) u112 112) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),Z6594,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2918 57),(R Z7587 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4322 u91 91) u102 102),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1180,(R Z5498 u91 91),Z1180,Z1180⟩,⟨Z2143,Z6833,Z2143,Z2143⟩,⟨Z3198,(R Z7748 u30 30),Z3198,Z3198⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4672 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1363,Z5856,Z1363,Z1363⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z7013 u111 111),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3472⟩,⟨⟨(R u65 Z840 65),(R Z4867 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6254 u30 30),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2715 u120 120),Z7179,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z916,(R (R Z4930 u48 48) u112 112),Z916,Z916⟩,⟨Z1736,(R Z6410 u30 30),Z1736,Z1736⟩,⟨(R u117 Z2751 117),(R Z7275 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4126,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1107,(R (R (R Z5294 u48 48) u112 112) u120 120),Z1107,Z1107⟩,⟨Z1977,(R Z6678 u111 111),Z1977,Z1977⟩,⟨(R u57 Z2956 57),(R Z7659 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4414,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R (R Z5665 u48 48) u102 102) u112 112),Z1235,Z1235⟩,⟨Z2178,(R Z6871 u111 111),Z2178,Z2178⟩,⟨(R u124 Z3291 124),(R Z7807 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4746 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1479,Z6022,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7066,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R (R Z5022 u48 48) u112 112),Z970,Z970⟩,⟨Z1790,Z6474,Z1790,Z1790⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7385 u111 111),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z254,Z4214,Z254,Z254⟩,⟨Z1126,(R Z5386 u120 120),Z1126,Z1126⟩,⟨(R Z2027 u111 111),Z6736,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3015 57),(R Z7687 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4563 u48 48) u112 112),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1309 u30 30),(R (R Z5736 u48 48) u112 112),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2215,Z6908,Z2215,Z2215⟩,⟨Z3372,(R (R Z7852 u64 64) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u16 Z709 16),(R (R Z4787 u78 78) u102 102),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1553,(R Z6098 u64 64),Z1553,Z1553⟩,⟨Z2613,Z7123,Z2613,Z2613⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5129 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z6534 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2847 117),(R Z7525 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z323,Z4275,Z323,Z323⟩,⟨Z1160,(R (R (R Z5466 u48 48) u91 91) u112 112),Z1160,Z1160⟩,⟨(R u57 Z2093 57),(R Z6776 u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7722 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4653 u48 48) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1335,(R (R Z5800 u48 48) u112 112),Z1335,Z1335⟩,⟨(R u124 Z2278 124),(R Z6979 u111 111),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3424⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4815 u78 78),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1569,(R Z6166 u64 64),Z1569,Z1569⟩,⟨Z2672,Z7148,Z2672,Z2672⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4022 u48 48) u78 78) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),Z5186,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z6610,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2926 57),(R Z7620 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R Z4341 u48 48) u91 91) u112 112),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1186,(R (R (R Z5525 u48 48) u102 102) u112 112),Z1186,Z1186⟩,⟨Z2151,(R Z6841 u30 30),Z2151,Z2151⟩,⟨(R Z3205 u125 125),(R (R Z7758 u30 30) u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u68 Z586 68),Z4690,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1395 32),Z5954,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2367,(R Z7024 u111 111),Z2367,Z2367⟩,Z3491⟩,⟨⟨Z859,(R (R (R Z4884 u48 48) u78 78) u112 112),Z859,Z859⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6278,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2725 53),Z7186,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z4951,Z935,Z935⟩,⟨Z1762,Z6425,Z1762,Z1762⟩,⟨(R u53 Z2755 53),(R Z7290 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4150,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,Z5302,Z1114,Z1114⟩,⟨Z1984,(R Z6698 u64 64),Z1984,Z1984⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7666 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4488 u48 48) u102 102) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5688 u48 48) u102 102) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2185,(R Z6880 u64 64),Z2185,Z2185⟩,⟨Z3325,(R Z7822 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z656 16),(R Z4754 u78 78),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R Z1496 u125 125),Z6038,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2574,Z7087,Z2574,Z2574⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5041 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R Z6490 u64 64),Z1808,Z1808⟩,⟨(R u53 Z2809 53),(R Z7395 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4230,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1130,(R (R Z5402 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2033,Z6742,Z2033,Z2033⟩,⟨(R u124 Z3092 124),Z7697,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z493,(R Z4574 u120 120),Z493,Z493⟩,⟨Z1315,(R Z5757 u120 120),Z1315,Z1315⟩,⟨Z2230,Z6920,Z2230,Z2230⟩,Z3380⟩,⟨⟨(R u16 Z713 16),(R Z4797 u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u32 Z1557 32),Z6121,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2639,(R Z7128 u30 30),Z2639,Z2639⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5136 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z6550 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2878,Z7546,Z2878,Z2878⟩⟩,⟨⟨Z330,(R (R Z4287 u48 48) u112 112),Z330,Z330⟩,⟨Z1164,(R (R Z5477 u91 91) u120 120),Z1164,Z1164⟩,⟨(R u121 Z2119 121),Z6812,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3179 u64 64),(R (R Z7731 u64 64) u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1339,(R (R Z5841 u48 48) u112 112),Z1339,Z1339⟩,⟨(R u109 Z2326 109),(R Z6991 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3441⟩,⟨⟨(R Z757 u111 111),(R (R (R (R Z4842 u48 48) u78 78) u102 102) u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1593,Z6190,Z1593,Z1593⟩,⟨(R Z2690 u60 60),Z7159,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4030 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1076,(R Z5208 u91 91),Z1076,Z1076⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6626 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u121 Z2933 121),Z7641,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4346 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1197 32),Z5550,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2159,(R Z6846 u30 30),Z2159,Z2159⟩,⟨Z3211,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z602,Z4708,Z602,Z602⟩,⟨(R u124 Z1435 124),Z5974,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z7031 u111 111),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,Z3500⟩,⟨⟨Z887,(R Z4893 u78 78),Z887,Z887⟩,⟨(R u65 Z1689 65),Z6354,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2732 53),Z7232,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R Z4965 u91 91),Z942,Z942⟩,⟨Z1771,(R Z6446 u64 64),Z1771,Z1771⟩,⟨(R u53 Z2759 53),Z7337,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4174 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,(R (R Z5333 u48 48) u112 112),Z1118,Z1118⟩,⟨Z1998,Z6719,Z1998,Z1998⟩,⟨(R u121 Z2980 121),(R Z7672 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z456,(R (R Z4525 u48 48) u112 112),Z456,Z456⟩,⟨(R u121 Z1280 121),(R Z5696 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6895,Z2189,Z2189⟩,⟨Z3339,(R Z7832 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z663 16),(R (R (R Z4761 u48 48) u78 78) u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1531,(R Z6062 u30 30),Z1531,Z1531⟩,⟨Z2582,Z7109,Z2582,Z2582⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5066 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,Z6502,Z1816,Z1816⟩,⟨(R u53 Z2819 53),(R Z7502 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z302,Z4246,Z302,Z302⟩,⟨Z1136,Z5417,Z1136,Z1136⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z6747 u64 64),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u124 Z3096 124),(R Z7704 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z515,(R (R Z4594 u48 48) u112 112),Z515,Z515⟩,⟨Z1320,(R (R Z5772 u48 48) u112 112),Z1320,Z1320⟩,⟨(R (R Z2241 u111 111) u123 123),Z6930,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3386⟩,⟨⟨Z721,(R (R Z4802 u78 78) u91 91),Z721,Z721⟩,⟨(R u32 Z1561 32),Z6134,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2658,(R Z7135 u30 30),Z2658,Z2658⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3987 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R (R Z5158 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R (R Z6566 u30 30) u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2883 u64 64),Z7576,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4298 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1176,Z1176⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6825,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3183 u30 30),(R (R Z7740 u30 30) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4668 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,(R (R Z5846 u48 48) u112 112),Z1346,Z1346⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7001,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3465⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R (R Z4855 u78 78) u120 120),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6206,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u124 Z2700 124),(R Z7169 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4046 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1098 u30 30),Z5234,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1935,(R Z6642 u111 111),Z1935,Z1935⟩,⟨(R u121 Z2944 121),(R Z7646 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4366 u91 91),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1209,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1209,Z1209⟩,⟨Z2163,(R Z6853 u111 111),Z2163,Z2163⟩,⟨(R Z3235 u64 64),Z7783,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z622 u45 45),(R Z4735 u78 78),(R Z622 u45 45),(R Z622 u45 45)⟩,⟨Z1461,(R Z5990 u30 30),Z1461,Z1461⟩,⟨Z2421,Z7042,Z2421,Z2421⟩,Z3530⟩,⟨⟨Z899,(R (R Z4900 u78 78) u120 120),Z899,Z899⟩,⟨(R u65 Z1700 65),Z6374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),(R Z7245 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3782,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z913,Z4920,Z913,Z913⟩,⟨Z1729,(R Z6398 u64 64),Z1729,Z1729⟩,⟨(R u117 Z2745 117),Z7259,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,Z4114,Z175,Z175⟩,⟨Z1103,(R Z5281 u120 120),Z1103,Z1103⟩,⟨Z1947,(R Z6662 u111 111),Z1947,Z1947⟩,⟨(R u57 Z2953 57),Z7652,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4396 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5586,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2175,Z6863,Z2175,Z2175⟩,⟨(R (R (R Z3260 u111 111) u123 123) u125 125),(R Z7800 u111 111),(R (R (R Z3260 u111 111) u123 123) u125 125),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4742 u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1473,Z6010,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7062,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),Z5006,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,Z6469,Z1782,Z1782⟩,⟨(R u117 Z2784 117),(R Z7358 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z249,(R Z4194 u91 91),Z249,Z249⟩,⟨Z1123,(R (R Z5375 u48 48) u112 112),Z1123,Z1123⟩,⟨Z2010,(R Z6728 u111 111),Z2010,Z2010⟩,⟨(R u57 Z3012 57),(R Z7681 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z466,Z4546,Z466,Z466⟩,⟨Z1296,(R (R Z5732 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2204,Z6905,Z2204,Z2204⟩,⟨Z3355,(R Z7842 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z706 16),(R (R (R Z4777 u48 48) u78 78) u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6082,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2608,Z7119,Z2608,Z2608⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3878,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5108 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),Z6526,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2844 117),(R Z7511 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z316,Z4258,Z316,Z316⟩,⟨Z1153,(R Z5430 u91 91),Z1153,Z1153⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z6769 u30 30),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u124 (R Z3101 u123 123) 124),Z7712,(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨Z532,Z4614,Z532,Z532⟩,⟨Z1329,(R (R Z5796 u48 48) u112 112),Z1329,Z1329⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6970 u64 64),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3418⟩,⟨⟨Z745,(R (R (R Z4809 u78 78) u91 91) u120 120),Z745,Z745⟩,⟨Z1566,Z6154,Z1566,Z1566⟩,⟨Z2666,(R Z7142 u111 111),Z2666,Z2666⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4007 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),(R (R Z5176 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),(R Z6598 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2920 57),(R (R Z7596 u30 30) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4326 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,(R Z5502 u91 91),Z1181,Z1181⟩,⟨Z2145,(R Z6838 u64 64),Z2145,Z2145⟩,⟨Z3200,(R (R Z7753 u30 30) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z574 68),Z4674,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1364,(R Z5859 u120 120),Z1364,Z1364⟩,⟨Z2348,(R Z7015 u64 64),Z2348,Z2348⟩,Z3475⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4869 u48 48) u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6262,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u53 Z2721 53),Z7182,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z4936,Z917,Z917⟩,⟨Z1746,Z6414,Z1746,Z1746⟩,⟨(R (R u117 Z2752 117) u125 125),Z7279,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4130 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1108,(R (R Z5296 u48 48) u112 112),Z1108,Z1108⟩,⟨Z1979,Z6682,Z1979,Z1979⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7661,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4420,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5673 u48 48) u102 102) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,(R Z6873 u64 64),Z2180,Z2180⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7812 u111 111),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4747 u78 78) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1485,(R Z6026 u64 64),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7067 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R Z5036 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,(R Z6481 u111 111),Z1802,Z1802⟩,⟨Z2806,(R Z7387 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z257,Z4218,Z257,Z257⟩,⟨Z1127,(R (R Z5398 u48 48) u112 112),Z1127,Z1127⟩,⟨(R Z2028 u111 111),(R Z6738 u30 30),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u124 Z3089 124),(R Z7691 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z490,(R (R Z4564 u48 48) u112 112),Z490,Z490⟩,⟨(R Z1310 u30 30),(R (R Z5737 u48 48) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2217,Z6913,Z2217,Z2217⟩,Z3373⟩,⟨⟨(R u16 Z710 16),(R Z4788 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 Z1554 32),Z6102,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2623,Z7124,Z2623,Z2623⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3882,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5131 u48 48) u102 102) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z6538 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2848 117),(R (R Z7530 u30 30) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z327,Z4278,Z327,Z327⟩,⟨Z1161,(R Z5472 u91 91),Z1161,Z1161⟩,⟨(R u121 Z2112 121),(R Z6778 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7723,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4654 u48 48) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1336,(R (R Z5801 u48 48) u112 112),Z1336,Z1336⟩,⟨(R u124 Z2282 124),(R Z6981 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3425⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R (R Z4819 u48 48) u78 78) u112 112),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1571,Z6170,Z1571,Z1571⟩,⟨Z2673,Z7150,Z2673,Z2673⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4023 u48 48) u78 78) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R Z5189 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),Z6614,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2927 57),Z7634,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1187 32),(R Z5531 u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2154,(R Z6842 u30 30),Z2154,Z2154⟩,⟨(R Z3206 u125 125),(R (R Z7762 u30 30) u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4694 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1399 32),Z5958,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2368,(R Z7026 u64 64),Z2368,Z2368⟩,Z3493⟩,⟨⟨Z864,(R (R (R (R Z4885 u48 48) u78 78) u112 112) u120 120),Z864,Z864⟩,⟨Z1659,Z6286,Z1659,Z1659⟩,⟨(R u53 Z2726 53),(R Z7187 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,(R (R (R Z4959 u48 48) u91 91) u112 112),Z938,Z938⟩,⟨(R Z1763 u102 102),Z6426,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2756 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4162 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1115,(R Z5309 u120 120),Z1115,Z1115⟩,⟨Z1985,(R Z6702 u111 111),Z1985,Z1985⟩,⟨(R u121 Z2977 121),Z7667,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4498 u102 102) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z5689 u48 48) u102 102) u112 112) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,(R (R Z6882 u64 64) u111 111),Z2186,Z2186⟩,⟨Z3331,(R Z7824 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z657,(R (R Z4756 u78 78) u102 102),Z657,Z657⟩,⟨(R Z1497 u125 125),Z6046,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2575,Z7093,Z2575,Z2575⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z5042,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R Z6491 u64 64),Z1813,Z1813⟩,⟨(R u53 Z2810 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4234,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1132,Z5407,Z1132,Z1132⟩,⟨Z2042,Z6744,Z2042,Z2042⟩,⟨(R u124 Z3093 124),Z7699,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z503,Z4586,Z503,Z503⟩,⟨Z1316,(R (R Z5768 u48 48) u112 112),Z1316,Z1316⟩,⟨(R (R Z2236 u111 111) u123 123),Z6923,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3382⟩,⟨⟨(R u16 Z714 16),(R Z4798 u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u32 Z1558 32),Z6122,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2645,(R Z7131 u30 30),Z2645,Z2645⟩,Z3629⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3886,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1023,(R (R Z5141 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z6554 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2880 u64 64),Z7567,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z332,Z4290,Z332,Z332⟩,⟨Z1165,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1165,Z1165⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6819 u30 30),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7733 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,(R (R Z5842 u48 48) u112 112),Z1340,Z1340⟩,⟨(R u109 Z2328 109),(R Z6995 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3445⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R (R Z4843 u78 78) u102 102),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1594,(R Z6194 u30 30),Z1594,Z1594⟩,⟨(R Z2692 u60 60),(R Z7162 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4031 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1079,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1079,Z1079⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6630,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u121 Z2934 121),(R Z7642 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4350 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1200 32),(R (R Z5552 u48 48) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2160,(R (R Z6847 u30 30) u64 64),Z2160,Z2160⟩,⟨(R Z3232 u64 64),(R (R Z7768 u30 30) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z605,(R Z4714 u120 120),Z605,Z605⟩,⟨(R u124 Z1436 124),Z5978,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2418,(R (R Z7035 u64 64) u111 111),Z2418,Z2418⟩,Z3501⟩,⟨⟨Z888,(R (R Z4894 u78 78) u120 120),Z888,Z888⟩,⟨(R u65 Z1692 65),Z6358,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2735 53),(R Z7235 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,(R (R Z4972 u48 48) u112 112),Z950,Z950⟩,⟨Z1773,Z6450,Z1773,Z1773⟩,⟨(R u53 Z2760 53),Z7339,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4182,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,Z5339,Z1119,Z1119⟩,⟨Z2000,(R Z6721 u30 30),Z2000,Z2000⟩,⟨(R u121 Z2981 121),Z7674,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z459,(R (R Z4526 u48 48) u112 112),Z459,Z459⟩,⟨(R Z1282 u91 91),(R Z5701 u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2190,(R Z6898 u111 111),Z2190,Z2190⟩,⟨Z3341,(R Z7834 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z665 16),(R Z4763 u78 78),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1533,Z6070,Z1533,Z1533⟩,⟨Z2585,Z7112,Z2585,Z2585⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3874,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z5072,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,Z6506,Z1817,Z1817⟩,⟨(R u53 Z2820 53),Z7503,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z303,Z4250,Z303,Z303⟩,⟨Z1137,(R (R Z5419 u91 91) u102 102),Z1137,Z1137⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6754 u30 30),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u124 Z3097 124),Z7706,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z517,(R (R Z4595 u48 48) u112 112),Z517,Z517⟩,⟨Z1322,(R (R Z5773 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2242,(R Z6931 u64 64),Z2242,Z2242⟩,Z3390⟩,⟨⟨Z723,(R (R Z4804 u78 78) u91 91),Z723,Z723⟩,⟨(R u32 Z1562 32),Z6138,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2660 u123 123),(R (R Z7136 u30 30) u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3990 u78 78) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),(R Z5161 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),Z6570,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2914 57),(R Z7577 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4306,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1177,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1177,Z1177⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6828 u64 64),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7742 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4669 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1347,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1347,Z1347⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z7008 u64 64),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3469⟩,⟨⟨(R (R u16 Z780 16) u48 48),(R Z4857 u78 78),(R (R u16 Z780 16) u48 48),(R (R u16 Z780 16) u48 48)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6210,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u124 Z2701 124),(R (R Z7171 u64 64) u111 111),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4062 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1099,(R (R (R Z5251 u48 48) u102 102) u112 112),Z1099,Z1099⟩,⟨Z1937,Z6646,Z1937,Z1937⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z7648 u30 30),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨Z387,(R Z4368 u91 91),Z387,Z387⟩,⟨Z1211,(R (R Z5570 u48 48) u112 112),Z1211,Z1211⟩,⟨Z2164,(R Z6855 u64 64),Z2164,Z2164⟩,⟨Z3237,(R Z7786 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4736 u78 78) u91 91),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1469 u30 30),Z5994,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2423 u45 45) u48 48),Z7047,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3531⟩,⟨⟨Z901,(R Z4903 u78 78),Z901,Z901⟩,⟨Z1706,Z6377,Z1706,Z1706⟩,⟨(R u117 Z2740 117),(R Z7248 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31934 ok31934)
