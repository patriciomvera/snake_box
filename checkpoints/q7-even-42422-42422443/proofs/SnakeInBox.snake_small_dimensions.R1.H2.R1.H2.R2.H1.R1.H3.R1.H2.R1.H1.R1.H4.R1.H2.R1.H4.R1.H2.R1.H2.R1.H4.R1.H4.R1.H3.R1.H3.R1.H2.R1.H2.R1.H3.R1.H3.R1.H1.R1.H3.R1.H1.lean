import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326229) (lf 1153022669072302092) (lf 90117)) (node (lf 125355601207428) (lf 139646903238710) (lf 114355518242896) (lf 125355601207428)) (node (lf 4899528773) (lf 102258474139700) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803241) (lf 9372081028500401651824) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1138699) (lf 3342661) (lf 1153012774138593302) (lf 1138699)) (node (lf 25841409253391) (lf 1117012563415990362) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 981886979388424246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114734831) (lf 792714904921833492) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 3506545) (lf 140748226543648) (lf 1543675923)) (node (lf 34638307581975) (lf 119857371365430) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 9150512904345811009594) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131109) (lf 87967574753312) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111115) (lf 95661001654277) (lf 140749300236336) (lf 14698111115)) (node (lf 105015911243935) (lf 963865983540690990) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 9150566958536455831630) (lf 1859747) (lf 1859747)) (node (lf 141304224653501) (lf 124806918504504) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1204359) (lf 3309861) (lf 1153009475066789902) (lf 1204359)) (node (lf 1384489) (lf 1144016568994218042) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 1080966172666970164) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 1022405085738827788) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3244369) (lf 7674737329858134196246) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 1080990363466727526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 963883575726948406) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488242360368) (lf 1022407285433204758) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1243006692703223812) (lf 3375485) (lf 140748494979108) (lf 1243006692703223812)) (node (lf 12416516248) (lf 1144016570537721914) (lf 12416516248) (lf 12416516248)) (node (lf 66526426882121) (lf 9298185936127558189114) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800679) (lf 1022425978070679588) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684796045) (lf 1135002772669693998) (lf 882806688208945208) (lf 12684796045)) (node (lf 4094042145) (lf 1135002771930923054) (lf 4094042145) (lf 4094042145)) (node (lf 9003056068993060733092) (lf 9150566962934502342742) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 1153061709118619838) (lf 124807186972732) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1351813) (lf 3522863) (lf 855762000700489742) (lf 1351813)) (node (lf 12416524453) (lf 1144026464598868044) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 1117005965339246644) (lf 44535388921925) (lf 44535388921925)) (node (lf 1663147) (lf 76972458442764) (lf 1663147) (lf 1663147))) (node (node (lf 113810124972175) (lf 3342685) (lf 828747000140202010) (lf 113810124972175)) (node (lf 7583703057) (lf 1144052852273938437) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1035947767908483126) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 124804636852246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963853893275631750) (lf 112159246352389) (lf 7010591507102250238000) (lf 963853893275631750)) (node (lf 105015911276699) (lf 1144027565653999694) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584816600607743361050) (lf 9298086866831360507980) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164280) (lf 1022425978204897318) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 720663361889681550) (lf 126450682724357) (lf 855787289199493180) (lf 720663361889681550)) (node (lf 1613893) (lf 7896134300734210031662) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 9372062999808240975958) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227907) (lf 1044959921408114758) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335889) (lf 3473723) (lf 720657310145576980) (lf 335889)) (node (lf 12550758539) (lf 981902375571374166) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 1117018059967332404) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 882783598934523918) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 3211625) (lf 7010591498306157215776) (lf 3288473613)) (node (lf 12550824083) (lf 10603642932) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 1144046255204073526) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 738678306463055904) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 113260301967438) (lf 8560136023695180660784) (lf 12416393367)) (node (lf 1024061) (lf 1117018062517633124) (lf 1024061) (lf 1024061)) (node (lf 1576329145188302926) (lf 9298194953222417596492) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 1024123) (lf 1022431476434206768) (lf 1024123) (lf 1024123))) (node (node (lf 11208532131) (lf 112155286749189) (lf 104459913625662) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 9298140893534214635566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 9298194966416557129828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326217) (lf 666609716973174796) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 90119) (lf 3162395) (lf 855760901188861964) (lf 90119)) (node (lf 88858040197222780681601030) (lf 963872580610506757) (lf 17180622936) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 119852807667764) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 138000521257008) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5033271307) (lf 3260743) (lf 7305739397988488773654) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 1144034160575987719) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 1116994970222805046) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 882786897469407252) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 3424627) (lf 7010555471708161441828) (lf 5570256915)) (node (lf 93696104703966975552176150) (lf 136350046027830) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 8486466146488078221370) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 1044923081460310048) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073901723) (lf 95661135872007) (lf 140749300285488) (lf 120409073901723)) (node (lf 105015844126878) (lf 1116988373152989230) (lf 105015844126878) (lf 105015844126878)) (node (lf 59930162274341) (lf 9298185947122674466894) (lf 59930162274341) (lf 59930162274341)) (node (lf 1153060609606910140) (lf 140749837197368) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1335435) (lf 3309863) (lf 6789194530728616263694) (lf 1335435)) (node (lf 7046766631) (lf 981896878013235276) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 927853678659469364) (lf 6107521035) (lf 6107521035)) (node (lf 1941731) (lf 1022408384273760268) (lf 1941731) (lf 1941731))) (node (node (lf 9731940491) (lf 3178841) (lf 140747555438614) (lf 9731940491)) (node (lf 8781505959783715618958) (lf 1135033558995271782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716465226540220432) (lf 1080977167783411766) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 141303419363537) (lf 1022413882503069718) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220755) (lf 3473789) (lf 7010555472807673069606) (lf 1220755)) (node (lf 136351858360472) (lf 1026932875830526028) (lf 136351858360472) (lf 136351858360472)) (node (lf 1549304248486510616) (lf 9298194943326812946490) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 7986798647) (lf 124805576359972) (lf 7986798647) (lf 7986798647))) (node (node (lf 103364831690892) (lf 9060139060) (lf 891813887597920312) (lf 103364831690892)) (node (lf 1441185969645944864) (lf 7896044228741662457902) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 108203214782563847118798918) (lf 8855464093750886432854) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304359002353) (lf 140750105632828) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 188423) (lf 3473717) (lf 891790797853736974) (lf 188423)) (node (lf 15637881001) (lf 1035941173053407310) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1080981565829988404) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 666610816820346894) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198828687) (lf 3514795) (lf 855768597904474138) (lf 113811198828687)) (node (lf 131953275027624) (lf 95668115259438) (lf 131953275027624) (lf 131953275027624)) (node (lf 16174948497) (lf 1144034160575987766) (lf 16174948497) (lf 16174948497)) (node (lf 974965) (lf 738675007928172570) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 138547525812229) (lf 828759094365454384) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 1080981568917209174) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 137453651968154) (lf 9150548943038434689100) (lf 137453651968154) (lf 137453651968154)) (node (lf 141303956299961) (lf 1044926379995193382) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 855771350710796430) (lf 131950455947316) (lf 891816086218522684) (lf 855771350710796430)) (node (lf 11953940561512800755716) (lf 9298086850338686091310) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500755045) (lf 8855473103149164445786) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 6644531288) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014184452) (lf 3244351) (lf 828743701202665492) (lf 79791760605869320014184452)) (node (lf 4094042125) (lf 1117010363385823237) (lf 4094042125) (lf 4094042125)) (node (lf 1062962225558880396) (lf 1117019159478976564) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 78071970070542) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 3342697) (lf 1153022670414479392) (lf 5436219409)) (node (lf 33538930286613) (lf 117658348077108) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 7600977394952135344186) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 792721501991600160) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 126454441500774) (lf 855780692398161968) (lf 1269787)) (node (lf 1564735) (lf 1117019162029260902) (lf 1564735) (lf 1564735)) (node (lf 2097312) (lf 9372026965513663807564) (lf 2097312) (lf 2097312)) (node (lf 2072827) (lf 124806381682736) (lf 2072827) (lf 2072827))) (node (node (lf 12013854883) (lf 119855827861558) (lf 140750642462788) (lf 12013854883)) (node (lf 127007486189767) (lf 9150611976940543574062) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659657) (lf 9372026978707803340900) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260685) (lf 7010483400919983849484) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548875) (lf 3178785) (lf 1153002877996924942) (lf 548875)) (node (lf 127004935774371) (lf 1035930177937129530) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047159881) (lf 138546787041332) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1022395190134030348) (lf 893027) (lf 893027))) (node (node (lf 9597722763) (lf 3490125) (lf 8560117995003019984918) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 1117018059967332357) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 936862535504150670) (lf 963882476215304246) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040714415) (lf 124804502618132) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 3375481) (lf 7010591500505180471332) (lf 14161191059)) (node (lf 3825655861) (lf 927843788423544890) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 9371909862027747311674) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 792723701014855716) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805797005) (lf 918829986595848197) (lf 846777891189915704) (lf 10805797005)) (node (lf 4228358201) (lf 918829986595913774) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076771388835266596) (lf 9298194954321929224270) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 14093884496544902529086) (lf 1022421581634715708) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597603) (lf 3440941) (lf 792711606051405838) (lf 1597603)) (node (lf 3825606697) (lf 1080976069815566412) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 1080976068271767604) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 1022418279878557708) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 3293529) (lf 6789194537325686030362) (lf 1171471)) (node (lf 7583703087) (lf 1135039055815114757) (lf 7583703087) (lf 7583703087)) (node (lf 132505178595533) (lf 981902372551442486) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347153) (lf 1022420479572934678) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10256632912558071889926) (lf 3383707) (lf 8560118003799113007142) (lf 10256632912558071889926)) (node (lf 94905178124558541550665754) (lf 1144026466142371916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52233044189267) (lf 9372026955618059157562) (lf 52233044189267) (lf 52233044189267)) (node (lf 16712130775) (lf 792724800526483494) (lf 16712130775) (lf 16712130775))) (node (node (lf 105014166282395) (lf 112155286732807) (lf 101161378709560) (lf 105014166282395)) (node (lf 4765294659) (lf 8855274920576303972398) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 8855473100950141190230) (lf 131407277777095) (lf 131407277777095)) (node (lf 17249067249) (lf 107758784053316) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1237127) (lf 3424567) (lf 8560226076996030562318) (lf 1237127)) (node (lf 352291) (lf 1117005966346223694) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947140) (lf 1026940568519524404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 720654012348891150) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842271574581174406) (lf 3457381) (lf 6789194540624220913696) (lf 7600842271574581174406)) (node (lf 131953274978448) (lf 963865988372807726) (lf 131953274978448) (lf 131953274978448)) (node (lf 5839151171) (lf 1135032458745249846) (lf 5839151171) (lf 5839151171)) (node (lf 1007735) (lf 828747000475746330) (lf 1007735) (lf 1007735))) (node (node (lf 2214797333) (lf 10603626503) (lf 1153022671488221232) (lf 2214797333)) (node (lf 4094124085) (lf 1026940572411920474) (lf 4094124085) (lf 4094124085)) (node (lf 191321265094732) (lf 9150566957436944203852) (lf 191321265094732) (lf 191321265094732)) (node (lf 136905641238713) (lf 1022418282294476848) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805829777) (lf 136348502523956) (lf 103360401997884) (lf 10805829777)) (node (lf 125907840344261) (lf 8486466139891008454702) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755017) (lf 9150666044325327929434) (lf 66527500755017) (lf 66527500755017)) (node (lf 3514795) (lf 17180680280) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3440961) (lf 855765299235373076) (lf 1646727)) (node (lf 11068532865974057385996) (lf 1135024762902249558) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 52232238784587) (lf 1135039055815114804) (lf 52232238784587) (lf 52232238784587)) (node (lf 7584210991) (lf 140752723230734) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 3506539) (lf 1153024869437767712) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 131951999451188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14094467220) (lf 8486421110491804434490) (lf 14094467220) (lf 14094467220)) (node (lf 2056403) (lf 846764697520144416) (lf 2056403) (lf 2056403))) (node (node (lf 1270064576834265098) (lf 136350046027781) (lf 1153029268558086192) (lf 1270064576834265098)) (node (lf 4228309039) (lf 1135039058096914544) (lf 4228309039) (lf 4228309039)) (node (lf 1859683) (lf 8412679181188222074958) (lf 1859683) (lf 1859683)) (node (lf 2072701) (lf 140752723509296) (lf 2072701) (lf 2072701))) (node (node (lf 3557072931) (lf 131948911968261) (lf 8560226107782356140102) (lf 3557072931)) (node (lf 127008023044291) (lf 9150620984139798331438) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835915977) (lf 9150666050922397696102) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260687) (lf 6789194529629104635916) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3293473) (lf 1153003977508569102) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1116994970222804997) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 963872580610506804) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 1022399588180606988) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 3440975) (lf 846759199626461206) (lf 10403045515)) (node (lf 97318524477583) (lf 1144039658604183652) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071970524325265550) (lf 1080976068271767606) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992464) (lf 693636812631130134) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 3473785) (lf 846766896207855652) (lf 12013756563)) (node (lf 8120639543) (lf 1035930179480633402) (lf 8120639543) (lf 8120639543)) (node (lf 135254360342678) (lf 9298140900131284402234) (lf 135254360342678) (lf 135254360342678)) (node (lf 8523817079) (lf 846766896543399972) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684845197) (lf 1116988373152940037) (lf 855785090444673080) (lf 12684845197)) (node (lf 4228325409) (lf 1026916379263418414) (lf 4228325409) (lf 4228325409)) (node (lf 128108474179749) (lf 9298276019115222040654) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304358953151) (lf 936852083230507068) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 303109) (lf 3359023) (lf 7674674275065304383502) (lf 303109)) (node (lf 11879653543) (lf 1135019264605519877) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 963883575726948404) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 1022421578413490188) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723237347941498886) (lf 3473755) (lf 1153018271965249562) (lf 81605370723237347941498886)) (node (lf 401425) (lf 1135043454599921784) (lf 401425) (lf 401425)) (node (lf 16174948559) (lf 1117010363385823286) (lf 16174948559) (lf 16174948559)) (node (lf 132506789224625) (lf 1022425977131155478) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118208171548823) (lf 3506559) (lf 855775194974240806) (lf 118208171548823)) (node (lf 105016045559963) (lf 1035941174596911182) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909905947) (lf 7896134317226884448332) (lf 52232909905947) (lf 52232909905947)) (node (lf 2039929) (lf 846767996055027750) (lf 2039929) (lf 2039929))) (node (node (lf 87421577519247) (lf 117656804573236) (lf 140749837140024) (lf 87421577519247)) (node (lf 14161584323) (lf 7896125293534955274286) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 9150666042126304673878) (lf 131407143297191) (lf 131407143297191)) (node (lf 17249018097) (lf 108858295648326) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 139269) (lf 3309881) (lf 78071634558990) (lf 139269)) (node (lf 11745452195) (lf 1135020364855738446) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 1135026961187029044) (lf 114912724082829) (lf 114912724082829)) (node (lf 893005) (lf 747675610113163278) (lf 893005) (lf 893005))) (node (node (lf 2214731791) (lf 3424615) (lf 792721501521838112) (lf 2214731791)) (node (lf 3959873587) (lf 1080959578684653614) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 1135033558256894006) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 1022431474957811738) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 10604306486) (lf 7674692308155511570480) (lf 5972959257)) (node (lf 68723570860085) (lf 1135026963469008986) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 9150611993433217990732) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153058410315284664) (lf 1130506872374657072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319057) (lf 139646903238708) (lf 891817185998585918) (lf 1319057)) (node (lf 1630279) (lf 9371909855430677545006) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 9372063002007264231514) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211529) (lf 140753059471464) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384601) (lf 3178821) (lf 6789122477532624715798) (lf 1384601)) (node (lf 26941189349415) (lf 1035947770123173978) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784527) (lf 1144052852273938484) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 720657310883774484) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 3408241) (lf 1153029267484344352) (lf 11879587985)) (node (lf 31339772796967) (lf 102265185058870) (lf 31339772796967) (lf 31339772796967)) (node (lf 16376168596) (lf 9371864826031473524794) (lf 16376168596) (lf 16376168596)) (node (lf 1728691) (lf 1022425977802244128) (lf 1728691) (lf 1728691))) (node (node (lf 14698143899) (lf 138549069406332) (lf 8560181059691454447664) (lf 14698143899)) (node (lf 69823216705591) (lf 1144052854421438588) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 9298122896727891165262) (lf 811043) (lf 811043)) (node (lf 14020088513050675216444) (lf 1022421581366280248) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 92370051022980) (lf 136347495350279) (lf 108857960136774) (lf 92370051022980)) (node (lf 8486466154191170060422) (lf 9372026949020989390894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 9372063008604333998182) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195157) (lf 1153018271025725452) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 7010609501709550452748) (lf 155653)) (node (lf 1368103) (lf 139647037456438) (lf 114355518275664) (lf 1368103)) (node (lf 5436416071) (lf 112155286749236) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063176) (lf 9372081032898448162936) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1006739467) (lf 3162439) (lf 6789194535126662774806) (lf 1006739467)) (node (lf 34637770711055) (lf 1135026961187028997) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 1026922976333217846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 828743701940862996) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 3539313) (lf 1153012775078117412) (lf 1812111379)) (node (lf 93694038668630720082395158) (lf 125354929586230) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232775721031) (lf 9298086856935755857978) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 124805307924512) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698373275) (lf 95661001654279) (lf 96763332231216) (lf 14698373275)) (node (lf 140200551866543) (lf 981880382318608430) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 9298140911126400680014) (lf 1876069) (lf 1876069)) (node (lf 1153060609606975724) (lf 101161714303032) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335431) (lf 3162407) (lf 1153011674090078222) (lf 1335431)) (node (lf 2751782949) (lf 927853678659469317) (lf 2751782949) (lf 2751782949)) (node (lf 5167996995) (lf 1116994970222805044) (lf 5167996995) (lf 5167996995)) (node (lf 614443) (lf 738667311346778124) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3260753) (lf 891795195900248086) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1117019159478976517) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540220488) (lf 981897974504865846) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312604388730732592) (lf 747680008159674390) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 1153049058962374692) (lf 10182836929063844724740)) (node (lf 16644513960) (lf 927853684028194892) (lf 16644513960) (lf 16644513960)) (node (lf 66526426882073) (lf 9371972912422530613306) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800663) (lf 1022431475628900388) (lf 8523800663) (lf 8523800663))) (node (node (lf 846764701211852940) (lf 1144009971319816197) (lf 1153029269094957112) (lf 846764701211852940)) (node (lf 3825606689) (lf 1144009971319881774) (lf 3825606689) (lf 3825606689)) (node (lf 9003074083391570215076) (lf 9298140915524447191126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1153061709118554302) (lf 103360737558588) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1613957) (lf 3375413) (lf 7674737325460087685134) (lf 1613957)) (node (lf 15637749925) (lf 963883579015348302) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140427) (lf 1135020364117164084) (lf 51132727140427) (lf 51132727140427)) (node (lf 9224444023323630321834) (lf 124803965714444) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 96217938911371) (lf 3162463) (lf 1153022670011826202) (lf 96217938911371)) (node (lf 132503030849705) (lf 1144052852273938439) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027432081) (lf 1080983764853276726) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107209818288) (lf 1044917583902171158) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 963857191877664902) (lf 117656804573189) (lf 7231952435987167510576) (lf 963857191877664902)) (node (lf 105015911211163) (lf 981902377114878038) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 8412679180088710447180) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466033208) (lf 1022431475763118118) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 855771900802187414) (lf 126452897726516) (lf 855787289467928636) (lf 855771900802187414)) (node (lf 55530505183301) (lf 8043708253324154880046) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 9372081014206750490710) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3252619) (lf 140752723689542) (lf 3252619) (lf 3252619)))) (node (node (node (lf 598033) (lf 3506491) (lf 6789194534027151147028) (lf 598033)) (node (lf 3288686629) (lf 1035945571099918422) (lf 3288686629) (lf 3288686629)) (node (lf 1062963875027697860) (lf 1135032458745249844) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676941) (lf 891790798189281294) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 3228009) (lf 828750298272432160) (lf 5435957261)) (node (lf 102266595197074) (lf 102265185058868) (lf 102266595197074) (lf 102266595197074)) (node (lf 14430134467) (lf 1135043453861691446) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 1022407286104293408) (lf 2056437) (lf 2056437))) (node (node (lf 10805780629) (lf 117658348478550) (lf 1153024870511509552) (lf 10805780629)) (node (lf 8389107765) (lf 1135032461027147876) (lf 8389107765) (lf 8389107765)) (node (lf 17248690337) (lf 9371981929517390020684) (lf 17248690337) (lf 17248690337)) (node (lf 1040507) (lf 96763667742768) (lf 1040507) (lf 1040507))) (node (node (lf 11476967587) (lf 112159246352438) (lf 140750239793214) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 9371927869829187059758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 9371981942711529554020) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178765) (lf 6493947545257412608012) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3195163) (lf 1153029266142167052) (lf 155655)) (node (lf 88859811084653856798556166) (lf 963872583899070522) (lf 17180639324) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 125351036895284) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 138001058127928) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812062219) (lf 3342663) (lf 828744800714293270) (lf 1812062219)) (node (lf 91277957880799342247591950) (lf 1144034161180262490) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405666967751) (lf 1135009369000722486) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 891794096724164628) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 3473779) (lf 792723700679311396) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 138549069316150) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641470487) (lf 8855401027962940342330) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980582645) (lf 1044959918857977888) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073868947) (lf 95666571755566) (lf 1153049059767681072) (lf 120409073868947)) (node (lf 139650796044462) (lf 1135002771930906670) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280644) (lf 9371972923417646891086) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1139548161054703804) (lf 140752723574840) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597579) (lf 3326247) (lf 6936768483318561112078) (lf 1597579)) (node (lf 3288670245) (lf 1026932871938015237) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 963882476215304244) (lf 13893214411) (lf 13893214411)) (node (lf 2056429) (lf 792710506875322380) (lf 2056429) (lf 2056429))) (node (node (lf 13758472331) (lf 3211609) (lf 1044917583902130198) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 1144040757645852677) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540187664) (lf 1117005965339246646) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507191877809) (lf 828744801452490774) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253525) (lf 3506557) (lf 8560081975002093977638) (lf 1253525)) (node (lf 136351858360472) (lf 1080976071359070284) (lf 136351858360472) (lf 136351858360472)) (node (lf 12691900403601495359512) (lf 9371981919621785370682) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986667575) (lf 1044925280483565604) (lf 7986667575) (lf 7986667575))) (node (node (lf 103364831641740) (lf 102258474123269) (lf 1153030368606601272) (lf 103364831641740)) (node (lf 1441185969377509408) (lf 8043618181331607306286) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798886) (lf 9150611998930776129622) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249067261) (lf 140752723623998) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 319495) (lf 3522869) (lf 8560181040999756775438) (lf 319495)) (node (lf 8560118009301034123428) (lf 1080977169192976462) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59929625501773) (lf 1117010363385823284) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584194637) (lf 675618016075104270) (lf 7584194637) (lf 7584194637))) (node (node (lf 6420178585566483398790) (lf 3375461) (lf 140747823890458) (lf 6420178585566483398790)) (node (lf 1080961229026295952) (lf 837765198806204462) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855378520966094717072) (lf 1035953265466703926) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958563) (lf 1022407285701640218) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 95668115193863) (lf 828759094633889840) (lf 2214797335)) (node (lf 9224218816401005428890) (lf 1117010365936238678) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020317460381850) (lf 9298122895628379537484) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 136905775456441) (lf 1044959919260631078) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1318945) (lf 136347495333893) (lf 891816086621175868) (lf 1318945)) (node (lf 13758931139) (lf 9371873826633658515502) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 9150621008329054142554) (lf 66528037642343) (lf 66528037642343)) (node (lf 3416479) (lf 15234482264) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 3350935) (lf 828743701471100948) (lf 1187975)) (node (lf 4093943821) (lf 1117010364392734806) (lf 4093943821) (lf 4093943821)) (node (lf 1062963875027648652) (lf 1135033558256894004) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584211047) (lf 124804099932174) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 3359083) (lf 7010609512704666730528) (lf 9731956877)) (node (lf 31339638464533) (lf 119857371365428) (lf 31339638464533) (lf 31339638464533)) (node (lf 14161584277) (lf 7896125300132025040954) (lf 14161584277) (lf 14161584277)) (node (lf 2023651) (lf 1022413883174158368) (lf 2023651) (lf 2023651))) (node (node (lf 1270046982567772170) (lf 131951999451141) (lf 855780692532379696) (lf 1270046982567772170)) (node (lf 4228341815) (lf 1135033560538775654) (lf 4228341815) (lf 4228341815)) (node (lf 17181573280) (lf 9298276018015710412876) (lf 17181573280) (lf 17181573280)) (node (lf 2089211) (lf 1044931877553332272) (lf 2089211) (lf 2089211))) (node (node (lf 12013887651) (lf 125351036895237) (lf 936857580050448454) (lf 12013887651)) (node (lf 127008023060679) (lf 9298185929530488422446) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 9298276031209849946212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162383) (lf 7010501415318493364236) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 7305586271203111387150) (lf 548883)) (node (lf 127005338443943) (lf 1080966172666970117) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 139646432886836) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 666609717308719116) (lf 1007725) (lf 1007725))) (node (node (lf 10403029131) (lf 3539277) (lf 1153022669743390742) (lf 10403029131)) (node (lf 105015240155307) (lf 1135032458745249797) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781587041621250719886) (lf 981896874993221686) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 81370505003028) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 3408249) (lf 1153022670682914852) (lf 10403111059)) (node (lf 66524279136309) (lf 963872585442574394) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 8486484160886587736122) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 1022413883442593828) (lf 2072821) (lf 2072821))) (node (node (lf 12684894363) (lf 963865986829303854) (lf 846777891324133432) (lf 12684894363)) (node (lf 4228358193) (lf 927837185984872494) (lf 4228358193) (lf 4228358193)) (node (lf 130307766132933) (lf 9150666037728258162766) (lf 130307766132933) (lf 130307766132933)) (node (lf 14093884496544902398014) (lf 1130507972691607612) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 8560081961807954444302) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1117004865827602437) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1117004865827602484) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 846753702403866636) (lf 2056431) (lf 2056431))) (node (node (lf 43433863553039) (lf 3342681) (lf 6936768489915630878746) (lf 43433863553039)) (node (lf 7583703087) (lf 1135039056553410672) (lf 7583703087) (lf 7583703087)) (node (lf 114912858316945) (lf 1026938369496236086) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057660081) (lf 855766399216762902) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777027746147745798) (lf 3408255) (lf 1153022670817132582) (lf 10256777027746147745798)) (node (lf 94905178124558541550600218) (lf 963883580558852174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52233044189211) (lf 9298276008120105762874) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783975) (lf 1022413883576811558) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521357582479) (lf 112159246352436) (lf 140749837107256) (lf 88521357582479)) (node (lf 5033730115) (lf 9150422825756193669166) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288199) (lf 9150621006130030886998) (lf 135805324288199) (lf 135805324288199)) (node (lf 141304224751857) (lf 107758784069700) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1368199) (lf 3473719) (lf 1153035863346249742) (lf 1368199)) (node (lf 483371) (lf 1135020364117164037) (lf 483371) (lf 483371)) (node (lf 100344827885064449117683724) (lf 1035947767908483124) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893029) (lf 1022405085873045518) (lf 893029) (lf 893029))) (node (node (lf 7600842271574514024582) (lf 3539301) (lf 6936768493214165762080) (lf 7600842271574514024582)) (node (lf 1466419) (lf 981880386882322478) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 1144039658134208566) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 846761398985261082) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 10604306484) (lf 7010609521500759752752) (lf 3825410069)) (node (lf 499771) (lf 1035947771666677850) (lf 499771) (lf 499771)) (node (lf 191323345494106) (lf 9298140910026889052236) (lf 191323345494106) (lf 191323345494106)) (node (lf 141303956185273) (lf 846773493613166640) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319071) (lf 138546787024901) (lf 140750105575484) (lf 1319071)) (node (lf 15369576645) (lf 8855401021365870575662) (lf 15369576645) (lf 15369576645)) (node (lf 66527500754985) (lf 9298239996915272777818) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 17181728856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253521) (lf 3473729) (lf 1153029266679037972) (lf 1253521)) (node (lf 11068532865973654683660) (lf 1144031961552699397) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 44535523139599) (lf 1144046255204073524) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735143) (lf 675621314609987604) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 3539307) (lf 855771896305139744) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 136350046027828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16376283284) (lf 8855355991966666555450) (lf 16376283284) (lf 16376283284)) (node (lf 2056371) (lf 1022420480244023328) (lf 2056371) (lf 2056371))) (node (node (lf 10671579283) (lf 136350046150776) (lf 7674737344151785357360) (lf 10671579283)) (node (lf 8523341879) (lf 1144046257351671920) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 8486466157483194499150) (lf 827491) (lf 827491)) (node (lf 68727329235005) (lf 846777891659677752) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3557105701) (lf 131948911968263) (lf 1153035867104346182) (lf 3557105701)) (node (lf 127008023109831) (lf 9298194936729743179822) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915945) (lf 9298240003512342544486) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293455) (lf 6936768482219049484300) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 6493947546356924235790) (lf 1204357)) (node (lf 1035920284480454790) (lf 1116994971229945914) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 981886979388424244) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 693631315072991244) (lf 909387) (lf 909387))) (node (node (lf 11476787339) (lf 3457359) (lf 1153024868766679062) (lf 11476787339)) (node (lf 105015240155279) (lf 1144039658134208519) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1117004865827602486) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 720658410395402262) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 3539321) (lf 1153024869706203172) (lf 14161240211)) (node (lf 8120639541) (lf 1080966175754420282) (lf 8120639541) (lf 8120639541)) (node (lf 1108003719927611542) (lf 9371927876426256826426) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147495) (lf 1022420480512458788) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805747853) (lf 1116988374160179246) (lf 855785090578890808) (lf 10805747853)) (node (lf 4228259873) (lf 1035923578652377134) (lf 4228259873) (lf 4228259873)) (node (lf 130307497435301) (lf 9372081009808703979598) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304358887615) (lf 1022431477239513148) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 565253) (lf 3408175) (lf 828740403070435342) (lf 565253)) (node (lf 12416524455) (lf 1135019264605519879) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 981897974504865844) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 882782499422896140) (lf 1859755) (lf 1859755))) (node (node (lf 9961593105863934074886) (lf 3490139) (lf 6936804518712649908250) (lf 9961593105863934074886)) (node (lf 925745) (lf 1144050653250650117) (lf 925745) (lf 925745)) (node (lf 14027448465) (lf 1135024762163740726) (lf 14027448465) (lf 14027448465)) (node (lf 141303419117745) (lf 1022431474689376278) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118208171532435) (lf 3539327) (lf 1153025969352065062) (lf 118208171532435)) (node (lf 103916399648939) (lf 1080977170870698062) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 8412643151291691417676) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306077785) (lf 1022420480646676518) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 105014032031895) (lf 119852807651333) (lf 140749837156408) (lf 105014032031895)) (node (lf 13624729795) (lf 8855355985369596788782) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 9298239994716249522262) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564759124410608) (lf 124807858028614) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 335877) (lf 3359035) (lf 1044913185855619086) (lf 335877)) (node (lf 12550791339) (lf 1144027563506122757) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 1144034160575987764) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 792711606386950158) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473615) (lf 3457383) (lf 792721501656055840) (lf 3288473615)) (node (lf 3691405347) (lf 1116988375703683118) (lf 3691405347) (lf 3691405347)) (node (lf 1794259) (lf 1144040757645852726) (lf 1794259) (lf 1794259)) (node (lf 811059) (lf 84669039837210) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 102265185689658) (lf 846773492874969136) (lf 5973155865)) (node (lf 8389107771) (lf 1144034162723766362) (lf 8389107771) (lf 8389107771)) (node (lf 69825364451407) (lf 9298185946023162839116) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531563521933496) (lf 882802290632196144) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2617548835) (lf 139646432870407) (lf 891817186132803646) (lf 2617548835)) (node (lf 47834058006599) (lf 8412697177994545545262) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738601) (lf 9372081016405773746266) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227913) (lf 5903597691702104670220) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646745) (lf 3195205) (lf 720658409657204758) (lf 1646745)) (node (lf 34637904994343) (lf 1080983764853276677) (lf 34637904994343) (lf 34637904994343)) (node (lf 43435743043599) (lf 918836583665713206) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735087) (lf 1022405086275698708) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 3441009) (lf 7674737335355692335136) (lf 14027071633)) (node (lf 34638441930791) (lf 112160789856310) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 8043708259921224646714) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1022431475360464928) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627475) (lf 139648581017726) (lf 1153030368069730352) (lf 12550627475)) (node (lf 69823216705583) (lf 95661135921198) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 8412697195586731589710) (lf 1876195) (lf 1876195)) (node (lf 14020088513050138345532) (lf 882806688678707256) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1026913085091496068) (lf 136348502523958) (lf 140750776664134) (lf 1026913085091496068)) (node (lf 8486466157489772093574) (lf 9298276001523035996206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835899593) (lf 9372081023002843512934) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227925) (lf 7231952416195958210572) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3211543) (lf 846753702068322316) (lf 286725)) (node (lf 30239724216359) (lf 918836587625283642) (lf 1044949469739335760) (lf 30239724216359)) (node (lf 5973286983) (lf 113254932594740) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063144) (lf 137998105337868) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812045835) (lf 3211591) (lf 6936768487716607623190) (lf 1812045835)) (node (lf 61026049777679) (lf 1135026961925505114) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 1035930175722176566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194287) (lf 846758100450377748) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3359091) (lf 6789194542823244169252) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 126454441230390) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317923927) (lf 9371873833230728282170) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566565) (lf 87967574769696) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008776339) (lf 95666571739182) (lf 140749300269104) (lf 102815008776339)) (node (lf 140200551866527) (lf 1026916379263402030) (lf 140200551866527) (lf 140200551866527)) (node (lf 64328477483045) (lf 8855464089352839921742) (lf 64328477483045) (lf 64328477483045)) (node (lf 9445872513900345131196) (lf 1044936275599843384) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597575) (lf 3211559) (lf 7674593210272011567118) (lf 1597575)) (node (lf 3288670247) (lf 927853682484691020) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 1135009369000722484) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 1022407284762116108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5167521805) (lf 3342673) (lf 1153030366324899862) (lf 5167521805)) (node (lf 8781442908838841073806) (lf 1117019160485757030) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396576851988690042896) (lf 1026933971449659446) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303419363561) (lf 1022408384944848918) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1243022086067363844) (lf 3416479) (lf 6789194543922755797030) (lf 1243022086067363844)) (node (lf 16644513944) (lf 963882481047224396) (lf 16644513944) (lf 16644513944)) (node (lf 1549304248486510664) (lf 8855473085556978401338) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8523800631) (lf 90166597976100) (lf 8523800631) (lf 8523800631))) (node (node (lf 87971266199692) (lf 1144009971319816199) (lf 7674737348549831868472) (lf 87971266199692)) (node (lf 1441185969646010416) (lf 7527109347266800336942) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892455) (lf 9371927891819419615318) (lf 1892455) (lf 1892455)) (node (lf 1148555360443678910) (lf 1044938474623098940) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1105927) (lf 3391797) (lf 891790797451083790) (lf 1105927)) (node (lf 12416589993) (lf 981897977524863054) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 1144027563506122804) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1044912086344032268) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 3277151) (lf 846761398649716762) (lf 113810124955787)) (node (lf 132503030849681) (lf 1144052852877934716) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178579089) (lf 1117012562409111606) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464106941382832) (lf 720660609418657818) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963857191810515078) (lf 119855827861509) (lf 7305739412282139934768) (lf 963857191810515078)) (node (lf 9224227824150620029098) (lf 1026938373388664918) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 137453652033738) (lf 8486466156383682871372) (lf 137453652033738) (lf 137453652033738)) (node (lf 13872496543862660726840) (lf 91266109603878) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 855771900802187406) (lf 131948911951877) (lf 8560145037491505184828) (lf 855771900802187406)) (node (lf 11953832472922519257092) (lf 8855364992568851546158) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1908841) (lf 8855464095949909688410) (lf 1908841) (lf 1908841)) (node (lf 3260675) (lf 124808529117264) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598041) (lf 3522875) (lf 6936768486617095995412) (lf 598041)) (node (lf 4094042149) (lf 1080981565829988357) (lf 4094042149) (lf 4094042149)) (node (lf 936861435992506508) (lf 1144039658134208564) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484301) (lf 1022425976594284558) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288604689) (lf 3260777) (lf 828750298540867616) (lf 3288604689)) (node (lf 31339638579237) (lf 112160789856308) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1144050653250650166) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 747685505717813280) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 119857371365381) (lf 7305766433879904206896) (lf 12416393365)) (node (lf 16980091067) (lf 1144039660281905252) (lf 16980091067) (lf 16980091067)) (node (lf 2097360) (lf 9150666036628746534988) (lf 2097360) (lf 2097360)) (node (lf 1007707) (lf 124806381633584) (lf 1007707) (lf 1007707))) (node (node (lf 12013838499) (lf 113254932594693) (lf 140750239809598) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 8486529190285791756334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404901) (lf 9150666049822886068324) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195149) (lf 6493974566855176880140) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548871) (lf 3244315) (lf 891789698342109196) (lf 548871)) (node (lf 88859811120682653817520134) (lf 981886982408585274) (lf 140753058463836) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 131948911968308) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052578913616040) (lf 138001326563388) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5033287691) (lf 3375437) (lf 828744800982728726) (lf 5033287691)) (node (lf 91277957943850287122169870) (lf 1035953265466703877) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 1144016568389681206) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 1022431474555158548) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 3539315) (lf 1153018272636338212) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 139648580960310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641372183) (lf 9150548933142830039098) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114405) (lf 140752723378208) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618172539877081226) (lf 837765192095219719) (lf 7010609525898806263864) (lf 8043618172539877081226)) (node (lf 139650796044446) (lf 1144009971319865390) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076773038304280612) (lf 8855473096552094679118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 2089087) (lf 140749837393976) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3375405) (lf 7010555459613533536270) (lf 1335443)) (node (lf 3825541157) (lf 1035940073541779532) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 981896874993221684) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 1022413881831981068) (lf 1941707) (lf 1941707))) (node (node (lf 13758505101) (lf 3227993) (lf 720660609083113498) (lf 13758505101)) (node (lf 1450033) (lf 1144040758115811430) (lf 1450033) (lf 1450033)) (node (lf 12396716465226405969936) (lf 1135020364117164086) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347177) (lf 1022418280549646358) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 3539325) (lf 1153018272770555942) (lf 1237015)) (node (lf 1531963) (lf 1117004868378099788) (lf 1531963) (lf 1531963)) (node (lf 1549304248486395928) (lf 9150666026733141884986) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114800375) (lf 1044959919126413348) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521357615255) (lf 102263641554996) (lf 936849883737489464) (lf 88521357615255)) (node (lf 1441184869865881632) (lf 8412553062806469427246) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 108202919607636519910162470) (lf 9298185951520720978006) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 141304358969585) (lf 891820485003231300) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 581639) (lf 3359031) (lf 1153030365788028942) (lf 581639)) (node (lf 1400875) (lf 1080977169327194190) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 1135024762163740724) (lf 51132727140365) (lf 51132727140365)) (node (lf 925805) (lf 1022399588314824718) (lf 925805) (lf 925805))) (node (node (lf 7600770206283894702214) (lf 3391845) (lf 6493992592248802672672) (lf 7600770206283894702214)) (node (lf 131953275027600) (lf 918829992099020846) (lf 131953275027600) (lf 131953275027600)) (node (lf 1728595) (lf 1080989262411497526) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 747682207182929946) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 95668115922990) (lf 828759094768107568) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 1135024764445753430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020317460381850) (lf 9371909871923351961676) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956283625) (lf 140752723427366) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 158331889188880) (lf 136348368306228) (lf 103360401965116) (lf 158331889188880)) (node (lf 125907840311491) (lf 8043744282121173909550) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 9298194960918998990938) (lf 62129454243913) (lf 62129454243913)) (node (lf 3449251) (lf 127550328954968) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253511) (lf 3375425) (lf 1153022669609173012) (lf 1253511)) (node (lf 11068316686594471133196) (lf 1135024762163740677) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 1695823) (lf 1144040757645852724) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 78071970103310) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 3391851) (lf 846764696781946912) (lf 10805715087)) (node (lf 33538661720085) (lf 125354929586228) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443285653) (lf 8043699252721969889338) (lf 16443285653) (lf 16443285653)) (node (lf 2023635) (lf 828750299010629664) (lf 2023635) (lf 2023635))) (node (node (lf 1270064574753816586) (lf 131951999623280) (lf 1153025970023153712) (lf 1270064574753816586)) (node (lf 4228341807) (lf 1144040759793533030) (lf 4228341807) (lf 4228341807)) (node (lf 17181573280) (lf 9372062994310682837068) (lf 17181573280) (lf 17181573280)) (node (lf 2056411) (lf 1044959919931719728) (lf 2056411) (lf 2056411))) (node (node (lf 8338730055520019054755) (lf 125351036895239) (lf 936857580318883910) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 9371972905825460846638) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404873) (lf 9372063007504822370404) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211535) (lf 738667311011233804) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548899) (lf 3244321) (lf 7674521152677973508110) (lf 548899)) (node (lf 127005338427555) (lf 1080966172666970119) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 918836583665713204) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 1022398488668962828) (lf 893003) (lf 893003))) (node (node (lf 11476770955) (lf 3359055) (lf 7305757412386998288406) (lf 11476770955)) (node (lf 97318524510351) (lf 1135032459483644004) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656526) (lf 1026932871938015286) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129722695761) (lf 1044916484390543380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 3424633) (lf 7010609514903689986084) (lf 12013723795)) (node (lf 3825655849) (lf 981886983952089146) (lf 3825655849) (lf 3825655849)) (node (lf 135254360342726) (lf 8855419042361449857082) (lf 135254360342726) (lf 135254360342726)) (node (lf 2007269) (lf 828752498033885220) (lf 2007269) (lf 2007269))) (node (node (lf 10403094669) (lf 981880385338818606) (lf 8560136028093227171896) (lf 10403094669)) (node (lf 4228358177) (lf 963865983540707374) (lf 4228358177) (lf 4228358177)) (node (lf 134705812644037) (lf 9298239990318203011150) (lf 134705812644037) (lf 134705812644037)) (node (lf 14093884496544365527102) (lf 882808887701962812) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 106501) (lf 3506477) (lf 1153018271159943182) (lf 106501)) (node (lf 7046897705) (lf 1117004865827602439) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 1135019264605519924) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 1022420478901846028) (lf 1958091) (lf 1958091))) (node (node (lf 9961448974183116652550) (lf 3359067) (lf 792718202718519322) (lf 9961448974183116652550)) (node (lf 401449) (lf 1144046255808168048) (lf 401449) (lf 401449)) (node (lf 14027448521) (lf 1035945568885194806) (lf 14027448521) (lf 14027448521)) (node (lf 141303419314385) (lf 882787996981035030) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 87421443301523) (lf 3441023) (lf 1153024869840420902) (lf 87421443301523)) (node (lf 94905178115550791936065562) (lf 981897979068366926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398278171) (lf 9372062984415078187066) (lf 51133398278171) (lf 51133398278171)) (node (lf 17114783959) (lf 828753597545512998) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014166282391) (lf 113254932578309) (lf 101161378742328) (lf 105014166282391)) (node (lf 13356277955) (lf 9297996778346138517550) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 9298194958719975735382) (lf 135805324288167) (lf 135805324288167)) (node (lf 17249050873) (lf 1044942872669610052) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1630343) (lf 3522871) (lf 78071634526222) (lf 1630343)) (node (lf 352267) (lf 1135020364721520718) (lf 352267) (lf 352267)) (node (lf 100344827939107644646129676) (lf 1080983764853276724) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 738668410858405902) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 3359079) (lf 7010555469509138186272) (lf 1187857)) (node (lf 3691421747) (lf 1026916383156109358) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 1080990361923141686) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 1022420479841370138) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 10603642885) (lf 7231970450385677025328) (lf 5972893717)) (node (lf 8389107771) (lf 1080983767940464730) (lf 8389107771) (lf 8389107771)) (node (lf 191323345494092) (lf 9371927886321861476428) (lf 191323345494092) (lf 191323345494092)) (node (lf 1153058410315284712) (lf 1022420481317765168) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805829785) (lf 138547525812276) (lf 140750105591868) (lf 10805829785)) (node (lf 15369609413) (lf 9150548926545760272430) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 9372026973210245202010) (lf 66528037642341) (lf 66528037642341)) (node (lf 3383707) (lf 17180680286) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384593) (lf 3522881) (lf 891794096388620308) (lf 1384593)) (node (lf 11068532865974057336844) (lf 1144031962157006934) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 52232238784583) (lf 1135043453861691444) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927759) (lf 693635713119502356) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 3285391) (lf 855771896439357472) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 138549069316148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134154513055892) (lf 9150503897146556252218) (lf 134154513055892) (lf 134154513055892)) (node (lf 1859795) (lf 882793494539173920) (lf 1859795) (lf 1859795))) (node (node (lf 10671579275) (lf 138549069316101) (lf 891809489417191472) (lf 10671579275)) (node (lf 8523341871) (lf 1135043456143425656) (lf 8523341871) (lf 8523341871)) (node (lf 843875) (lf 8855401038958056620110) (lf 843875) (lf 843875)) (node (lf 14020088513050675347548) (lf 1022420481854636088) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6778429477) (lf 131950455947318) (lf 108857960104006) (lf 6778429477)) (node (lf 7896134315035445444742) (lf 9150666020136072118318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 9372026979807314968678) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326223) (lf 7010555458514021908492) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1153006176531857422) (lf 1335429)) (node (lf 1035923583082487942) (lf 1135009369000722437) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 1026922976333217844) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 1022401787203895308) (lf 909355) (lf 909355))) (node (node (lf 13624270987) (lf 3178833) (lf 855766398747000854) (lf 13624270987)) (node (lf 131404458762415) (lf 1144039658738401380) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434573) (lf 1135019264605519926) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225344864161882050265136) (lf 1022405086409916438) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 1153029267752779812) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 1116994972773449786) (lf 8120639513) (lf 8120639513)) (node (lf 135254360244374) (lf 8486529196882861523002) (lf 135254360244374) (lf 135254360244374)) (node (lf 8121147479) (lf 1022421580024102948) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684894357) (lf 1135002771930857477) (lf 1153025970560024632) (lf 12684894357)) (node (lf 4094107697) (lf 1080959575597170734) (lf 4094107697) (lf 4094107697)) (node (lf 9003074085041039229124) (lf 8412697199984778100822) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 1153061709118619886) (lf 103360737509436) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1155205) (lf 3440943) (lf 1153022669206519822) (lf 1155205)) (node (lf 15637749927) (lf 1135019265344110668) (lf 15637749927) (lf 15637749927)) (node (lf 8043708269824413548682) (lf 1026933971449659444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056395) (lf 1022425976460066828) (lf 2056395) (lf 2056395))) (node (node (lf 9961593105863866925062) (lf 3539291) (lf 7010591495007622332442) (lf 9961593105863866925062)) (node (lf 7583703057) (lf 1144050653250650119) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595473) (lf 1144031961552699446) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014928) (lf 82470016581654) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 711652314142883974) (lf 10604306437) (lf 1153030367398641702) (lf 711652314142883974)) (node (lf 103916399648923) (lf 1117005967889727566) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 8855365009061525962828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 1022421580158320678) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 105014031999119) (lf 119852807651335) (lf 7231979464182001549372) (lf 105014031999119)) (node (lf 14161600707) (lf 9298077843139431333934) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 9372026971011221946454) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162371) (lf 124807858077766) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598021) (lf 3391803) (lf 140747018584078) (lf 598021)) (node (lf 11745452171) (lf 1144027564110495822) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 1035953265466703924) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980517101) (lf 828740403405979662) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957263) (lf 3539303) (lf 1153018272367902752) (lf 5435957263)) (node (lf 3691405331) (lf 1135002774213197870) (lf 3691405331) (lf 3691405331)) (node (lf 1728707) (lf 1117024657037197366) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 84669039869978) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 112160790339660) (lf 846773493143404592) (lf 10268893333)) (node (lf 499765) (lf 1035953269224816740) (lf 499765) (lf 499765)) (node (lf 69825364418639) (lf 9371972922318135263308) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153058410315186360) (lf 891809489886953520) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2886000675) (lf 139647037456436) (lf 104459913592894) (lf 2886000675)) (node (lf 56630687948871) (lf 8855419035764380090414) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 8855473108646722584676) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260681) (lf 6493893502061884063756) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646761) (lf 3227973) (lf 7305658333195195957270) (lf 1646761)) (node (lf 26941189316623) (lf 1080983766396960858) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104534031) (lf 927843783054671926) (lf 52232104534031) (lf 52232104534031)) (node (lf 7449731119) (lf 738671709393289236) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 3457393) (lf 891800693458386976) (lf 14027202705)) (node (lf 34638441930775) (lf 113260301500470) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721043) (lf 8486430117691059191866) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007157) (lf 87967574720544) (lf 2007157) (lf 2007157))) (node (node (lf 14698111123) (lf 139648580960263) (lf 96763197980720) (lf 14698111123)) (node (lf 69823216672815) (lf 837765192095268910) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 8486484171881704013902) (lf 1892579) (lf 1892579)) (node (lf 114852565098911132447113276) (lf 891813887933464632) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026913085091496068) (lf 138546787041285) (lf 1044943972181196870) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 9372062977818008420398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 9298276037806919712880) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277077) (lf 7674674273965792755724) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 1153024868095590412) (lf 548869)) (node (lf 56628540203047) (lf 927843786880041018) (lf 140751447769168) (lf 56628540203047)) (node (lf 7047028807) (lf 117653515976756) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 137998642208788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885787659) (lf 3227975) (lf 1153018271696814102) (lf 2885787659)) (node (lf 91276186993368266130636814) (lf 1144034160575987717) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300615) (lf 1080966172666970166) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 1022420479438716948) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 3391859) (lf 6936768495413189017636) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 131951999451190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775720983) (lf 8043744288718243676218) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 137999447474208) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008776331) (lf 95661135872005) (lf 1044931877553291312) (lf 102815008776331)) (node (lf 140200551768223) (lf 1080959575597154350) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 9150611994532729618510) (lf 57731139018789) (lf 57731139018789)) (node (lf 1153060609606975676) (lf 1044959920468590648) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1204363) (lf 3227943) (lf 1153012773601722382) (lf 1204363)) (node (lf 3825541159) (lf 963882476215304197) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 1144016568389681204) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 747674510601535500) (lf 1958125) (lf 1958125))) (node (node (lf 9887797105876965343236) (lf 3424599) (lf 936831192174034966) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 1135033558256893957) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901283135817486237712) (lf 1035941170838618166) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074449) (lf 792716004433461270) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268876947) (lf 3441021) (lf 6936768496512700645414) (lf 10268876947)) (node (lf 136351858360472) (lf 981896879556739148) (lf 136351858360472) (lf 136351858360472)) (node (lf 1549287205854838808) (lf 9150620990736868098106) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 7986798679) (lf 124805576327204) (lf 7986798679) (lf 7986798679))) (node (node (lf 103364831690900) (lf 1144009971924451374) (lf 891813887195267128) (lf 103364831690900)) (node (lf 1441185969646010400) (lf 7600896323561772761134) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 57731273252903) (lf 8486529212276024311894) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002361) (lf 1044959920737026108) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 122887) (lf 3424565) (lf 891790797719519246) (lf 122887)) (node (lf 15637815465) (lf 1026933971449659397) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140421) (lf 981902372551442484) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 1044959917515800588) (lf 7584194661) (lf 7584194661))) (node (node (lf 113811198697611) (lf 3318163) (lf 1153024869035114522) (lf 113811198697611)) (node (lf 97318457376912) (lf 95668115243054) (lf 97318457376912) (lf 97318457376912)) (node (lf 16174948553) (lf 1135026961187029046) (lf 16174948553) (lf 16174948553)) (node (lf 9445818463007429755056) (lf 1022405086678351898) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 131950455947269) (lf 7674674293757002055728) (lf 1253401)) (node (lf 9224227824150620029082) (lf 1035945572643422294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 137453652033690) (lf 8855401037858544992332) (lf 137453652033690) (lf 137453652033690)) (node (lf 13872496542763149099064) (lf 124805710544934) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 855771900802154638) (lf 131948911951879) (lf 1153029269363392572) (lf 855771900802154638)) (node (lf 11953940559313576148996) (lf 9150512897748741242926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 9371972930014716657754) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293443) (lf 1044959922079203408) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598057) (lf 3211583) (lf 1153018271562596372) (lf 598057)) (node (lf 3288637453) (lf 1080981567373705302) (lf 3288637453) (lf 3288637453)) (node (lf 1062963875027697804) (lf 1080990361923141684) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135039063399366860) (lf 1022431474152505358) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5436088337) (lf 3309929) (lf 828750298675085344) (lf 5436088337)) (node (lf 33538930286629) (lf 113260301500468) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 1144052852273938486) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 1022408385615937568) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 119857371734106) (lf 855780692129726512) (lf 12416458905)) (node (lf 16912982202) (lf 1080990365010231398) (lf 16912982202) (lf 16912982202)) (node (lf 1704096) (lf 9298239989218691383372) (lf 1704096) (lf 1704096)) (node (lf 1007675) (lf 96763667791920) (lf 1007675) (lf 1007675))) (node (node (lf 11476983971) (lf 119852807667717) (lf 1153049060707205182) (lf 11476983971)) (node (lf 118211393167559) (lf 8855464071760653877294) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835916005) (lf 9298240002412830916708) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244301) (lf 6936696424625011425292) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3277083) (lf 666610816484802574) (lf 155659)) (node (lf 96218610196643) (lf 1035930177802911802) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047094345) (lf 136347495350324) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 639588119544446988) (lf 909421) (lf 909421))) (node (node (lf 2885902347) (lf 3457357) (lf 828744801116946454) (lf 2885902347)) (node (lf 91277957943850287122137102) (lf 1080989262411497477) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071971074416656582) (lf 927853678659469366) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114718383) (lf 81370504953876) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 3252619) (lf 6936804524210208047140) (lf 12013707411)) (node (lf 1515577) (lf 918836589168787514) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 9298122885732774887482) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040053) (lf 1022408385884373028) (lf 2040053) (lf 2040053))) (node (node (lf 10805797013) (lf 837765197262700590) (lf 7674692312553558081592) (lf 10805797013)) (node (lf 139650795946142) (lf 837765192095285294) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598382910851810972958756) (lf 9150621001731984375886) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 14093884496544902529118) (lf 855787289937690684) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3391789) (lf 792711605917188110) (lf 1597587)) (node (lf 7046766629) (lf 1080976068271767557) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 1026932871938015284) (lf 14698520779) (lf 14698520779)) (node (lf 1941675) (lf 828739303894351884) (lf 1941675) (lf 1941675))) (node (node (lf 918813498284261508) (lf 3277145) (lf 7010510430214329516058) (lf 918813498284261508)) (node (lf 401455) (lf 1144040758250029158) (lf 401455) (lf 401455)) (node (lf 14027448525) (lf 1144027563506122806) (lf 14027448525) (lf 14027448525)) (node (lf 132507057856721) (lf 846759199962005526) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47832447000599) (lf 3359103) (lf 7010591501604692099110) (lf 47832447000599)) (node (lf 94905178124558541550665770) (lf 1135019266887614540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 9298239979323086733370) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 140752723410980) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521357615247) (lf 112155286732805) (lf 936849883871707192) (lf 88521357615247)) (node (lf 1597507) (lf 8486340039101441851438) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 9371972927815693402198) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 17249067257) (lf 107758784020548) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1171591) (lf 3408183) (lf 936826793993306126) (lf 1171591)) (node (lf 385067) (lf 1117005965339246597) (lf 385067) (lf 385067)) (node (lf 51132458639373) (lf 1144031961552699444) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501029) (lf 693632414584619022) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 3424613) (lf 6936714450018637217824) (lf 7600842263877932630150)) (node (lf 1080961229026295952) (lf 927837191353778222) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107619411) (lf 1117018059967332406) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 792718203456716826) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 10603626501) (lf 8560118009296671146032) (lf 5972893719)) (node (lf 1548349) (lf 1144031963700510806) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 8855419052257054507084) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956283577) (lf 828759095103651888) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805829785) (lf 136347495333895) (lf 140750105542716) (lf 10805829785)) (node (lf 15369543875) (lf 8412679163596036030510) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243881) (lf 9371981937213971415130) (lf 62129454243881) (lf 62129454243881)) (node (lf 3482023) (lf 127558583386200) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384583) (lf 3408193) (lf 1153024868632461332) (lf 1384583)) (node (lf 11068532865974057386020) (lf 1135024762163740679) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 44535523139655) (lf 1117024657037197364) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 1044959917650018318) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 3457387) (lf 846764697184600096) (lf 11879456911)) (node (lf 93089501971846011145191444) (lf 126454441230388) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16376283332) (lf 8412634134196832010298) (lf 16376283332) (lf 16376283332)) (node (lf 2023603) (lf 1022418281220735008) (lf 2023603) (lf 2023603))) (node (node (lf 1270064576834265106) (lf 131951999639664) (lf 882802290162434096) (lf 1270064576834265106)) (node (lf 8523341883) (lf 1117024659587399792) (lf 8523341883) (lf 8523341883)) (node (lf 17181573280) (lf 9372081008709192351820) (lf 17181573280) (lf 17181573280)) (node (lf 2056379) (lf 1044931878828441648) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 126450682740741) (lf 936857580453101638) (lf 1351717)) (node (lf 127007486173379) (lf 8855473078959908634670) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404841) (lf 9372081021903331885156) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244303) (lf 1153011673955860492) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 675618015739559950) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 1080966174210916410) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 927843783054671924) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 675616916563476492) (lf 892971) (lf 892971))) (node (node (lf 13624254603) (lf 3408207) (lf 846759199223808022) (lf 13624254603)) (node (lf 105015240155303) (lf 1144039658134208517) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416623758) (lf 1035940071326974006) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129454063665) (lf 140747421278228) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 3449251) (lf 846766896073637924) (lf 14161207443)) (node (lf 3825655833) (lf 1026922980225876026) (lf 3825655833) (lf 3825655833)) (node (lf 118211594469526) (lf 9150566947541339553850) (lf 118211594469526) (lf 118211594469526)) (node (lf 2023543) (lf 1022418281489170468) (lf 2023543) (lf 2023543))) (node (node (lf 12684845205) (lf 1080959577141149742) (lf 1153024871048380472) (lf 12684845205)) (node (lf 4228325425) (lf 981880382318624814) (lf 4228325425) (lf 4228325425)) (node (lf 134705812644005) (lf 9372026966613175435342) (lf 134705812644005) (lf 134705812644005)) (node (lf 115457101795695841518534718) (lf 891816086956720188) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 172037) (lf 3522861) (lf 7305739393590442262542) (lf 172037)) (node (lf 11342766245) (lf 1117004866834595916) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 1144026463994478644) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 855760901658624012) (lf 1958059) (lf 1958059))) (node (node (lf 9961593089371192508422) (lf 3391835) (lf 792718203121172506) (lf 9961593089371192508422)) (node (lf 7583703081) (lf 1135043453861691397) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595529) (lf 1080981565829988406) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314353) (lf 891795196235792406) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118207768879251) (lf 3473791) (lf 855775194840023078) (lf 118207768879251)) (node (lf 105016045559987) (lf 1026933975342153806) (lf 105016045559987) (lf 105016045559987)) (node (lf 51133398212635) (lf 9372080998813587701818) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781975) (lf 1022418281623388198) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014166282383) (lf 113258757996596) (lf 1044936275599786040) (lf 105014166282383)) (node (lf 13624713411) (lf 9371783754641110941742) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 9371981935014948159574) (lf 128108608413863) (lf 128108608413863)) (node (lf 17249050865) (lf 1022431477910601798) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 139271) (lf 3277113) (lf 140747018534926) (lf 139271)) (node (lf 3959808043) (lf 1135020364117164039) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082885) (lf 1117012562409111604) (lf 114912724082885) (lf 114912724082885)) (node (lf 1024109) (lf 1022407284896333838) (lf 1024109) (lf 1024109))) (node (node (lf 1140973581) (lf 3408231) (lf 792721501253402656) (lf 1140973581)) (node (lf 3959857203) (lf 1035923582410866734) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 1117019159478976566) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 882790196004290586) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 10603642887) (lf 7305757426680649449520) (lf 3825475609)) (node (lf 4094124085) (lf 1117012564959494234) (lf 4094124085) (lf 4094124085)) (node (lf 52232909938767) (lf 8855464088253328293964) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445854497302812360888) (lf 846773495223779376) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319065) (lf 139646432870405) (lf 7674737351848366751806) (lf 1319065)) (node (lf 8412634141899923931268) (lf 9298122879135705120814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 9298276025712291807322) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178761) (lf 17181728862) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646737) (lf 3547567) (lf 936830092662407188) (lf 1646737)) (node (lf 1433647) (lf 1026940568519524357) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1144050653250650164) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 1022401787740766228) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 3375473) (lf 1153025968949411872) (lf 14026940557)) (node (lf 93091568025198314593222676) (lf 139648580960308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134154513055892) (lf 9298077849736501100602) (lf 134154513055892) (lf 134154513055892)) (node (lf 1859763) (lf 891800693793931296) (lf 1859763) (lf 1859763))) (node (node (lf 12550660251) (lf 138549069316103) (lf 891809489551409200) (lf 12550660251)) (node (lf 34638576148527) (lf 1144050655398183032) (lf 34638576148527) (lf 34638576148527)) (node (lf 811075) (lf 9150548944137946316878) (lf 811075) (lf 811075)) (node (lf 14020088513050675347516) (lf 1130506872911527992) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414891845003001860) (lf 136347495350277) (lf 140750776631366) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 9298239972726016966702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 9298276032309361573990) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178773) (lf 792710506539778060) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 6493974567954688507918) (lf 1138823)) (node (lf 1035923583015338118) (lf 1135009369739460666) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1035930175722176564) (lf 1663051) (lf 1663051)) (node (lf 811083) (lf 720652912837263372) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3211601) (lf 1153025968278323222) (lf 13624369291)) (node (lf 131403519221903) (lf 1080990361923141637) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434513) (lf 1144026463994478646) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 738672808904917014) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 3219847) (lf 1153030367264423972) (lf 1220629)) (node (lf 94300641405253634983526424) (lf 1135009371282964538) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1108003719927611542) (lf 8855464078357723643962) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147447) (lf 882795693562429476) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684894349) (lf 1135002771930857479) (lf 7674728341350577111096) (lf 12684894349)) (node (lf 4094107681) (lf 1116988373153005614) (lf 4094107681) (lf 4094107681)) (node (lf 9003074085041039229092) (lf 8855419057754612645974) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9445881521099734106302) (lf 124807186939964) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1220741) (lf 3457327) (lf 1153024868229808142) (lf 1220741)) (node (lf 11879653541) (lf 1144026463994478597) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1080977167783411764) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 1022431474018287628) (lf 2056363) (lf 2056363))) (node (node (lf 96217938927759) (lf 3277149) (lf 828747000005984282) (lf 96217938927759)) (node (lf 7583703081) (lf 1144050653854679160) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 1026940568519524406) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107210014896) (lf 124804636803094) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7895918115861830975622) (lf 9060122629) (lf 6936804530807277813808) (lf 7895918115861830975622)) (node (lf 103916399583387) (lf 1135020366399242318) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 9150512914241415659596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164312) (lf 882796793074057254) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7010483411371519295630) (lf 119855827861556) (lf 7305766440476973973564) (lf 7010483411371519295630)) (node (lf 8338874188302428700867) (lf 9371864819434403758126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 9298276023513268551766) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195139) (lf 1044943972181237830) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204817) (lf 3440955) (lf 6789122476433113088020) (lf 204817)) (node (lf 12550758563) (lf 981902372551442437) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 1080989262411497524) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 846754801915494414) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 3178857) (lf 6936804522011184791584) (lf 2214731789)) (node (lf 12550824099) (lf 1144009973467955246) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 1135039055815114806) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 1044919782925426714) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 113260301500421) (lf 846773493277622320) (lf 10805780631)) (node (lf 8389107765) (lf 1080989265498603620) (lf 8389107765) (lf 8389107765)) (node (lf 1576329145188302934) (lf 8855473095452583051340) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 1153058410180968632) (lf 1022425978875985968) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3422871587) (lf 102263641554998) (lf 140750239760446) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 9150566940944269787182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 9150621013826612281444) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293449) (lf 1152999579327774732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7379454317793767374980) (lf 3260741) (lf 747680007824130070) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 1117012562409111557) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104501263) (lf 963872580610506806) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194343) (lf 747678908648046612) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3482023) (lf 140748226527264) (lf 1204243)) (node (lf 31339772698647) (lf 117658348077110) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 8855364999165921312826) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389599349) (lf 124805307891744) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627467) (lf 139648581034110) (lf 96763332198448) (lf 12550627467)) (node (lf 11732696719070832541742) (lf 918829986595897390) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1859779) (lf 8855419053356566134862) (lf 1859779) (lf 1859779)) (node (lf 141304224719037) (lf 101161714253880) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125355399856260) (lf 138547525812278) (lf 140750776680518) (lf 125355399856260)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 9372063014101892137072) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293461) (lf 828739303424589836) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p36439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217296bc923124a23e242ec3750cda1d8c101885ca22308d41179110a5ab19b43b1820306d22bcc1c08b89181e1c9442e52d3862e0c2c0a583aaa5a3487447b52c989b2146a960c7130ede4afe1b2878aa57b24cc3e588b7125e1f54490854f0eea1b3429d52258afa4892958c66d254b1d8c3c852258c5a4ac28b2c2bb0d3d3dbe7b78af2a05b4b043c84f6fa2ca16944e88f6f244a1dbc816825b253948c62bd87110cc2167a8b2c9d10b4a3dbc81692250ede08640f3929ca05b0e0410e4f6f8e4219b43b1828b040608e4966883d1712217695d879090831dbc94e483d8192096c1c082a68523096c153428b852231dc966828a8fa7156c2ae8c57189618ce0c4922e85170a2c63a86570c651a7694c892e8c67189c3189231047a08dc1458c7508f60a4463b92c30ec219a43c8892f0faa24841b0877688f71bf4382859f18c10a461458c75246208e403e80750cd2080c4e8868d0d021a3c3438c4118de2e246348649181e087c0148031019e0fdc1b88291184611ec2d6c38515e511ee3408c6f0d1e2e243468c41056640b48b2847f22d50a46394876104ae0b64148835b065d0a462ba885d10c21f2c3e7883b11ae23bc14885af08f61892237c7d310810a2e145846f258631da237c28b0e2e1b449188237047a4a9463086530ae619a4101868d0d021a3c3438c4118de2e24634824f05624b243198839107620f43ea87cb0f9a23dc47688d90d3a189423785ac8c671a04637868f171218cc95e83690f561e82145d231046e08f49528c610ca615cc11c866904064afc63b868d0d021a3c3438c4118de2e24634824f05624b247b785ab11aa235c46c87d50f961f3447b88ed107a1a74312847305154afe95f92af18de1d8c9188237047a4a9463086530cd20aec9668791125e24dc3ea87cf11ee20fc34d92bd0b8e2e241098c68a59b0dcc60752bf981e0dcc3b19231046e08f49528c610ae619a41018797126a24dc3e687cf11b220fc95f8b8904261a146348c6f259216aa95fd2bf13a209dc95e821f0cfe31ba95fd2cd18de4abc3408c770ec648c41078b89181e0dc41088c690e5219a4101824f257d4b3e1ce8304a55f1a0c620868118ee156c9578c56a59b48c41078b89181e0dc41088c690e5208dc11e92a518c215cc334820325924af42d5883d2597245c46c52bd8cd2080c94f529384ae0a22918c203252607849568c57257a2e2410a86910d0a1a3c6208c770ab648c2951d2a30b554b262e285c7254a3182918cc6f18d21c842ba86690f1e24d43e688d90b56171c630871524610c961928624a58f0f742d752bd84ee4af463b89d10d0e087295ed2ad18ae1d9410192c3257a156c62086890d0631a463782b306ea4b162ba86690c6a1e444978935126e1f543e687cf11ee236441f85af05120a3c1ec86170162124424d869ea5871c9460752bd84ee274495e8c6f0cfe0872960d295051122e631288b911fe23ba95fc797126e1f3c41f82af05114af69568c570eca19a41018c0f06fa1c943cb92bb926e1f3c41f929f849e4a7a95cc2d9065d4ade2708514a56b062457952318c62189c91852b384ca1a6a958c7150b3d4a96318862725494abe3418c410d0231dc31a86330aba312c2708544a55b18d431992ab89b615123c7c7630f1d48c62cf92310b454aa624d8698a527274494952a38ec64a8a953c7130f054a96388859ea54723643e689350f1d4a8612b929f85660a2294ec17706994a6e45a92999262248294bc8ff107d4a5641f88ff126d4a4e10b868b0435215e0348857252323d43ee528f876a0fda22dc043012e116c05741fb808208dc0fd528d8ff24a2e48f881282e313842a3416f82e2003c0b741118222043c37d5289882a122c26552878dde1be428a5285807e059403f527b8b6e105c93d45b98afa16e432141fb83c207ea941c055077610ac1fa527b80a649ea940c053047601fa93fc3890d1e0e3293ec42f0c8549ee10d803107f149e602a841700fd49de2be876b0e661bea93ac41d0ea61ad4305481d923e207200ec053003949ce11b805303c2086a938c29724dd007610d801d00fd49be02982390439220e48e8882a4db12fc03f526b83a615a2934c41d00fd499e931877d24cb24843ea885b120a0cbc31086dea4c7184430b86df065e242448b885ea4c3136c922c76d2489497e3488498a4bb24c442d525b8f9624ca92cc6f90a9948d62b987090ca648d292bc311074d49563b4878aa4a715ec2ce4347868e0d24374862f0f1549460f782ad04dd493e1568270a49b136c2a3524b8ec619e4213878f0daa14ea43ac7d310e949263bd8617065d491e3b684e1248b10d42a252438af60f542d152418e0e195c1b18776a47f1d8c91f52398ec648e43ea8921246621743e58933247f1e4c3ca86c90c1e1dda919c3310d9e48ca91ec9332477249442e52398ec6216c49783310dae1e4a91bc2d7065d48d60fa8590a4670ccc30b8776a463106c305522f89c21532916c7630cf6093c3c8922b8c4a24cc192c92511d90c8e1928079064548a637f86550eed489e16c8334a44b0b7c10d52238e060c6c3a15221855e19ec1ba83a50f22487e436921d926224ba90dc65724330d843bd52178e261e2a90ac54b0df20d2a909c4db0a9548462a584e709d200ca907c3bb07f91816039807905a1180e301807d0c09) (ReplayFast.packedGroup 6 0x31d490c8649215a2e2415990b70a9e14dc61982c906c2093c7b48f670c4a23ac3ea882d11ee2484137869b25ba1ddc0f785c508f542de3d8902d18de05a485b90ad8ede096c1c1868f0f4a1bbc1a6502da18a42b463b87b1205942de5c482b3013e0b248c1502d98de027c15d8af3216e40b2856d0ad0f1a44da856d0ad03964b6c63787b718ea153c61993098982159a983c0c909294c0e1ea8462a5b71e34862869325b61dc43dd50c5a15a072c3b2876f260631dc8628c750f6e485c63786450cda1e5415d892f0faa23dc34f93058936159a862c09f06c24bd48625303813e1ec43d592e118ea31bc5c482b3260542de12d833f059242da981c2c906c2457a980c6e90df213ca970c76f04b60e0c34783450dde1e92856c09f15e605dc0e990aca57f24c445a52198ede19a4335867118d22e2439983830f4944de04f92bf18ea44dc3b28c7725c222d43ea89210f2a183c90c52e18eca14fc29e861b25c14afe3b2809f0ede1eac3db8c7718de19b43ca89330f9622dc29f84251866199495f4795813e4b343ca52ff8ec61e5297ec76f25f71c4c3c352f78cf21e521a3c76f068d4ad634087a2a53b0ea492cc923124a21ba89cc7250f2544de3b0892f12661f543e58921116e14fc29e86150d9a1dd2894c4d90a3142be0898144a05b05dc14547d3981e0dcc8f2428b813e1dbc1c2834d0dde0b34607828b0d1e1a1c5c487d318d120fe38984f28fa7081c1b891388a3b137426f8032859b1dbc1c287a4813f027c130825f0c821dbc4e889cd059a315c0c19210859b0b3463b85591896156c620809f04b62e2415783750cf61d8c31d8637049a303c392883f20590b3604f825b04be18dc3b785ad171227443d287a30e66303c634821f040e1ec4157837122520b2616680750591027e28e809f18ee1dbc57983850f4a1bbc94e451d8a3a312c04f8c770ede18d43468c410aae315c5798189070a49641a647cf8b7a31a228ecaf3013e31dc39a876f070a1e9431a828b0d1e1a1c5c48c690a3a303c10383710f9d18ce3b786328f9f1be404f8c77070a1dbc0bb854d215e315c29991368a3b027c63b876f070a4a7204fcaf30ede1f3c04f929c841f083c15545178a3a1bb428b47cd8cf61d8c392837d0f21027e4e889cd05be0b843e6809f0866315c2ad8c408f9b1dbc3e68c410fa62bca3e6c6f9256a312c17082df13a227343e6803307da4a1a3e6c6f90f9e2bcc95a8c4b181e1bdc4e880c506e64bdc3e68b88a5ef0b7c348883d09320aac11c83f304354ad63b78559256a153462b47cfa5ea1f3a219c437086600ca95ac559256a315a97ac17715e54b663b18775258b1a74957c7630e4219cc3c847cd8e4a19ec3b1876f0f2224bc49a87d50f9a23dc46c92d9255e1a246378c690566081c96252d9907e4b6424b83d907e631a42d7c5750b5d4b6624d84b918de4b64159869e907f080c10392f718d11f3e579836907022e24607867b0e4a4bd462087630f2224dc3e7883f24c2315c2ac8c4b049e0abc1448203040e31a497cc57d0d124bde1f987370b854bd63b7855b0aba315c0b88c4aa5e71a743bd409f887210ec3b789d1139a027c01984e90a8d4bc63d4879ea5df0e0c3cf52ed847a08dc2cf42198afa160410c522ba4561e3a973c7d511d61892971c625051223b4492883a91771894490893111d51f463e888baa5b70d9463a52bf8e264afa96ac6550a9e156c3b192d30eea24843ea88b5125e492a969c55b084e19e43b186c90d9a1e3c3e1853aa577249445b43ef939a0fbc0f0823703f14a8e21d925a83170e04579409f813e062c92dc439006510b6218842d00651f0e92d88b687df080c1f787c3049a190412d8b890cda1d8c9518c3325aa0dd495d8794a5470ac4326866d0ec61dbc24e84210d3e23dc3ea88eb125e18943698af30fa61e3a3e1c3ef0cda4b4c61992d52222080c1f792d318664b5495192e30cda4b6c96187c2a5b724bc3ea88f70c9a15cc97347c3925e1f5447b83ef25a630cc96d8c5725c61dbc145820325aa4a8c321842d0862109c326866d0f864b9e63087150b3e171497447c38cda24cc3e588ed0c9a1d8c312824f171224d43e688d9125e1f54490876f040627444e692e718d2085401982e102f60d2c1a783650f8631d2975c64d125e1f5447b92e985761a6a973c5c70b554a8e33685710af615f46308c690e42171c95152e5a59624d2971cc3325aa193433687632222199463a892f0faa24841b092dca5c31b543c752db83064b6a96fc57f0b0200ca96ec6650cc631d43e18c60a5b74b4c619842f0ede484a96ac76f0ab6315c579842f0fa54b4e326866d0ede127415d869f11ee1f544978f6f189644442ad8c5715e613840c48546a2234b0c3c74f6f8e4615743c7488f9252217647f888e8f93126c24a43ef85760fba3e1c7050eed0fbe145876f18823dbc634857d10ba2e2412d92d90ec619b460783730e4a1e4449a87cd10a224bc3ea892111ee21b4191821525aa080c969869b0d3e171488892db0f860d141a486ef07de16ea3e1cb8904b6103c2e2876f188231a42be92d90d261d8c4e789cb069e0ea407380690fb61f7c3e187c91142239c2f1858301ce0d3c2528365087e31d4333847b0eed4b6e3b782e102f60d3296cc6450c96190c2158c3287df27444e683ef0066061c579485da586)) (q (ReplayFast.packedGroup 6 0x1b8c27947dd8fba048447a87fca59b14b4948c069252222ba953d2a70fb54b0e20681590a5a12b445692a7921e228290bc04f055547a690f83a4a243156c6bc44f98ed2485a278c4f10dce13e24e6c76d0a92151c31a92da877b0ef41da84ee925f0b8416f842c91d71dac34792ee914f1dac39986870f3d225e3b3837922711e463b492a687df0fbc04fc09f184518ae48b88a687df0fbc97e45878cde1274312889709010fbe3c88c750cca30cc21282530cc231842b9865d18de1d9c1f786450c56189c47585c718d2161c62592cd18ee1ccc3ce45878f2231d432e8c6f0cc2318447585c718d2171433283ef0c5618a431389cd205a1cdc63b85bd0b7607ec1f983f107d631041eb855b23d2161c89048eb8f2231d43328c33084a094c3308c610ae61974637876707de1914316862b0c4e4b0c625902d18ee19b431288eb126223dc34c869b09361274158892f18814b0e3c88c750cca30cc21282530cc231842b9865d18de1d9c1f786450c56189c9668c770f3a4b0c399886118d223fc33591d0a59b19b42ac872324554b0e129876707de18ac31387a306d2303c16c8353065d4b0643b8864a44f214c46dc8ff11b51e465798791126224841ad87670c8a4b0496e8c330a9e489c62b52b98ece0de495c48ef855e0a323c8c85b04a60d6c3b383ef0c56189c4778c770f460da43c848efa61e094c1ad885b0ece1e4619782d9181d0fbe322862d0c4e0fbc63b8763013e308c97a8c570f2231bc358865f0cba196c6198c7518c21094129854f25aa15cc9608c41125223fc47786250cf624be5c4930715e51e461f78c77013e308c3b186450f2224bc498892126221e44497893112424b0c6308573126e23fc47783ef18ee19b497a8c57013e308c3b18645084a094c31252c3a5ea315c04f8c230cc619846198c750a9e4b023c8c3ef18ee4b34336876325861e42988cc330cca4b741ad8c74a61f0de4607530d925e216c985c7630f221b5c19743ef87de4bf662b92f589b618b43158544a5e7497449052db8dda1e92913c62d0c5605e42a443ef87de308c91387ab18ea4b04490893110b60d541298c0f258f1d9c1b592b8a5831d9c322835b0ef5489e1f78c230ece19143d887ab18de31d41aa854f18664b741b3892912420aec12988ff126220cc42d827101462bcc0e981a902d2489c60752a387ba3f0a44ac9311129484e2ba92c6a4231c84339878ea26f18e437a854aa2230f742d451018dd20b7c27783cb0065432e2e3869a9fab1814476c245065520261b082af07511f5621584628fa7106c03f47cb885e484a3b9c76f03160d2c90a82df05c24a8a2d6c3650ede199490b4537923a202225fc1cd080a205c145d29100d1062e3b7864104be0984908409f831618dc97a809f18ee0a2c579409f813e062c33491110f16315c04f83ef24164bd486585351faa062c31b913718ea1d943b789330f96241c25f91d506961dcc16992c30dbd12fe49987cb11da24bc3ea89210f16315c04f83ef24164bd48658537226e31d42a78c331faa062c33486350c62189c3b2834f0cae1ddc31286fd0e0a093c6308b8907aa1a1434584630b46167425f82430c15062e880818b013e0fbc2d687d318ed44062d68c7717124404960489791da249444b52c187de027c1ba91e4a20316b463b8b890cf644dc63a878b18ae1d941f7809f06d24b041918c0f237644e423d892f18661f5447b81d30ad6440424d84c1074631bc324869ea58316b41c74859918e2162287c4cf0a1d16b61f7876f0b5a1e8a95ec76f07061e8a943c5b70c11496e3ea882ca49b197c35e52198cda1e3a89bc365226d47464778624a3071a043ce513787de4bf2862c68505451e2e0c1878aa05b1cd43ce4f698ec21c8c3c9454d8ede1be416f82e124b6153245ac76f116a151a491c76f030615242a38641116b1be41a643ef87de315c0c183ef0f16315a3e7c7cb12451e5624e869e8f171dbc926447b8eca109432a92bc87df11ec63b902d02d21d9404f876f0f1630cc212865907de4b0463a854f25aa4af462090c5069e1dec49091370faa19cc33d88b518d22e2429d825b0daa133c3c98c4b06d20fcc943834c87df1e2c61986590eca40b40b4847b18ee3da43b786270c5e460c3db83650cc231bc1a58c610cda0fbc15d86ef0f2a24bc3ea88f70d3617142e387cea30718b4313878b18661964212847b18ee1d9404f8c750a9e4b5495e8c41218a0d3c3bd87bb12421e5425c87d50ce6123c45a8c690a760fcc2678c4aa18b027c1b091d08f171d94816816908f631dc7b4878b0cca197c3dd4f69813e1dbc2bd857d0c761bdc6308c690696194c3908673069e0d943c78c75125e1c143ea89210eed1e2e23d8c77205a05a43b290c51ed21e2c63a91378cae0d8497987948f17027c3b787b706ca31bc3c582bb0dd2460c1a5825b05913da623d8c77218a40b40b487650ede14dc7b487b706ca31bc3c587950c9a1ba43888933069631843e5824d0ae623b43124f6998ea195c23d8c77218a1d944e889cd0f760d842608795125e1f544908f690eee0ab415787051712318434283d50d8211ac2fc85f7015a01fc0eb8566a18b1dbc33486790cf631045c4842b216f096c3214f698cae20b449087770dfa1c1463083d508d6168c05181ef04e911ee81681690eca027c3d887ab18de) (q (ReplayFast.packedGroup 6 0x1d8c89c48e381ea0b42199c7670665162e2b9858a8b5315d42d441f7807207da1e2c03b07890f1e01d83c6814f00d40534133809204ca098c0490261048e01b8122816b011c05a40b9808e02e205bc047016d02f602380bc8177011c05d420b8096082a106c04b041908260258208824b00dc09243c980760f22090c03702410f8602683e087c701341f143df809a0f7a1f2c04d07c91e4e3b187928b5715d42d5482f924a20ba466c92511991f8649887e091ab24c446a484d9262213200bc8f5002d21fe47a887e903f23d440f47e991ea1fa2464c8f511c91fc647a87f0914723d4451488991ea22223e0c90f0f81221e48788e290fb243c43e4827921e209a403c90f100d1fee48787fa90ef243c443485590ee2152425c877109520de43b88369123232444848f391fe4742474c8ff11f9233e48b8914908f245c42348c1922e233a435c86b11812206435888091cf21ac47448b390d622ca452c86b1149222e435888a918f231c4734829918e20a2410c8c710411efe48f87be90f7247c43d480b923e202a3dec91d0f79230e48e88c29047247441146df921a1b7a478c90b0dbd1f8648286de8c4b23cc31247df91e21892034c7e100d11f663ef80688faf1f6403447c58fae01a200bc7c5002d1f1e3e380168f831f0400b47bf8f7e005a45bc933124a22dc2a152f78ec64bda197c767065d0cc63b38330866b1d9c19a47758ec21dd23bec7610ef91dee3b0877aa4531d8491447978ec61e5a29fc7650a7d150e3b285428a771d9429d45418eca15022c6c5730b19163e2b9858e8b2315cc2c8538b80aa4e3a9b9c04f27154d0e2be9342a6db12c49b952fb8cbe4db295ac76b2569460e3b59182a57b1a3c95e502d8ed640b2976c76925f54aae2bd92eca51f0154947483d8d2220f2857c051215d3dbe33c8f6ea45f1db491741718eda05c293dc23d24f549d61249274842f014c10b421b80a6086a10fc053043d0fe602a83f887fb01541fe43f780aa0fda1fac05507e90fee02a83faa41f015490747a18ed61e823cfc76b0f3d1e8e3b587a28f3b1dac3ce47a58ed61e9210ec053043915263b685488a8f1db42a3434d8ede0d322a2c76d0a89152e3b6854a8f0f1db495545c38ed21e1a0f6c58103d90efe2bf83be819f013c06740d3809e034a2e0c57d0b8504fe028813e828301440a0414580a205120a1c0510285034602780d08197013c06540cd809e0332057c03d015d04f6028813c8b3f15ec2cf45a18af616822dfc57d0b8116f62be85be8b7715f42de41f98afa16ea020c04103f10806020820083fb01040fe41ff808207fa1ebc04307ad0d163b7834486931dbc1a4434b8ede0d2a920c7612481168e2bd85a28f131da43c447858ed21e123c1c7690f0512260278488a70f1d849c3537f8ec24dfa3e5c76d0f954dbe020936e8b3b196c2ce51378eda44da10cc05304313fbe13482651fdd1ef63de8016a737032c04d809d0c854e6615d82af17ed138e27184e500654e5e31d863901424b7a9cad127227e0bfc84250f1a1e2465c1d19162a72706ac0d38093015d4e4633985aa891303c4244938aa71f121c1dd83f6a71b1b943758754a71702740665389809e014c15253878eca1d9c68c5385967e15745a653838e1a17d43aa53818ca607d4137537f8eca1d8c6ed537d80aa145a9bdc5730aea37829bcc7210e4636d29bbc73126eb1c3c3ac475f8e1e13d23aec75d0dc21d7a9b9c683085612529b8c70f09b61bea9b7c06f004607f29b6c68309621b0a9aac70f0ea92196432887726a94dae90e88caa53315d433b8729040e16aa92dc7612531216e92d885aa6d31c1432787778ec21dda9afc57d26bd4d9e424883391fe20ca743c03f00823a1c78d82eb1ee94d9634184b9092d487e90f83a6a6c714dc0b5536184ae4b1a3bcc7610ef148de12b9236a6bf17ac3979342a61b1a0c25c86c28a7b133c2ac853ca5331ddc94c930c913723fc44d535d8ab21e3a9adc92d10ea0e92962c761258a1dda9a9c1f526a54d6616b82f0a6af0b8c37d512f862244ba9aac93b255d4d4e32985730e120d7416a83110b1a4d4617888d191a223fc424534f807e010c278534d84a60d4c963534b919e245c418533d855e4cf29a4c2d506220c129a3d29710c120e64988838a68b07d478d4f4b84463d2a9a1c67f0b794d0692e886ca67f1a0c25c86bca67b093c14448d98e621d522cec57b0b39226646c89171131167638685f50b394cee47f88d08fd7011c48e87eb016d4ce633985a88fb7243c3ed8068a54f4a9c0345337919e245c49353358106011c05b93338fd62474998c81103994cbe0b0807ea65b22a4401c91d10054bf60b392fc920f249448386dea65711dc2848a428fbb1f740345121839a4484403532991561fe648f87f8a64f1024296528b820204ca3f2d28b0fc94c96264807ea6234c4469b837517694c461b79310a6470dac67353218e421ca4673531f85ae0b64608531d860e24d4428c91710a14c6e3848909922e242436f4845924a2112456c90f11594c66023808b039a02d44089317923a1faa98ac8ad2243243c40a4da3a62a44846d153158ab215746c1456d82ce15b2989c36f06e6322a988c36d17fd227e44f930f923e1f9297ec0f900fd4bd607d807ea5df0d7c1aa8c1ca5bb15642ad8d70a5b748ec42746e38de2) (ReplayFast.packedGroup 6 0x13d2466c8cd11f152e6a5c8934aa871754aa0c58d2a7f54ec3a0553d8baa162aa9dc8cd122554e690e92a4aa6f23a434d55358dda1d6aa99d21d0f1d54c638383590eed54be968878eaa5b060c3e5552b8c0252ae9a7807ea92700b4013813729554a0e1fc83f52506524aa94c1412a4f045c08a86faaa3b1a2c1515459aa3a1f12235c60728b21832232c46b0c5a1192a92c2df04be0d2aa91c5a70415548601480aeaa3f20540e6488b8012029a193c16104760c9a1f2c5a704160f94415c88b1055547640181308b27164c22e83d6aa37037c01a804902021f7224bc3b1078912462488496aa331a1c3d254eb86ea0db41b88c8c903753ac40d548780f2521aa8bd505024154561678245048e1d72a89c4db2a2305e42a3550f8fce029aa86c41707f5542e37086ed09e5542634783870f45541e313863508cd54164408800aa07055446255018b8e36caa7fd25d29fb21b41d354fb81161faaa7cc4070fb553de03e82cea4af495c92c94f58c921c1c1af877688b311642308642a9e7017c030873d063d539e0a481010242539c05b54f1891a033aa77c02b015d53b62998b00a9d7208c10554e981d652faa73c7fb0fdd046608c86faa9cb040409054e38202243aa70c243005a04442cbc59703f9537e2cc860ca917522c09048c5820604823f8c7f11189536617594d8921f243c40294dd8ff20482a6dc00f014d5366032806703ee0494a6bc8210ffd535617f81db0419534e04180b729a61fb2406c10702da04cc403880ca9a74c3c05354d1812203ac066530ba43a497498554cf90de21b491d921d261553363b394cb11e6218449b930aa9971b4c36d94c9a54a531e91e832ea98b10cca4954c385aa0c4417847d380861f4aa60c353184952fe04880aea97b0e2c064838ca977138428c54b9919e1d02a5bc60f254952d638f871d197552ce3f08910a9634cdc2c554af8dae0cba254c08b016d128e251806309513f1e2068fc6894f088c25354ad86c20d4c69954ab89c61462a54c721255e4b9448654a784ae0a32a52c07b065149262099248a9471c8495793cd2943233c49a549f853603bc163549da3be46cc1cb9180a937184448454998cae1deaa4bc69d0ef552560af8142a9271a243215491908e0bcaa27c2d5289d523e117828aa91b0e0c12d88eb0dde0d32a45c7e90ff9522616b83510661521e03982cea90b096c1a65483851651faa40c7190f2551fe457852aa8fb19543bd547b822604faa3cc31128ef0b5418354758c6e0d32a39c6890e6e0fcc0fc547183ea1c242c6546f85aa2422a36c359122951ae38d8908a8d307d417854678e5a1d52a32c68f07061e9292bc35f24ad518e18c8742a8c310cc321545f8eea1a743c95415895e10ac3449414a8131c34a04545d8c3e14eaa28c7070cae5142a2dc7290e3e37c2a2cc72f0b81515e33d8beea8830b64a2053c38caa4f0aa2ac2070511514e9729298a44f1ca41039299244e0c12a28c3630ef9513e2ba87291211492e33e924aa89b09841a4544b8b8a16eaa24c8cf0e85511e3f08920a88b1f6c3f75443a5364e42a20c2d5184150fe16c8330a87b212c36f543b84760872a1cc5c50b3d50de30c878ea86b13cc27894338e2a0f5aa18c2af074950be26c84f2a85b0f2c277542b82be04f2a14c1830ee5509e1a98253066550963488642a54f233c42f44a7a54e129aa11c31b05e550863e889390f254f6609593d8a83f193c3828774a83b0d941a340d38136034aa0dc25f2833098428e54178e6e0fcc26c8514a8131cbca04541587e6123aa09c42f0f0d4a2e2f3928aa8231ccc343879ca81f195c1b08776a81b063c279540ba43a14ec30d878ea813179c9fd5407a356142484953fb83f216fc313868b25564fec10b540589b613baa01c69d0eed500634581f8a7ff079402053fd8cce190a9fdc1e10b3d4fe61da83f4a7ef1ddc9798330a7eb1a1c39985c103f208f430653f383b215ba9f8c4d909dd4fbe26c86faa7db08f410b53eb82ca0c829f4c3d709dd4f9e95d853aa7cb0f144408068a7c70d941c653e191aa24421e8c66307a2494a9efc90712654f7612d82aaa7b7026406553d9821604f29ebc7cf12254f5608993d382c204f29e8c70b27354f3e1248606a79b1c042e48740a797091419053c984b60d129e3c09901a54a2e331928aa78b18d42a253c3a5361df29e0c4db277f0f5427753bd86ca0e229ddc8030f894ee61ea84d90e2a13ba9dbc4af276b10ac981c66326054ece04c80cca7631cb43ce53af885e15129d6c68f20594eae32a8774a53f198c94f53a98cca1e429d3c6610f214e9637f93a38caa153c9c8929b0ee94e8607880d0a73f1a34816539d8cca1e229cdc6650f054e46267854f271f109429d5371847e080299cc2470c0d4bf6213853aa5e3044c09e52c3884a14fa94fc71525170f5492952678d1a1e72931c0ef01a1492e12788f2892318d42485249876a0fe291bc32511ad48ce3de87c4a2030b8488045878842161a910c76124cd486e3b09248a42b013c9cd46138c26498a8e8c761246544e63b19220a223039c96149318e4e4442492c76f2429247e2ad924a923b15d49c849178eda4dc248ac767246d243e024928a921b15d499c490b848a4bf229ec7630a7924163b0921a91ff058419048fd8ce24a7a107c259041d23d63b592f091cb)))) (q (q (ReplayFast.packedGroup 6 0x82c1068277272a434c06c80e72056456424695e6a72b057c0b39394a9c30ffc8329641297e009c05754bf89ea03fc06a80f7297e4562a49c0ff02422004459964109ea008422f9159297e103406a80e70a4e1f4c869815f210a1fc6283915e8b2b456c07f906502422004459873907fe00bc2ca9155083614b42948405081a13ec8ab91592c72117c2f383d68b2b419407f8121100222cc39c932687ff59241ff874d22c50ffe83296411fe659248ad815507fe03fc09087fd0dc213d4017964b2c9a1fc43ee94bf2bee10148ac915522ae16541fa860d09620f5a3f8d62122b6055406f80e301ae434c8ac902b02be524c3f8915687ff13d407f83ff083a53843ee564d89f603fc832964922b6055409087f71006592cb10813702664212b25c0ff02aa04843fe964109ea00bc06a94bf2bee45648aa85950c1a13141eb47f18fe24212a49c021003600bc246949307e959260138021003600b428e84f2878710fc1ff858307860f5c8aa56478e720c8ab22c15522b559060169640ac8701343ee5641809a012c8ab963b224d58fe073815101fe4a32b1ec8130399538607191588fe303fc3fb88032c0513d63f8913f046a45841169107044e449c110802d1eaa3d6427a963d29c113d6010801b005a009c28e87f1227e08d48b0822d220e088427a47f184420c843f8816520c91fc6110832102ce434c3f8915a89eb07f42cb84f4a9bb14aca6e88aaac7b16d410d45138a26149a442c3e3110a0f1ab1dc5b7043556c6ad881ccac73105c1fc5637888e4572b1ac21b224d1fc60aa80ff00c24a322b0c0dd08f214cc05b87f10ac158ce0d6813cac63457429388ab261e1fe4b1890652c020484859800f03223fcc071844d014d58c60cd818f1fe642cc071844d2c5f0214053562d8e6a5832890c14b224204cab15c24900fd58a611d8320a8f706b4a3d56278106035c05b562589b6151a4bfc97f12f601fab11c68d0f4553e602694f8ac43006c010807eac3f079417140198032007c03f561d889e029ab0dc3b707ad5866398872f07f1585e1da924907ea231634485ba812f05444624095812a025c32156158b320f5ab09c479016d56b611b95acac2311dc05b560f84fa02d23eec0370fb952fe01b8155081a1f72230c461297d100620083b107be0f14442c87b1109583634687a4ac170d441b68914ac131bfc3bb530b86de094c98556078e4a0dcc18891e925494cfe32d933e852b0a5414f8642ac0b1fdc09056038a1204ca13ac10305d6048a136c26d0c2e09d2a6fc41b29bd4c560e693150a4d523e01c814f00921044a4741318296041c8908130ac03040caffc155265304849948526abfb00ac06755fb8446076c0fb55f98292538a946c1cd251a0482934c0fd24d157de01d8409051557d604580b4abe7026496f55f180a2044c96f81750279399e06c8e66abdf05240808130abd315ec2be8c5d18c2172c62f4f4babd23d2c79655ed8ffa0482af5c0eb0122032aa80c57b0afa36e4a808daaabb7576c63455e9845e08a478755e78122033aaf2d5730d35578e35c93ceabc323cc4308334abbf01d4039832aabbb01ec03e832a9b4f15ec2be8da71b6617546d8532d82664cb429355db8b8e31baaecc0d705151f963f281ccabaf15ec2c08fbcabab497442155d3829604caae8c04d00923ae2ae7c6eb0dea1462ae6cfd91fa61cf47c555cb8af61604ae4c24303f9571e46387d8ab8b10641eb55bf807e56faae1c93324760cc27e5c8230f893ef612081fc9d833ef47e585091d8157061248320ab7f043404992deab7b15ec2be807b00f2181aaddc7a9230556e61ee8fc0ab6f1c4492a4181830205f401955b58cda1c649525287882e4a1a948d2910a4d222644488aeab6707a41715287847a4a1a289c87f115d144628885130df556c640987f9024556be80882eb207956b60f08040970b1c1c3828b84ab570b7c12f8344a7db17049f681f8aa7b168c1219252a2331c04a9e5005a00a4464133915eab5303b49ed46ab8d661aac32155a780a2013c0e4454d8df21532ad2c4cf0a8551261b988e50632512449a55a38e4a4a92a99d533122108061208200ab43150c3e889391edd4f0e9c8854f2785567ea01878e8d8f07d4a1e46c58d8e189c362559d8cbe130435e49318aea24c2acdc15f027d566694d8540ab2f503c96b92e8ab2b1dd49eb873eab270b5439587e0ab230f6424d848eab1f05840a1558da7ae1d0aac5c8d51241562649488e90d3115362a5843b0a99561e1f987370a294d76391935cab0b1f3c3bb46338c660624320834cab07175439f558185ce1632abfc3c10b1555f6960893b2549490e38a9242aa83194c18d81f52a8155ee1b992a4aaf3171c33592e8aaef4a9430e832eaaeb1d04ab9c8cf11f555c615d826ea6b30c6c9ac556f8e6e07e2974c64d25d155b62f2867f0d7955ae340902caad34b9c416556791e623c2ab2d4a12549558e18d82d7120e55864898740a87b530c16a943caabf090c100555d85aa1f82aadc41b07ad476e1ee91daaab319b41b794ccaaaf0dbc12994c8aaab179c3ad555387ba3dbc2ae9551926e226c240554f86320dac9a69341a6820e92aa6c2bb0749552e129832eaa930f542ce55478f561e4210bc1e1042d55161248328a8331be4a92941906951f5625787d4aa6f54dc49b44f58b32) (ReplayFast.packedGroup 6 0x585e2099616ac07053cb01566382a20482a69c0d729a5548e1149522a79b1c6c9e654678f5e519ab30c0f52c8156de20b95b6a64f090c9934593883a164a2d8c4170b61166e20c859a8b2f090c2cb446181d61182a6fc24329bd585620d9614ac7708f4b1d51198c8e4462498c675126155b632d956cacbf08fc0fe528b8e1a4a2a9e0c71527812476390891c921b1c8448648f58d0223d29e8c7b527a159763db82a8842f08dc10b55e781d6579aa8cc7332a31596e33284f8a7f3104c9fc538b882a4e2a947c413251d55f634880c905554ae61bc957d257159661298379065d595e1a882b32c9d59561af82b326b653d2b29d4032b45594618c8740a6b31c0c9ac564f86da4d04b0547ad8e5a1eb2b26c1d1039e01fab25d25d065d14fe2ad853eac931f0c3cb56458c1e185ca6456438d1616f2a77d4ef07ad590611f82d08a5308fc0204525883a1ae4123860c80cb14940328528ac7f103407487c4ac731c542d056378cca4952900c351240113b646488ae89d713ac27686faac6b06e4b1a869127b558d60dc93b29113222429356318a0611d41ef56198092053c3ed56058e1a167aadbc5b707ed559e34186c12a9f18b424a53278b3207f243ec23502b61f6a1e2c15b264d003601d887d0fb600341e254f381de4f6aa72c6370c821262a70c2eb0249537698783c8a97f09f4afa54938d26132a9cac0f1019d49a61239268a6531c541e142cb81fa091c35c82ca8b6316c424583f68fe303dc3f8459b88ba166c1eb52f5812a02ba943c03103f9490e341842b0cbe190a900c2d72c1647d6aea82f2a2b31954212854f08a1455e0af92f4a2ab144c1e247ad8f5a460a859c35f06364da49eb93cca0cb0d4caa7505582fe05ec96f502b852a03bc90a4f598576503c462d2d70d3d21fe37386ed0eb121662bf857d0dea1bac28a87e9882a0fda368cb4f1682155c5ad42a98cba1e42150c2a90c6e0a82312c6710519162636986d10c49141633095b689fb18bc92a44f592764bfa1ffc7072b3d0ece96f870f076a1bec16f8032876313842a242858c9254c2125c6ff2b3d048e82a920108ee47d208dc67f03f1015e0fa910680370524a724015a2b6006c3f4949300ae00541ff83b1210a042c83284f501fe04843ee8801009622cc893852d047608f489f873d22c1015e00a87e909f60ec4842807900ae456407380dd21a640ac0d9814280af00bc00a807d0fd213ec1fa83b1210a457c27e850507f216941ff810b20ca13d407f802d091a40ac02b91610236090489f81210e7a1ff446481ff0b06178a08dc7e9005e0ec4842915f0a0a13f402b916101b2434c08990b30116005403e84fb07ea11b41ff810b20ca01e407f9107023608ec89f814305d606d409191530fee1ffc98b8859017a0dc4a79411b802a01f401787e909f6092c43f811a80af00bc1d89085022642cc0458057002a01f43f484fb07f216941fa846d07fe042c832803709ea03fc7ab8f531eaa3d6411e8243049216cc8939107227e549c0ed82eb0dfa048c46287f70ffa455498b88230f7a207c05e820d076657ec142828105f21624ab3490fa61e58ba3f4d15b00360ffc1d890850216419407f93288787196c2cf401b80364584208915a803700bc1d890850036456403183ff0216419408990b3002a01d407f8027047a090c1249127220e44fc175915b02461ff43f4881f2bf60f0cb1784091fe61fc48aa48c5802a01d401380dd01ae45647f987f188be02ba1ffc3b1210a042c1ff43e5819a032c236827707c90ec61d8915a82370fd446283f88233046c08c43b18fe20ec243fd61906451f9622683c981060f222cac66324850f2606b80a687630ec40a7915a87630ec40949064876303fc48741378fca029a00ac129002904d60459610803710348ad401589ea03fc010801b20ca00548b083ff22b610449ca8137026a057c1d8915901f601fc20a964322ad0ec69ca813502be04dc00a916122b610441ff906509ea03fc010801b0fba04840268047001a1ff48ab902b10fe03b403f841322aa58dc1e24135a0ca434c09a963f22b104d69ca8113034641949ca8137002a45848ad841107fe13d407f80270042006c07b87dd009a011c8ab902b082a123403f8135019904de09b915701aa4e5400a916122b610441ff906501fe008400d83b100fe058489f873d0b2a53721d8c13722ae00548ad83ff076216541e443b1826e455c00a916122b610441ff906501fe00b420c91550762581444194bf250e0f8aa5fd15b026e524e8ab85958a06457a1e4d16122b610448ac80e72c62434a09bc0d5272a009c1e481370276588420a83e722b203342ca43c987fe419407f812101aa4e5400a916122b610441ff80210036200445983c922aa104c03f8161227e4c9e39e852c8793419401783c921a658fc06c91592056128e20a848d07e90f2640088b30ffa21fc451939501aa00548b0915b08220ffc0af9621082a456407180dd1fe640ac9939637036653441e4846d0baa128a9cac01522c2456c1ff906501fe42143f88121100222cc2088526a50f16942d396348b2b037481544978516205c0e643ffac8a419200ad0652c8a456c2ca83ff2c82419427a80ff003604843fb87fd104621fca5f94e1087e524c8aa84092bee125c1e483c522ae160c00a841724f24a1c30491270b4a)) (q (ReplayFast.packedGroup 6 0x5e4abcfc3872a315e661599798af3b233ca31579b8636595abccc6710d3d5e5e1ae9542af2b1cd428a57938d1e0e1c3d254638e3e518abc8c4c10cbe5e3e2178466ae53195ca0782af049e5ca4494546b8aea51aa928d2510b3d56c606c95b0af1b005c3fe578b909624b2a18c371286122863fd88a0af1308cc24b5787863259441d292658b8a0ab4360461386aa1d841b582d90e56184c9328776af0b4974bbf578383121f2abc0c4af0acd5dfe31086db065d52ee39894baaeef103cbbb577da1b2452abbdc40f092d5de6664837117c55dde071889f913e029aa9ac6e72a695dd620787daaee717141e09252aee3103c25256df895e5b7abb7c25b2edb0e041a4576b86225d1abb4c72f03f15d9e1c0969eaecb055c24b57638096011c14757618dd21bbc3ad575fa5e6503abaec42111e5215e33e88f2863f215c18f54458952055ca22575b86220bca7fec05300aa17020efc1df1ffa58fab78c66b2de15d6618e8136aeaf202c0b55755855e2b62ba9c2af170d45a61578bdca1b343648b4575182d2150244fc89f094916ae33585cb0e3616aaba3d40f24b25d1a7e5d3d729e90b6e183830b05b6012c7e5820aae9f060c0b84137810a037c09b574d872e0e8c87955b182060544ad8574b8b961c6c3a05749974e2ea4a398baeae8f0d84aa65445881e5112ba2c66f0d355c762ba971cae8720a43e35741886a15229abc02f00624d5ab9fc25d04b200ca86cc39921b10cce1b6825706655cf61e080a308c95ceea698270ae731b5c3a057378ca6162ab9ad34d254e5942a1fc36b287d5cce2ba867511e55cc60e98566879b00c41e685a2a6b3094c1a8826f26ce4d62b0bd6170b7d469e34884352d1609648d3572f8a82188c199572d8cde5c927fec82304113fee7fe84471ff55cae7ff914b236e03d4b605729906609c2aa1c64d03ea1754aa1858d0dae4d42b93c6470baa1a62b92c49d0d315c8e0bc87caa6830d4c9a0954aae43155c6df571f8cd6172cb53571d8e4e2422b8dc12d0a3d579632385d52bca59c2b8cd29711d20a2434d944b8406512a4e6c17913995c5e12b82b326820cbab8ac6870e6616eab89c68d2ddb10acb76571185764192a7fd4ff287d5c3e10185baae1b125420f88f2888b111434f570b919e5942b84c64b0c8e356ab83c4af2e0b10ac2335703805e0632b80c353163d46b68d684491ffd5bfe31686c0a4fb197c93e546f8e3e51bab7ec73726855bee03c8073058d5be607a80aeadef196447956f5848a0b1a1dbc3b708791e563378794ade70c64b55c2072d555bc62e5869aad4b5a9463a831119c55a9618c96a4addf42c48a6853322955bb62578494add7096c1a456e98a8e152437c86410695379e6fe8de70b9237cab73c5d51bed52161c19484adcb1cc428c55438c8e550a870d18d22820e8487056e3909a2442b70c6470baa4464466869aadbf10ac98347d58cca1f52b6ec41b0c1913f627e834aadb719c434d56d9908a0bcab6bc5e72dab1cbc2dd56d396ee0c6c57b56d18b8a07bc2cf56cfad7631dc1888ce4ad9b339c1b88bfe87e301541f88032ad970aec02bc35d00ad5b260bb90acad8f171c6fd56c58c8e171cabc88cd28e15b0e46a88f6a2f30a8c1508691276540ce819847f22f15b0612382d0ad0f0aec1578bf8a34f5a1c2a2508ba362422c28691a6ad7f172c6f156bd8d1608540f6955f0b755aee18d831918255ae6028804f038d5ade07e82d0ad6b062445ac8b50c821522b59cd971baa5ac62ab8dbcad5f577c06752aba556086ab56d53d0c16494a8adc1770691435e8ad839521ad5aae38d866b0b9616ac9f08740ad53193413856a7a5d255ccb2856a586363042b51c2ab2d4303bc168569f819207122d1c5a32a7a0102983c691260d5a761b995a2ad37096c1c0834ca7cf4d74267855927ce24cab4cd2e92d2f4b9c47b5695860a0a2494b8852a5674cec47492b30b1903060608490827f042c09f56938e4a487492e92a50c3a4b1ab48c64f0e0a1632b47c5d52ca15a3638c86ff10de21b43e7921d296e1ddab45d6890302151c2a484e9087600cab44c4e708721512b28c71f2ca15a1e37a8642a4db130c93656858c8e175499d88e92232111c34c56838d061252b40c5d52cf352e4ada55e18ece5782a9bc66d0c8e56d42ea9536abab0d440fa954b2baa4d6242dc3510c8e59e442d954aacff19b41ae82bb2c0d59f61ae82af049e4e02b3dc7af0e5a1e7ab3cc1f504a655c2b3bc3550eee248492e836f0e4a4b1c30e9402aceb500cb25c9210c3a592ab39c41707e9432e15990caace31c242ea9666a75f13849d755698562093cab48270aaeb55d434d566f8ca61c242ea96672a7651c2b36c363049e0ac492093812cd720dc4965403a8064a92992c4c7264959a6a9892f328d9552e16b83572a95599e189871f0e8154ae2ff952aa98b15f4a6251018df24402b29c6492ca545562049154a62b056498a54498e325122946c1512519550638495408b0f192c2c352b98e4a4ae2b27c3512c9d21f6208887c9eb319247ac530b86a64c2a890c10722411586045856084971c64125566582960732a8dc14b2a35554e33c9552a9971864a65565985b25962ad1c66d2b4558c62029630878b10441e254e182a653828abc05122ad09d60a98274826b037409a561181ba5842b09c0dd2c25) (q (ReplayFast.packedGroup 6 0x4194064885f055a607c1524451b146225cc318a552cba532428283792b6a4abc27c850b0ab218b4389965b0e3e4a9430d860f30520b646d88d5f17de37745b384d9269a0d4c380930709de2184a65849b0782217429884508a170c64c30837931464abc44b95b50e3e0b646e48dc50e024d341a9973510be532c2e2885128e60c1c2858d9eb0e31044996586394aa5324282986106f21c7cc5192a50cf2225cada965d1afe36142ac870106a65cd42e29862b0c32954a6487870c5a13e2bf0c20330d92956c388a5530c21c7cc5197e1097261ccb989892b0e7628c1bc871f254a19a4c1495b5269a217c428987316b161861bc98a32b6a61846e9585388224a4252ad26130e2628c1bc871f254a19e433492af0f1a0cb4c298d9114b22954b1290652d1605e41568259042a0e3415158a790a25f12bf0d87106f21c7cc5192a50cf20b64bf0885118860d44be258a5a66e1dd2c51c93324764d32c50c65d0f6e1e22c4fc35105e161c61aa9870b13b0ed41eb589b8cda1a62b9fc67f2e7d55fe36084630b8a55faa5bc91312221f3c90e94b6b1331c549df54618d065182996c14f2659625e025804906195dce34c977308a562560f09326aebb1954bae586186f21c7c44b92af30c215646f994171b75624e1bc8897255e61742ac8b4d167e505c5b55891b066217ab33c7032ccd623e3b382530c9a23cac46d11931170f0427755838e02560a959c7012565622625c856ab10f05a40e057c9b0ba156cbe458858e0219442c6586d8d2261b2c41c3192339620620887daa99353241968366b0e71c7c16c8be11ba60c6483280c909720c141568495040661cabf0c3790e3e0b649528897255e19e46d183191b221364bf0587f86320c1ac3ed2a5255e19e46c8587ba58224ec43187d1099e15643cb98798c36150ac3bc5190e6e4a3ac3ac68505495e36bc6801ab0e7190415258718e3e1bfcbe9585f8b9624c2a64c34f2cb24b0449d889704a64ae4339866d2cba5324381987130bd206e0ed881b03ed61c6633926118aa1564a0b8c48b0bf0d3cb2c92c112765974a64870306f21c7cc2f586f89b260fac36c0c9054961ae32e87b7261953261a7837905b21c7cbe288472996133438994c9062661a6c3382f2a9930de416c965d06320d3cb49886d074a0e9c072871f2f8a214418288cf28c60c1c0a794cb0a020124b288229082253242939291116200144e288292e96082ac33c11f09e5619625c9741032615aac31c31906f20b6438f97c510a20c1410194c92e22094c95c86730cf236346ba985517896186ada92a50cf23652c2fd5b5254a19e461f585d8cf2156c3cb585b8cf215743cb585981ca4482c29c67b30a55f4e16c83792fa5615e31686350d7d615639b868b0b75614e33c8bc8b0a31304362584f8cfe16f2c0fc203303d61369fc85bc87d717b439b867f07d607e2c25c4c10ad55f8639b97e0b09319b433c8b3aaf470f64bd1869eb08f05d406181c4b08b02ac0ba81a8b0874c1434c5841815610c4233583f8e6e1462c1ec5cb121960ee0ae8140a8ef0c4ca3b58398d0a1af2c1bd645280555be345956eb04b60943c158018cfe6002c1ac2030609512ea258304aca719b4b29570f8d0e1cccb8752b38baa4acac19c84705e160c63248774ad5b118c20e96acb05f0914942582d8ae6511ca0f582ba922249ac14c37d2f9d609ec0195b4b04b1b9c2a248f58dc223d2c11c25325716086103885f303f2144182581d8b961c7c96588cf0b560bec3a0545d924e248448492bf28b9606ea938144b03305840a058018cb66002c0bc3652dd1605612d915b86ca456ac09c76704a65bde21096f6b023081c2d5463383121534319580f8b9616a2c06c71924311f0e3e1935cb01719b49ae58098afa180c7ec534ba6964e02a64c37b0cf6095ca6442e58b1a0b943a0580781620aaac02d25d1195600e499923b2a9512de25b807eb003179435f4857884e215abffc0c9038d54e633d9538affb196c92954b7a96e1dd2abbd21d24ba55dabfdc6730b5d59d616b96452cea54c2bfcc64711e552fe06d94beafef23a447857f582f205c291cc36f247143e61d090f887630ec431a902cafe74c2c41657f18cba1ea43c157ef83de0bc2bf6c6792f7d5fae18d87192f955f9e32c97e6afd348ecbbf8324a8ab093c1579454add3060cb7457e78cf21084a6657e5a4b25eb2bf1c2af20c904fe0ae813eafc30c1c0968518afbf0fcc39b868927d95f761ba97ceafb70d3437787a4afb324ac9d552e38aea19dc10392e2afaf1794a3957d58d0612c436054cb8ec6532abe9d6452ced5f463269164af631d9c91d97b0a8431564a10853caf9f19ec95244e7a26e139c2a557cd8cda1924a0157cb86ba44e2be4c7c325f95f1e97285aeaf8b217cbe254cba9961b7c48492c12f8b24d4abb54cb8c42532abe1c4c525015f0606180a0a16f1a1485b57bf8cae0d84a0157bd84720b1abddc76b0d1e42dabdcc2bb268153de03b94f6af6f0c6cb2a57b58306062abd9c0ad058d0cfe19f8642af635dfc483573f8bca1b02274c7350599139e27384e92e7e190abd7c65f09625c12bd6c36128615eae1c3960ca54f50fc9539462af530dacaea57a7af4e518abcbc31b2f2d5e9eaae8910a7930e0c9e4555d8e3e5572bd2c68703f15b6e15996daaf47126c24857a18e6a) (ReplayFast.packedGroup 6 0x2bda2e9c52302b2053c627974f18b6153c872908d03a604f2052d06b014a05542e957ef8dfe503a2e9d50b082217144ed89d7024a1ff414585db0ba6319463687152687196c2cf95ad268541ae83591a38a9e1e2c62d4449888e31e437f97e3186e276c4eb810f184e1ce4191831908924004a0780a5124e233cb2894630822468c8368155024a1ff4145822f0452444cad69132a34704a48dc854f089e316c8d184db2e9e54449308c4f028a4fe4a03572b93ba27642a7942918b5112622397e30e720c8c18c8448ab630e6c8ce444998f253a41b0903d232e067c0cc81a121d2430cad8906c888f5f8c61b810f184e1ce4191831906ca13e428286450cba319463987012d1e175415d8919267623a488c86a3088e1124b9557e3821e309c2d697e318f21bfc156940f055e0aec4938b8d18e6233c34296510b8a5ed2bf1cc79021e309c39c832306325fbc3dd97e302fe10c40558af72f820b248a857c184b65f02bf7c10f184e197c26098412fc71bfc4ee89d90632503c49688752f5a2e348808af72fb305dcb4d57b58cbe130436057a984720aaabc6c3d508c95db61ae86c6aebf10ac258c4b108c55cfebda8924901f005c407816aae6b096c0bb976c925f197cb4d86f7125e42daa28d45106c607d4c198926a49b12c4341924ca84b096ca12570983de09b2ae9c7d12fb14bf6267855725f94eee1e0811f09ed000e99680032521494632d98010bca4942953c65f315d043e6af810ea28304043ee410f86320dac196810f0716114439c91412cba1144bf18bfea2830b24b4383232281043e0878d5f8dfe1b7a45fc3552ff51b7ebaf934c821f22fc228810f0e06597463c44d3884a23ca087c73906460c6445f8451021e4a9c6e18ac1158631e49dd8def0e2a196c36f84cf09a2134c6ed8d5f24c2574a6afc35106320dac16c871f1abd574e6e184cf1bb6133428084ff09e613bc09493f92a22051484446df86a21ce4191831905b21d9c196871f0dbe0d9c7b953bb88a24a9cbd48c78a54f597445f4d5fa8c64a9c48989112476211442692c705e64d24183808f03ba5e3245fd73f117e1dc419687390f76114418c835506463e2437f82d90ece1c7c1b59809233a0e34b8486490eee4fdc493892d10a2233c48488751abe0c1cb288109074e0e94280814f0bba177cae982c114e64eeab84c6ff08a2544c6de8dd5231f133c30946df8e061b7c483884b1226607a45fc451117e1c0cb8448bf917e463cc12834f06325c4422882d91bd231ccb9a934d0b8a217c91888472fdd22feb8888bea31f11448c7582588a25c446f485051c015cfe19687392e7e1dc43dd832306320d541b39196b03f0bc4b688740b0131bfca3189132ff748ec3e792c70c2e1ddab9fc10f0e061144b84d71118e5206e111881aadb315ecc0450b78ede42da1e6c663079949f63b6927caa7f12e4b4154718cb65cfaa33c72330b54d4639097faa4cb1924b8451f58ca651c28dbc70f28cd3ef63d598249ac707947de492586ca060c1a586e9305224922aac04b28b10ece02a83b287cb08a41f2410f88a2043c6b185551bde1c541b5831908a2136427d871f05b231e42798351023e0bcc4218847109a497443891f48aab46dc0878d630aa947d6a448307074e61641d2455586d60c64228871f05b25cd49a685c50b92217c2aa8dfaa36f11440878d63231f5c447004d6388a21ce48c7871309b21e4497693a70cba0c6419191b71ac65c446f451b7a3720f0422784f7034240028c7c7b709b21c4c228831909e6047cb8882d918e60d448fa934c9ac70c6438f88bf0baa54fc88c48bf88a25ea463948a380ea1832256c65328e207d49a8410f821e11442568d6f274e62ca256d3a908a212b434590652e6a5c4415685c51c02197c35f44ad88a24ea46fd97350b8a172494f8dee821f12b408784510e3e0b6418c836b2e6a4d34b8885c510be15546b445d18bca4a7a087c68b0e72043c3dd865f0982419493297348aab607cb7e410f8cca1da439b868b0afa0cb426c965b0e261bec27784f3021e0b8c0f5819d0c86115c2b344ad88a212b46b78d6308a20b6418c965d09b21c4c6b498b72e9630dc2798913023e5b62256d1b708a21ce419698b90d260d4cc5e8dfb063213042aa8323117e228c1b390652e6a463c15c85d1095962f63db98b98e721eecc5c8711277d62e6c5c84512e6a5c44c5d51b7a36e1144c5e965d1add62f639c832d06320dac260832323325cc41c6553b8ca61724a38953b279946de22887390f7662dc8db97111ad146de39c87bb06320c8c8c8877f08a262e48db93bf89b24efa8dbc7390c0646dc2e598bb8b9237a2c5cc4512e2237d2c5bd8b706a230dac5bc34f2cb5608616c982126c16096c5b8783304a1b8431a879cb16f189c31698b58f3a1bb42a243b7813a0edac59c451186e5ea46ae57a58e665e92c58c21330a962be26086c2b15b1cd4c3958ab83a6612ac54c49b08cd624e2608564b0e71e7493f87a0aad701ecab5583586d260d2c31c5cb0b92317ac30c7ab274d497e064925eb05318b492a556b80e6132aa64c08b101937763d8956a9abf1c7c025804913b60c4c1844a5582f207023cac257065d142e325879488a3618c52a98a3112e0de438f92a50cd260a4ada94c905b2597428284f90c5e0c64285855908a2505c5e98b49269a))))) (q (q (q (ReplayFast.packedGroup 6 0x33eac62cd0308a232b2a05d2bf2815630e66f84511a5d6306329924a87db0fb424755838cf219ec5d3553f886a54faa50c719301a5284ac158bf8cfe1a2c5fb58bd86e62392c5cc36f295d1a7634e92feb16f093c19258b38ab62cf2a57d2ff0f261874a5758af855a0a9ac41c25710ad61ae3d89182ae37039c24b52f78ab64bda186c30d07b25c6ac2dc5c716d1616634e9368b06719b497f582985621892c12c5c71261607e07e84caafa71c94be957fbafca503abf1c35506664bccb045751882e090c306572b873a1a6ab84c8db0b515b8e31b87a4a6c74d8c3fb56d18dce1b849e2879cad4f197c85b568d86325a341d355958e3619242e59594ad0b19242d5958b0ee959261b99882ac5703b406555e58cf2156c3c7453d8ab2592429e55bb870a1e82a5cc71929726032abdc66f0ce22f2aaa6d2d1254934ae37386e10a8a18d43d24d278b96171c6f54d258e5a4e0a68ec68d091d344e159850a9a131cc43ad4cfd822602640c64cf1825613c2642c715088d2ebe382940e963315bc22f84f094231c541ea84652a7a49b2507c4c108c91e9e20e962a83a32c64508965d1a4a0744684954d19fa498468987a71a5619b49ae8937106623a45078cf10c9610949f3926b0f6a349c15d92e92d0a1a7c2e28d1d089a1414918834f2e111e9eaa68cfd1422597469287ab2a121e9c9d38baf190a349c68e86710baa1c04b53554d9422597469281d11a1255346958fbd0f5654246898baf0aae0b241589188aa9b07446848a112cba34943378f6f126e23a45078d2919e1283e508965d1a4a283c974554786361c0c3a04a0f94224f44693965d141e34928d1c7b5274d42fe33693e6a0d719743d984488f4f1cb43d392669a530aec2854c1f8e464862508cd2903a6307c69585690f621ebc6928d270dfe468c8358baf0d1e1e9437086ed217e33c4a0789292676284285fcc1f1a5615a43d88d250f5e349c8d1906b175e1a3c3d286ed217e15a48358baf183e34ac3d88d250f5e349c8d186ff03a2342426784250a9e42349d58cfd12425a7c95f9750a0d7307c69587af1a4e1ec48358d24a3470e1c8358baea11b155c9d14c1fa11a33c460f97231a25307e60f954719f9307e0e88d090e46307c68e87050ab2193c33c91a32b3d551e0e88d090e46307c68e87050ab24234678864f2dbe2ebc33d94b786c2567a846d08d183e347438281d11a124efe2ac93a2983f07446848723183e33f49308d130ab24edc678847b0a9e48649058d250f724e94693508daa26344a60fc1d11a1219e42ae87230f1e24cc3e79241183d3ffe3dc9382896f1c643c741d1896e0744846420f8e2a167a0e8c1d1041d12c632d842b07aa12c20e8cc850e4a12dc69481d106e64a9449987cf2fea344c7ff91a386be307a7ffd3691a3a1c54482854f277e33c225bd65d1a4a321425b8d2b0e4a1c4c26c81d11ffe349c1b992a5126e4cecc4691a2896f1cd4add84b6a4e30acc1d4522f8e4a55ea8d1cd271a3a4234282834f096e34ac69291a3127621d46428373063255328d1c4b71a561c640e892a506e63212846cd251a52423425b8d2b190a3494490921d2d3942fea888d12a11b53d460f44b79a4a1cd4bd08baf096e1e843d787ab1a4e34a4835cc8506e218f2508d88d31323472507c5c50baa4a7c68e44b7896e06ec3a6c735225112de64283691a4a12dc67885111a521d343d7863d1a4d1d36bd08baf05661cd4933879d19fa18d4285922f11f2344c3e7854f120918f637f83192e8d144639a87ab0f3a189caa344b7af422ebc1598c8503a212dc69493d10f56349c9d38c1f2bca347225bcc8506d25e845d78c1f062259520e8c1d11a4a19b43388d2b2f422eba0e8c1d1175e19ec107cddd1a5507460e8820f02f2344a107d7a11a5619e467e80c90cd2283c50884b704b2144431e84b903a612440e383e70272083a31ecc850e4a19e467e80c926da33c4334836924e212e4c3584952ace34a431685c50a9e1b0c3dc8d270dfe52dcb284511896e09640e897a11a5619e467e80c90cd20aac0d884bd8972159a25bd7a11a5619e467e84b903a25e84695867919fa03243348a0f142212540b9843283a35e84695867919fa19a40e884b90586032424a95670c8208f4c3641d1af4234ac33c8cfd0192284450784b70382145c1f384bd03a201fa25ec0c903aa070225bd7a11a5619e467e80c9141e284409c8511092212f425b4511827604e409697a11a5619e467e80c9190a1c945088a0f0cd20dcc1f3906b00fe1254162862d0c7a190431c84332ace1b0cc3685c5040607a428886fd0e9a349c18c96512dc60c2a107c20f054e0b1403f506baf4234ac33c84b919f93ffe26c87130f6a1cc49d393770aca1d5428a8415279d11263858782888f1c0c42388cf29865b44b3342dd83125892052c10f184e5f8c61b844718f2468cbf18c370e72111c2248c790caa1bfc0878c2706460c643ba892910ba029416e84550ba70f042784449884a108462d926118890b768468fff03420d848c840a5888e31e437f810f184e5f8c61b97ef124e233ca31965110a21ce422487bb06460c6438f80a5025204ac2e9908d20d60b7406f90e4a11b153cb958c5b032e589216ec41113b6275c613906b21ca2bdc0bb81cd217e204440a80850a6e1f6c0b5822905ba041c184506b83a6) (ReplayFast.packedGroup 6 0x4da2c8fc3511a6d64761af8355184d646e7108eeb04ce3b8a859c71b21652dbe5b78926b2331adc7c5591784720862c8ac19d09e5644e7a88f1704ce38c2c88c22d04623c4ac87c45f07ad5ca61b09728b21b18c437a857b0afe1b94bda93e8b21741541a559098336063c9cb56c7ad8e37bac83c1f51bdd44de2c0857f226d6296c52858ab20b18a43728782b11723ec46086f50dca1c14c45858ab2070b5c1ac82f0b1ff18a4372819f24a963f611e8218b1f715ec2be807700ea181ac72c66b2b2d63562be857f31a95afe2be96bea26f060489b58cd832e04a40d09396b1230d940e856bfad7e17542e38df8ad7f15ec2be96bf1bd961ee37586f50a29597e2bd85812cbd601e37586e50eb55cae16b870904a607d49c0936705e15b6637a86e509e5003e0079662acf31724b6c55f3822657caacac5c91fb1553e16a8304907f136441f546d98ee31942e48c6ca8b718bc31b86bea877195cb0451e3a30a478c1cd90fea757189caa75351b0561df2967c3550ef5480e3da8790a3f31cb43d7879ca3e7195437f85cb2b124eaa82cd20320b211dc8fc5053a0a611fc8f952078dfe565282ed20723fe11dc82e5293886a63ea907c4212aa512de33c84b685030a04192513d8d0e1ccc7fe4dff8dfe192433687191bfe44f41c883932ae944f66ff86ff0c9219b438c95b52cf25cac49b4dff8c921bfcc6696089be317acbb44d938cae62da525c24f0cae0dd433d87630a9e10944828929124223cc90e86d32f9d23be12788ee924b1c941b9934883172494ba7818a92db29345258032831725b40c5892503062dccba089cd9692157459d496d85ba24960c58d31124a33fc2ae8b1b2fea342a492d74102f22c6a186c721040e1f341be8937126a236c428830d26a1062ea898b1b24c2062a3ccc1832e81062e4e6879912de25b45b8818b12491e664e68d9307062b640c187991be21ebc6fed2ad0f3937c65838dd18cd236e637f83192ff51e661c18ad9160e1bb439a87990e661cb42a58b4916ce19a4907820707ba0c6489e943b2355364e5838383178a605c6ca8c3f0e0e63924e6c923139a2c6a6b2c44d08f2534a406c14f1019121e20a92890996121c32148dd85fe0832237c67d05b20dac39582072426235c46e923b08de21549b092cf252534b6101980699bb24cc91d8c6f86de552a5fac2d516df133cb8e46698cd22dba147c3c1023e13c2143c28f0c3a0a1a334c6691a5a364c66e836b1bfe19a46968cdd05b235946fe87ab282254246f8945b17ea31bc12982070cee0c4415796949acb37fc66e86691a5a63f46e8835518de1c1c1888d6517ea5e848c78db89acb4d84a3692c103de24b46b24de58cee62426b2d8fd1ba252649b4854f1bca16546b2581586b65ab6129837b0cf6496a897c72330f5364e3348d2d06de364c499923b0cd234b4aa58c6e9b2763f46e892af2d5a37c42ac855b1b72505c6c946698cd244bcb648dfea25f19a41c08cdd225e31bc3c6837306221eec191919ca25f19a41c098148cd319a4c7f8dfd17ea33741be867b31fa37443e68937252e64146dc99030ab6364c8978d65282a51546f8512f8f9a24dc33d8765084a0abc1278659225e23cc28285731bc96416c7e8dd10ab2640e5fa867b05920abc897915f06ba31ba897c34f2c0e31ba334cdff070a54643348735225e36e2c7fcbf519ba19ec1be98ff19ba1c94bdf59018a9e4eaac7fc70718dd63f626d951116dd513606593db289963ee3468498ad5b239466e512f99ba37c438b8bf50cee0dc4103912f11ba16bc16482af22d6140c8b3512f86e211bc99e4669a25e34b43b38dff2c1a364c3d095190f4a1eac6f886270c6a19a43478dfd0aea2fd41aa825706da63ec49489212eba49746b2879528265ab43678dd11bca193c91058fb84ae37c42ba876726d23794b568d650caa5d743bb88610d9e1e52b56c71507aa5ab494f512f9bfe44bc0bb8b6ea25f639cc7d8bf52a3237c466e821f040e0dc46378323225d63eebc98b6eb1f3171449858f78d9e1dda909c7272425620e376879cb0431ca4c1057f9aa9648f4a334437886e031424c57858ae65fe2b4cc64d2d3148863b3877712522484bc29882917715cc32788bb26d11b6636c86cb0da61b6c91058f58afa15ec30458f3a67647d2b3bc7052ced531e129835b06de496e92d98f30d9e531ac79d2a50d92496ac78c35b2cb163be1bc95a2b1db19243bb58eb8ca21c142a7877c92731f4449c88bd258262e2c74c5c10b760eecb39589186ee4d841039347051151b616b946d06b21c1cc4858e785be097c1a658e586225feac71c62f09f1638612782af25c513de1e784f6b0f3487495f84cf0ab261e49ae52138cea484aa1cc78128721a6a29fc4270a7d59561b89654b1bf024c01947978cf60dd43cb58378dba1b5436683552ea30dbcb25d645306e592c3bb41fb83f61704ba885bab1bb4bcc3ca58db8e361c7c66c580986aa6022c6cc5c91261635e36e854283170d0c0c54809a81e496440457258cde5c92c6ac41707ed63062b998c0b1a710bc231570bae16249a954d2a9260d634668c8451198d633e1aa836f28052f0e5e6855d1785633633687191252249c49088e9119e487434d8741072e56d2bf6c3732fd95c962ea9724ae5723a4b9558cb84e6038413758c981d2038c13858c786aa)) (q (ReplayFast.packedGroup 6 0x7fc7d58c26843f02941b5811d8546087c673857b19a61c1408e8a9d281e249c467857d19b61ee467285c90e365aec3a0411d8af6334c10f8ce70c9e0474156857d19b6171415186b719c219acc4542a3823a15ec3c2421f823a087c5b79904843f3d342be8cdb0af6334c2b686eb0dca17142e385c919c233943d98756823b15f466d857b19a602942b6821f023a0a8c2e385c919c215c467287b319cd15c608e856d014a0a8c3b88de285473e1c1cb8f6c823b02941b486310c762ab4151811d1745087e05283690afa16043c1821f0ae22e8a3c1c56d014a0da437586310c7618a437282a3155a1d5c35f8782823b280450180a506d218ec37b94eb069a3d0458640a58ada02947c596cf014a15b408e478599a6597c3c28f2e814b15ec0528cd31ee2339c7a885c5155e0d3c9b48929267647d46094f719ea202942bd8cd30b0257245b78f710f0a3c4a7b8cf51014a17142be8cdb0af6334c15d8ce10f66339438d954118252dbe35b8b6e955f3d440528a030af6334c2c095c918262abc9a24f518afa029466d857b19a63d442e385c919c21ee46724f51814a3d362bd8cd31e7a1e147964f3d8af616040ff478583ea304a3c1c57d19b615ec669967919c90296052856d0dd64dd4052856d2d9e3e2a08ec6eb0dca1d62052c7830f0a0ab408e834f1e9a0e9443787cf1e7a15b4b2f8f170af61ee40529241320d3d3608e8783062202943dc8f3d96de2a72752c57d0b0208e410d4e879e7a014c318863b0702485c79e4a9d9d4a1eea3c1ce870ada1e0c54e86eb0af615f43728f4d18da319438298e518e61ee43ac4f4d8f0602960528c769e7b1bdcade4ea58ada601a743c11d1bc715b42e298070b8a269a54ec11d18f21e0e08e856d0af616043c18def03fe3eaa3c1c11d0ada1e0cc0389a78b0a18c431487bb0d82131cc8645858ada1bac31886290dca1d5c35f85848f071e0cae585c50e0e15b42bd83111e2e269c0fa940f2e1637b24d3d5cb0ada15ec1888f1706221c1cba387b91d491e0e2b683111f15043601f85810afe02640868032823b15ec2b6858103fe1e0c78b89a71bc63a1c7bc87851f563cf408e8a9d055a4f8c1c093411a452a7631886290f6e1afa08ec57b153a2a642c081ff0ada18c437a863b0dee15fc5568f4d32260a94048836503420664019838d037a04727a6c56d32313cf62bd856d0b0207fc78b8ea505763d445b7856d0dd61b947c3875b2d7d3a1e0fa8bec9bc71e0c2b680a518ee378c3d98f8a9bc715ec2b68c650afa31b463985c705763e1c7a88b6fb1f65b023c1c7850afa3dc431486e50f0615ec18883651e992ab62be8581047a086a3c2c56d155a378c7ba8e8716de3cf437286290f0a15ec7a6cc2718ca5b3c9a687b310c231cc474957896df378c2b68f7516de0c447e74e878ada3dd45b78f4d24063a1c3af52038ada3dd45b78fcf93b21d7a7a6cf3d0af6319463c8c270e0a1b7a79ec56d06223dd25b7c05100a62dba6f1c629155e277427c836315892abe1ae89d906a61d7c6134aad955a15f42b68f711ee92ab62be8aad155e0d4c9c449a78afa160413b821f134e0e2c79e82070ada3dc47bc49a79e9a597c4d382070afa15ec6f1856d18da3eae1888f3b83ea3c5a4d3c6f70c76269c1a5834f1e9a0ab42be858104ee087c2b6857b1e6e0c441b28c6d18ca31e412786770512648441d49a78afa160413b821f0ada269c79b8f3d071e0ce40d88f3b073e3b9a4d3c2770afa269c1038aad20a93d367a6857d040e15b41578f511ee30c446364f4d8afa160413b821f055e3cca5b7ceb105fe3cea2b8cf4d1ee23eaa2b6c56d0c6215ec2bf94a50ae24e342c2959d317601ec1eb45859f9e3f622b8d4a500861bd42bd86290afe1b9419187b91eaa0f5c2798165064201bc89b85712e0e066cbc045719eaa1bac37a857d0afe0fdc28a856d0afa3d542bf83f72b72480c2b8857b26fe161466d8de31bf6373c6db82d50e122ebc267872b288d16162b6857d1eaa15fc1fb95b90af6529490195d7078216146de8daf1b86171c32394f50e1252c22c2c57b16de16140fa8f2c8b0b15ec5b785c70b0a365c1ee8f2096df4dfc6f48cd31bde371ca7a82d50e0e2dba2c2d37f0b0a171c7008ce11baa2ebc16a8b6eab7315ec2be8c6518da31cc6228c4f0b8e56e27aac07b00fa0c8278dcf1b1eaa099c71a5203864618a490158d5b1aa3be2c5dc6310c524e3447686be9f9f5afc2bd857d0cd262ec6fa4fc79f8e10442078fc49f8f3f1c7e7590b880e10147e758d59dce169c78555e39fb23d342d38fc2ab7b3d04b4d54a58dea1b9427749a794062abc10389a6a7131d7c0e852a3848a5ada7a0c185030e4b7a2b6c2490ada56f41904ea59bd207d4639475f8c761bdcc85456da94a1d4c3af95e30ada1bac31886390dea15f4028804f00aa2abc249851b14ba4a8c53a456d8ebe578ca5287530ada03e42b7456d8ebe578ca5287530ada54aa3afd4a50bfe1d4c2be85810492086c31886f50af618a42bf86c3254e4c3426483d731aa4e243af857d00a2280c55789a72b9e081c53a8f471d4a14247a053898af615fca5285ff0ea618c495383d70dea092431486c3099218ec9c4875fa50a1d7ac45d88b0d35578e2bd857d083a578a7b8c27b1ee152962be82490af652943045805a3ea6014aa559218f9e) (q (ReplayFast.packedGroup 6 0x3bbc7738eeb00720bfc07485548547086420d8aaf026a0a8a10cc04f0ace106407884932db260bc77f857d03fa124c10c98d51e7a3b8c78586eb0af61b94777875b0e7a377c0fa8c6889272abc79e991a869709149f5403f807a00fc78642ed84924a12151c57b0b025724c8d41fd891a4a3a01fd4a5007e22840edc41b00bd00fe01f856482e715f4aed95e880bf18e437a857b0c5215fc372805e807f4e34a52803f0dea15ec314857d0afe1b9420c8aaf07ae13ccb83928f10b239c40a48a991ae235ccaca8d76829306cc09f403f8dea15ec2be857f0dca11b4947803f08320f5c2798e71021a1f2c23686eb0c6221643ce80a51f863f4c7eb85030ab6074c5a1403f88da18e437a857b0c5215fc372803f00bf0f5c279819b08cd00fe73881d329a218a4318841b0d7a4e3403e807103b26414021857b0afa1604b6c819d0ebe07f4aee82d12b9a3c6c15183611bed00f6a52803d00be529405881490dea1b9427994a5155e02c40218785294a15f4236928f0dea1bac28d857b0afe10641eb80b11532158c1a5803f00a6578c531405f8afa11b49478ef908ee3bec2bd857f08320f5c21f8aaf1c420f243f386f50dca13cc4568aaf1c42035c01a8419008615ec2c08eff080a017c74e85092c32053c110852b03fa1ce477198f5045e3c2a02fc129025602c402895f1272d00f6a52857b0afa15fc01e805f1df24a3c20983d7095e15ec2bf841307ae10fc02a86f50dca3bec77f840d02e613ccadf8ead1d8d05ce31c862908cd017ea52857b0afe017c20c8aaf07ae10fc0b994d31c7905ce2bd857f08320f5c2be84af251d017ea5280b1029100f605894a5007a227c176805f02935b6405cc19b02e5017e02f857b0afe106444e83d680bf2abc723805f1c5a02e40a4818f1c29052637a86e530cd02f60a491408173036c20c8aaf0086387405c8e1909521fbc403863a81733874045823301b6101c07d8047016201448ab815f272e03fc0858e150fba054c7189281048238a4712827d03b602e4a9188290fe5017e5578e47083202c402184931c3a022c05e805f016e1fbc403863b1c3201449cb890b021638c40a98e14817b2abc20384190af615fc1eb86290afa02f413b99171c52169c1418e390dee06d4b838b388def38741ec8e19020e2a646f140bd955e02c40218e1d011602f43f787fb100e18ec70c8051272e03fc08581211c29124e37a86e528190bb61ec841b0926035c06d82ed155e04d471642ed81620bb231dc1072c06390a249c3d901621bd437284930106022c1768aaf281a3872249c0b107b225ec2bd857f08360f5c21f80b90fda4c3c05382ed06971bac2bd857d0dca158c2608603279e1d62176c6310c72124c71f863b0dee15ec2c0819131fe067c0cd95c906963e6c74682ed1e4525ee2bd857f08360f5c13b98fd11423d0c13e8f61048e18e4314846701e60b1a09ac57b0afa04d2450c57b0afe106c1eb84c10af6106c375857d0dca180c9e785630eb1227e2bd857f1df6106455783d71c42227621f94d2826b1ae499c403d826a00f47814135807a529431c83d90c6202c424d8493026a05ca2a5c21b1e9504d631d86f7032263fc0cf819b06963e84748857b0b0207fc1768f28807b18e41ec86310162126c2498403294a18ec37b857b0b0204d401e8173032263fc0cf819b06963b5473b81ff1d960bb617684a5982e0d6c62141738c7215ec314857f08ce0f5c03896d9007f04a401f403d9d8e00f406e8e210106113444f403d8c7218c4058849b0926010c31486e5033249542528a59007a05cc59f44a594023a740ca8e7b0c7218c4058849b092603742c0857f12f606042a5854f00362284252454b83323bcc5229055318d04d637a863902d2152c04583d90c6202c424d849308060374021857b0afe1b9409a843f07ae01c420d84f32c221fd445284ab1d82153c2bd86290afa1b94c66812924aa00fc6c4889d1b213b062bd857d166a35ec6be81d3113b171c785413588060374252889d262e04d275cc64f0e0a4b12756c0dd0afa4a3c2368ea5894a53ec44e4de39c324cb47214b6f8ce6567a557c57b0afe1064c874a9d8e0a193cc524a999d822a6428185071d712a667dd850d1d7d280e0af947a94030144089803c92f73bec77f80b10c6218e4028805512f63a74249932b1df1276623b94d2934f1424890497b8dd61bd4420c05100aa146a086c04f021900f62c0857f007a637a10cc239053208623d9c7f900351e461b98b9c8f0b063c0858051272d1d5e1b98b8e8b0b3e1c79682e71f4d15b678e8f9105ce3de201fc03f32110a8e31487910cd215ec7ec811d1a4e4bbc78d421f807e633208ec5c90b8e19a2052c21f014a2ab47528585134e1ee454e40a5814a0da4318863b0eae0a8c56f82ab0f0a04742b686f70ae225ec57b834d062257cc75683011e6d1e16318863b0f07013c02982aa8547029408e878306d6309c18882a28f0702941b4863b0dee21023abc11d06e2029235bc69b25ae63b22b8c36b16410a8e2bd8d230ada16040ff8f3b184d087e10f82a3023a02942bd858103fe1adc3ab83650ae11d5e1b88b8c8d6f087c35b89d9184e3a1c57b46b78b0215ec0ff821f0ae204742b68fab0af62a647438b648ae304742b6857b1f56348a151c11d014a0da42b6863b0dee15ec2c083451a46) (ReplayFast.packedGroup 6 0x5640ab87429ca7428c23b90a6963315bc0cd84f080ff4d3c056807f05da075c58c40f5a49a4bec123865f08565ebc07a803d216e0b1a726c74f0e92549a723c15903991e9e9a787a6814b00d40524e4381b2031a71fc0d9263138f6323864919a138e601a80e30fb138d601a80d70f89033624680cc9c63136439885149c5b1c7433783dd0b9622662d48899090138a626d940d2c49147e9a792690d721812271c0c90d220e049ee4437a69e1a4439b83f30b82497c21b82150866138c09d851e9c4b15745a14e218e1e13ca70ec0df2c5d102e46788510e3e0c4cb3383050b8a5c3a19ac73126a901161ab825305ae07d438486531252249c490933b1066211c92e923504de632cc8182f5066a102c1188153008912b6384835704a6155425683973009386616a83131531385670a90f7072e43a270ac3a32b61384607894f09be3057c08996329bcb053c0994de390c64b043e8892d0a8218543bd4ddf8f7261426d6c65b0bea58126d3d34f00a24cba6b9c5ed0d7931a63d795ba988f1cb43d792669673133c2a04aafa2c63fe4135910c955b095c6f24a998e1251a2500c207242515b6329856c934f0d3c4bdc70b0f6a170a487c64706ea19ec86592d1255d22861ac96ac913f1f3cc76489d8cfe37c2432c35f2805216616a85848ff71c342d047f386e60aec8f4969c8f0b19b434d475f8cda4ba22f5c72f0bd61baa05ec04901791bde33692e925a25a72375c70f0f721d52372c66d0c92567a31dc36f2ba918e62ac93c28c6310942a793e68c530c4c16a82f08c0f0dcc18c83a48b0b15cc98d458184d2442a2bfc6490ef515f60ab90688af70324a72957c8adb15cc973882d270115568fa83572695152e432954a8a57014c02786410c6a0aaa253c9630aba2582201c0f10805124e209989c830b0614170969a8807105424684ca854703c420a848d2bfa0fda14dc035008e576210fc48d03fa62c49fc4219a8e607420edc5d50cda193c38c9219126e092ca5c933b2b0105ce2838126826b141c099410d8d764a8a075c1bd0536032a007d30f0ff2003a063c103251902e6201828a814b243c3eb400f801e029a022c1030fb9010e208873d046a4b3201fc2490fa500f601e94a500861bd42bd857d0afe1b94052841b07ae13cc095843f2b96031c5578195015a03ac01f98f50c0e49e4028804f008a014c39c8693043202e40868fc51e4e3eec7358f47080600e423b84a6821b444476c8fb7134e3aea063c0a50dea15fca52857b2b961b9427981290256106c1eb803d0c7218a423380c7026a14ac0868f651e260564556817304463cca0b9c41b026a3d94021857d155a076c79995cf1d52012c92481731ebd043605294a5083618a42bd857f07ae18e423386f50dca13cc094812b0086076ca528043014a106c2bd857f07ae1bd437284f30256572c314863908ce0a8c086803d026a14ac063857d2b9e0864924821f09260e8c7c044938afa49d47e942a3826a15ec2be8221322208ac11286071e2e5f0c787421faba2099c75081731e41043601e80a5294a106c314857b0afe0f5c31c8467026a14ac37a95cb018e1b94279812b0afa390c7168e2502b208ac08695cf1c3249240248e3d02e710140b9410da94a106c09a8e2d007a0144086821f074238d2086c03d294a106c09a8e2d01e21f4c12483a31c610296a5280430dea1b940528aaf09e604ac094810d03b715fc2c08051006657c409e8141272e031442c410d814a15ec2c0810d03fe00f406c857d294a573c92482a30432574455780c703b6391c7218e191c7a3894284822f2521076ea528aaf018e00f406c857b0afe10641eb843f0afa16041e487e70fb608842a5410d8afa529405295cf24921bd437284f3025204ac557803d0af61604249810d03fe076a249c03d294a2abc37a86e509e615f4ae7924905461554021857b0926076c9b79396892700f406f80350afa529420c95cf24925744021804f01e201fc11084928aab38447218e191c7a043428481271c3914ae07280df1c59124e10c84968547642c7dd84111f8108660ac814b1d7d076e06395d11cde39ac72b8e111c9a39942088159045e037c0b9c509252105261b7885a81d701f4037803e818f00e401a8e248173039c73340a5807a017e0e58566807f010c37a857b0c5215fc37283d709e6610409492de807b52942be803f007a03ac05c80c7014a104c0fe805e818f158c7aa805e814b02942b1805e814b02942c096d9033a066c2bd81ff0dd61b943ad862924aa18c420c86c102e61614c3d814915323c6ca808da706c217246d640a58b02013c07696d902c606742bd81ff0dca010c3af862924aa04342bf85631f8e017c03e80c702520b1ca4f82d10ada00cc061813d0f622a64052931306c23e7c75881271da9031e0ce804f01da058c0cd86290dca495402191370c7216042bf807d08320b1c1688467025200cc06180c7027a61ec3d88a99185630e40528c4725aa31320b9c6eb0dca1d6c31886290d8205cc7d38f6d04d2391a0b9c57d2bd205cc08e85d518cd02e601e803f294a5b642b180b8824f041c99640eba94a00f40ed803d0ac600fa01ed4a5007a394cb6c857b0afe086420d83d7009e010c31c86290b023bfc1518efb08ce10340758091006603fc08581271d3a1f4cae5814f0442092411e82471dc6)))) (q (q (ReplayFast.packedGroup 6 0x1d62003ca3f27724edc539893114b5001646a921d000e001402e805b0e4257949ae97dd123a24341ef882b041125ae01a8039057609b24a2c41911a703dc26548358832132a2aac37703aa20d42aa88d2920b090419048d38e1e24122aac4db2a221ee44b588d3069e0d541af855491a7136ca88894f00721c1c46994f4906b27044b88e21137604ac383835f128a1ebc3dc8a8714f6192441a92c4928b26ec1af87070072251453d94f5124e211ca6189e6928b26ec1af8945133254ac3ae832104823e046d68a76933313249f949718ec227042ba8039099a136452f872713761c1c1af943d13cd24fe32787050b222304493940e920b38a42b448d3924e211ca618954919b0d541b792a5126648ec3e787790d9e486a41ac37313cd155649f8f4d135511561b6971686ef07544e0897106ee544c53f437786c2195c01a827314660ddcb948f810eee266454889292dbe4ee494f88db149e63e453443778e0e272a139c6570a9e115442e8929120907564e081d504e6597433482bb0e260ddc55d87ab30c2170c5488365139604742aa8a1886ef0ddc27c834f06ca272c4f78a1886ef19743308669119a2a42139c9a720d6274c32c87b5006a00e48d18377151e4bb441a88d3106e09cc1298365142520d601d923513890dde01a8039057609b4418882d106a23044488a5306ee48745238c47152e5a744f549d38f6a4f4401a8039145e269c15d826d274e20c451588c114a5252601a803900764474b30900a83ab2adc4e08035007207546238ac124c22a0c5468a6d0ab2252455882bb242224dc4198a9e92932a3453689fd0f720df454992611506133c6238ac10e421d8c4a489331e5a274a546c73122522a3455887b90dd64ddc30088fe951b00d401c82bb151a20b454fc26d06ba274a546d21d129227f2466ca53119a55e2529c647151925266238ac10b1f0dcc95741d59382294c4a481d50b1e29b44fe8a9f152600ec8db8ac111b224dc99d923513a52a7e1ee8675253e46dc51c8ac10842157415388d9133a24dc42e889b06ee1204558849b0f72196cc1c48d986e6519a2c7c9490e62163c3758ab08b1f25244e08a530b8e2a4c38688d90f5e2b04551893710ba0ddc9dc8a3886ef00d401d84210c96127422941d59292294c4e080390076075455883771526191c54f858e95475a744fe41d58f722a8c549870d1a4a23645608a6d13fa24c41b981d495472a8c54fc8cb243a235454f8974954700e401d8aa2929325244ba4aa38ca6163a4a4caa31526171452989c11292232c90e88d5153f27f44988a6d0cea1ca494c85a9133a0f64bd08a9f15822a0c1b9985c929317144a480390076163c3238651156228e43dc86010bfe13047b8856e954717141bbc37713f9287649892e51edd0dde38689c112ea2a8c56087af0e5a31a4a848759143a267418782d906ee489a551c9c114a60dcca5483d907ba38c4536437d8bea4cfa153c37d054d2a7e39892b688ab00d401d84250a9e1152546c0390076171c2c749ef84a60b5c01a8039006e31bc1b7886110be20cc423827305ea1b24b2249c193de2a9c01d87131382141492a92ed151a197454f87ab12f62aac551866d05765b824e0c9c113de2a9c7ba87030e122a8c8d18a8c9eeb0d3c4f78aa7007200dc7ba82f505ae62427bac34f13de2a9c01c884910864cec419925d1eea2a349d3836503a2094c6378ec115561ea454f4f75807648d24f7cf8b124e211c01c8f75138227bc38394c29f1749044e04f8787aa13c27c0c64f26d24cdc2c84f79830615222c8c03900761c142c84f7586c62702743d34f1d0d3dc69a7964c94234d3c508492fa69e24ba7b6d34f2e7d3d969a794608c674d3c31944e7a69e139a1f8d34f07e13d869a7926c9ebf4d3c8d34f51a69e5a2a7a6d34f28513d2e9a793249e8f4d3c8ab43b3a69e0eca0c0d34f03013d0e9a792689e834d3ca0d4f3da69e50622a6d34f0a993cee9a794c49e6f4d3c9c9490ba69e242a799d34f22011dce9a7877288674d3c219442da69e10b228ed34f0a393cbe9a7928080674d3c01943e78aba1b42153c207054d0b16803826722350b0eb338ebf12210a9e90981d5a5ca519a00ec683097210dc98380c90c820a9c155936505860b141f3801d03aa04e40e34f2d8ae61c2416a89068deb1bd437686f10dce606a34ec69d31d93ca632992b29dd719c477540b9809a02e2007c0df001d3c9e06f96649b271d846c948bb8ec222ea791c6472e4914f6391853c9e431c7cc3f4f1d8e0e5142773c7051dcd3c6e3b794248aab094c2aa4f178c9e59da789c3572e553c3e38399028ae30dcc2b84f0d8c6a63a20c3c1872f813c2e37f96849e070ddcc104ead8e023ab2066c0f1019903ae07780ea98d31cb46344eff81b257d277dc7350f413be6336957a835f06bcad44ef38cbe55fa777c7032f4d3bae326956887cb101c1f24ee78ec260b2771c76528b9096612c96bc9db31c0caa14ed585ae627a765c7612eb9215e3b288569d8f1c0cbcb4ec18c9a55c275fc7032ab93aee381946e9d635d3486c4ead8e325a02754c7012d1d3a861b996929d3b1ee43ae4e918f6262aa746d3332c2502e607380b89cf70d84b804e778f9e48ec16b95310c2e0cba738c7232ea139bec06936b223139ae1b285049ccf13647104e6580aa014439892c89caf) (q (ReplayFast.packedGroup 6 0x4d1ca53510388fe539a7efc0d901be3f7a19ec33d06cd2b5e335867115ad3ede0728fb6a2030c0417f919ca103427c84082fb21253f76188964e9f8b3f147ee50f98e0e4f0a87bc24327fd10c62f994aa815f10ac33284668127024c05740a188620282878c7071eb13c362ca93032b5a3c32007c00f2c79377e1cb90d2877f10b46ef83bea1df0a5c167501fad12407a874d77d1d620e6c8cc421b8472086a27bc51d09ed1d1e1c281c68b730c4465543bb8ed65c54bd283bb0b711d163a286c90e8d436e86d8397074643d286dd16b0732436a86cc2532bc115c62b88af906de2c3255bc25306b62ada27bc71509ee00ca00cd62100320632865c68f0549317634998630baa31722b0d14d216240a42b0914a877f00cc28e83bea06740cc8c350a78baa30ca83ec693059141ce0d294e903893786324958920d1349e69396e71bc141a638398eca0bf09041955055847e5a8c1644f2d807a586c9fe421d84420874796400d889e003280fc02b2e05402eb8a95b324ed40161ca913e9fff3ffc5b085cb16b93ffe2ea985a911701247ff401188fe4692006c00d111600ec3ed87e7089e587400893e491171f9c44543bb87760fd27ffc04d009641f27fec81d03ed3fde029823929553fbe02384969fc7589c2548fe28afb2a442be4fed80a652aa7eed0dd22c60e7c8a84fd99fb2407c06b8fe48aa314cc2a84fdb870e071a7ecc0df01b23f72351c1d703b252aa350c6a30c1e1a8235bc6490dfe1ada7ebd15121ba0e648b64a5f8cda626c52f954c9fa7106c1da84930bce0fda7e7d3690e0a52c27e2c2ad1f893f1e3458ffc9f8b43c41d0839d21d13f0e305913d29553f0622f96149f77009c0a04fb781b603847ed4fab8202141caff4fa7822605027d0c1bb215d3e7e32f975e9f3700ec9f24f91811605b27c5cd1b06d633227c0c10b30753dd6085815d09f605027b8d0e721b60e748774f4d836a4f62796cf2d1e9a08cc11291309e9b3cb48928229229d3cb61138235046244aa22cc459015d39de11a97748a371cdc28d4e71833a170a557d05d08f211d482642c5955e3fbc1624e2986321fca1edc3db0901377e1e580329ac70f3c2d04d2586b6094c32b98f7065d32d62b485650f4f059c07d87a6956f109c33788ba9563195cc0a4aab84a60d6c95c4aa7a8a61f32551c6410c6e62d254fc1e300812a4e37486f909dd2a460aa815902b6417a547c599250e5852546c5991ac64fba541c0fd0d7210742654a7f85ae0d443838e7094ef233caa34a73aaa61a5c50e4a6d8d165b5a10dc1e9043529a616b82d91825297e39287210e4632d252dcc0305b23052529c5992abd293eaad803d26ad291e029823d295528fe25d84b5295512663168627009e015424c4581a00a1604132826b1fed16062c08fec91a32a64468923494671cc48944a2f8372068a3c1c62f0c4e1e0a515c203144f1c9418242e3805e00c41714a2398f60b5460a4a1998360b5464049fd991a0b5461349efa9361dda4f3c70706b25f4a4f2c7192a8d278621c843b0065275e38984ee93a70b5c1a8832e8e7f00f437d407380e60c82256c2d7095913fe38e92cb119e51ac2d484ff0e7d2706189871f0e851116336825305760dbc1a9930b1056533447b844493570dcc392835505b2269e750964512424b3a4ccc65922c9073e20483c6839307140e481cf0281264616b858492e30dbc952923d29112526339866d28ad251e32588e9088a23ca4a1c373243e62f22c3c57507ba161a4a0c3591ced24fe0ce950a927b00dc0a880e50f8904d60838134817711e405d491d838652f40e0490d8dba0cc246accb7086e2c1a415c2530cda0aecbf996a88db3189c3ce446386da118a2dad7570fd916769b695eb2f5d164621299010a9e56622aac25706aa19c415986492e322184494879509a71b3cc76446386aa48821bbc5b524e50cce36c82570ec2192433882b30ef624a4490892d252e23a4479925d10ea189414497992db60ccc1d483a501ba11cc114944484e71d9426941d58cc61dbc3218261079a00ca002c1d506ee00142aa407f8e623ffa003c54f28f900164e08005000e09cc01c807f0b8a118c2ff86010b3a1c8441595e5126e164499d9691145520ae3dc82730b22250451184b9133215bc0eb94aa8b3b09cc2c887ad147d16463dc89993096075c0e9893d2955118e002800708c501fe002800700fe118e49f8a8e80ff2704002800700721ee42c884c10cbe377cace807f249a18d4342950708c602b494797bd2246447c2d391028b2309cc515864f0b22232c90e91b7066a28fc513867326b901fe3dc84c11bbe5674a83823f0d0a5eca003c273000e28bc4a087b90b3a36b42fa938313321d741e9950b04824a12003c70d07aa4a7c33195492a7a13c42fd8947025652ac0568a10800b0014416836112d500164e08693007600d401b8007000a1ebc8db83df279e106c839900b129206848b8819b21f2471a002c005152e3e041af89d6800b4874b4e80050b8e27aa003d21d04e6001c8db929f147e5a744f0400791aa09cc2e285fd0bf6001400387af07be20ac94c890d00fe289c9d68990921b0f7c623893114460f549f584f090570f7c62387af0bf617f42e2882b12622792415c9e100ff00d401d83d52772402c4a1807e800b4874335969d00090f7e38787af0e5a) (ReplayFast.packedGroup 6 0x62421d44f586d60c44a7f437b86f613d43ca522b8b8a50f25facd1717ea32224e0c70313811c363b1867b049e48aa2fdcdad1b8d0f4638685fb07a1425e281850d212d1f0e26787c2a8c330e4b3f8ca0a8bb51742ad85591ae951766bf855d1b3d22de26788b6978730dc7638d5c8ac315848a34bc1978615642ad8bc08f230dd43c852278b960c641b896f30d9e489a99ec6ff2e3d4a561ba97cf252a4cf2a2bcebb12694f869f08c090632315a6fcc7270e3a37e2a2ac3812d69514e1ba8373172d5146103837105aa0c44b4a544d8dfe1c1c62554478dfe5fea6d2c72b10b12f366d28bcd0f9a32c2a22c3bd07f950f694f8d26a8730dc433b945488cf130432f84669a5b0f7444d88db090a34b490953e186364f82a16c68b2ed150a637f8c770e0e380a8a7c425229d50963368970a7c3315c1888cc4a6471934158824f04e14c8618c8c7a9273156c49c521f8aea487a97fd3e12e954a6eaac869f0146107cc544939884e24e28e8d3132645379ea438f429a4f349c6f34de3a6424de46fd43e98d120fa42f897688be7084c2f996d48eaf5aac0e8450186d614022d5c1612a5116a61ba87568af719ac2e585ab0b52080c1ec857a8a031bfc28049399272635c97f490db06e0dbc6f191d125362432a0dcc1108a231d2a0cd8c51b31503638c97cea7fb218448f51cb8816217a280c2d90a0260228e4c921243a484449488e911b61c842d48475313542568e591c90a0e42529f9c68b042a1702172c8cf0e06191c2ea82e50b090ffe2ae83fe8a03184c45f8501109e3c829f7c2bb118915561b68554a7cb1c0cab153e385b20c6422a440b85aa102a486c90d2e5d0be6ba582f909fd4eee33193baa7bf1334c3453dd862259529e7d6c30d310cce1b683328eb31bbc3ac4fc98a0e3f22743ce8707025a9c295892e9173109c45c92fc88773a1c0c28381087642da9e1c3112f9510eec73843aa7770f5438a85a29d4b0374752443b887610e42958032a72f0da4b5a5393a39e426c28391d491330f7444c538d85b2629c51353898cae1dda35bc5cb0d6d4e0e397870d2aa94dce18c8f02916f109c45b536f84b60b1a97fc36f2b864bfa495c7d1125615fa9b6d2c1125a15fa9b5c33907153dc63a88f7084bf097c16f81ec9e831be47a053579d420c44a7e515f8c5a18d435e47518ea2464c1d1915ea6a3078c2cb42938d660a4c16350a3a1464d429aac31b06222c229a8cacb06d62b227a0cf41069917e6b5b92a3048e1d6a2fbd6eb289909762fc85f72955028612e80a0a69f13c420c9434a69719743c453478836291a86fc0cd0056128a3a8c3a1073e453237dc7510e961bea6efc62f0c6e1b021c8c39121d6377c86f52178a3a50b40194a19a42e286217ac2f52f161dda83cc14f20f10ee61dc95c4a0f3056c83c5345a41242a428491faa67f133c21395a0a6731bb4277533789b63882451c07711454cd61b18c208113101c8f540878112021c479409381ee024a273c68509cd4cce3819324a65f33dc6b5845119394cae31782a4a64b1c64a998740a6371c043a050e9a1d22dd23e1c66d0f86150a3b9c1890ee54c6616b83512f614bee6798c152cfe31ea4c8c7671321433e13390cea5df192433694c6a5cb19cc96fc657298d4b5e7b48d25926648ec3e78d24a5a71b9c3768754a56f1aa495b4391a5a60e4c1c890d0a5a743841ce90d4a5a31c3ca1652c9a90e4f2a2dac1070b694ade35892b381ee4bd2927c7052b3d3bce9278ef2a5330dcc64052758d5249d2943c62d0c6a1b0a874cb1f08a22c2a872c6691a62043c6704eb19d6243a4872527990be211c93c8860a50324d4423893724f34cec0fa9277a46a4eec17a52758d62190a22cc0f708b149ce6eb98d11bb549b618c831b180949a67018d37021e339a27ad2c109e90cee170833b1ec9497e34084e8a49b10cc24a522186de0dd4565448f8d065bfc247521f8ec61c849ef9210a437197cbea491f86da1e523bcd2d30ef2248495f921d123d250e1888942a42f0b6416b8c08808b24a402298f2a40708fc9ff429da6e60a52149c293053a190a462c649118a15fa8f9c66d0cd62db2746c08b1d1947b644183e2826720444098803261e536c0994e8d81ce3a3234ec66d0d390f9e23683e6a2af05448ab50ef847243ba2bec1510af93f3e3278fce93fb29a44fe40bb81ba02ea09ac1590269471e32696da888b192c2224e35808e38d2712c55b1c49088e11194d499fb06e467e4d638e2a358a547c243151d0df63dc837ca34f090402051a58c965dca8cfc6712e31461e06c81cca2db1c44a1c4003829e000a44cc6751131029606f80a483b71c0c0ed516b8e0e4d428abc0df2669453e1b898e0a15719ac8f944e78eda139a7afc76d1ebd0ece3b783b2a1470dc41b68af89faf38547eb507fa14642ac2d3907ea283101c24b5137881e178a817c0d901ca40ba86dd0db229a466c1cd90e6a2634ac496887849ff73fec226844f233d44ae7c081c0a2470e2c0e2503181ca0364818511facb653a21abc36306ae33da1a0c341071927864f08548a23b54bc34f505d81e24f6a36cc5c30f121b8436c504fa09e47b2829c1971f892abe557905320b9446e06f80a6894b12941a88d02a2330e14add87a30dde51d27ecc649118a63b27dbcfb71fb144460a8815720d9413e23f904ea217))) (q (ReplayFast.packedGroup 6 0x5424a088c911772351418c83531e0545b61c28c692a3235246a287a92a124ad46488bb9244e351a3d4c7b10f52352c8b68ceb2fde249c4678c2b06360e1437f8d472e9654646a247a9a4921ea46755249870a486e8ad836531c51ea68b687a91a8e5c44648516d9a96357c6484f9f8e621c3c26c873e9a3b53acaaf4bef8e0e49041b1982a97b74ddc5b94bcf8cde4b9a56acc2f088a31924a5d67f19111f5618d949e836f3b040f7916c815f12bc2b280af036e12bcbc081d903ae074c3ea970729364eac065802712961eec39a813d2251252e09e8a328fab5e040e9819f033657acb2d8e672e261eea0dbd781095e10ac233968303a657aa057d261036e59743d887b9276e02bc5f58bdb17da2f3c5f485592fde248490e98bd173102be0db8f9f078210ac23380a30f6202bc93086530faa0d849b48fcf125224842e28833243a486c1568271049a1874921876f17562edc9ae8ba88fab06dc7cf83c10f6259749308be117ae2ffc2ac87d511964874c5e8ba08fab48d45c541b7836e1f54abe8adc8fab02bc9db926127a21f543d583c10b5a2ec45db8bab175215645d68e6f176506de9db9261036e311cabe8ad315b20d8432b8ad515be2b44382957a836f1dc49db84af08561eecb898d1d12961dc43dd92492a3206dc1b48ad90ace2e140e58361281e0aec94e41b7836e159a4a5d713095e1194b9895ea823b252c08e8bef0baa2fc2abec4af2e6155ee33687230ab2567a4a5cbe917ca2f9a057c4af2e62252c56e957b095e02bc9d480a30f562b7c4158ad8aaf7252cb2e8adc92974edc1ad894b15aa4da40228ac6aabf16a4aaf5579898a228aab8c45d08ae190aa71c14f29c555a62848507235145e611d9178aacb15645745377969215645aa46d18da24ddc3688e250ab22cca35ec65b04ba1af21f6c43307da00ca9b9cae726e62ba2ab1c1772ecd557e5d1836b176d4a661b79298a45b1b2c916555d86223c72aacc373160155566998bb51916489c0e8554dad3a3202aa4ce57092d550e18a8229144d51de38f9476a6e751cc5775169857645a210cc5c50b96086284bcb93172a5f7c5cd509586aa4dca04cc0992729312e84a9097189554ce57c81d105f22c72a97cd9505662f22a94c4d92f29549e3938898a6df4dbc35553779c4a2cd220bc0d9080a4c5219ac33526ee092420b40958ab62cfa01ec03d01290cfe01e833ea8d300f4a3445ab807a16aa149c03d05251bee01e86faa56700f49595275807a49d295bc03d256d0cee01e833a88b300f422c5523807a54a2546c03d15194bd601e92f483ab00f40ea4e4d807a393278dc03d1e3540ae01e902a890f00f42434f65807a3d9285bc03d216d541e01e97baa4fb00f493e44eb807a13aa921c03d24850a5601e8294823300f408c46ab807a1aaa941c03d2505485601e9214922f00f448b4111807a0442321c03d0c8554061e09158a9ff19b43398df29dc73b8c3be54fd8c5e18dc35e524d8d1a4932a7dcdf707ba36fa968d2d116e551fe464947ea9e3058479754e7afba48bc5d054db8cb61b02790cf21024e518aa6acb4d0ab22d6297fc7070e0a30ba931cdd51986114468a50ab8dfe60c449388cf125223a432492071e1642acb78974b00960894250926289ff4bfca6a41df8dfe60c449388cf125223a432487610cd6172c9038f0b21565bc4ba584ff0a46089c0ef42f98dfe60c449388cf0ec219ac2e582f91e15535638d94cca523328cac38cc0a4c7056c948429da4c600f4077829ca9a723a4b9654cd8cd6603aa63cb4b1ede2cf2a62d8ef303a0742a28cb1d06f22c229dac7190e462d2a968cb31093a2d023acc6e90eb1105e20b9376980f514460347c38ab21f0a27ac35109e90dee33d837aa52b19ec94a490d86aa24326f3c6b91bcd4a8626e92d0a4730d5491c526d8ce24a82415c35310550f9e27d83e68be71c64936453b8d1617ca23dc54f08f6486436484250daa574c29d4f0da76a3c32a60c70f0eb523564fa88d486670d541994a118cc62842950c36d254147b68f687c496df1c9c5b754bd8aba156452254b186c20d74a6050818822586283dc2bb2ea90c06672836b1a690bf684082fd06011ab60ab907a8d4b147427940958d4a1ab404a54a7a6aa2b8418c8af2a277196c2d1507b829a056c83d5101a2021c7c3928b76a2032c2438c8b0c91eb23d4bf8509fa276440484f53e9a7524fa2997d32f1add4fa638993a727d152963348b0716e6114458d441794660cd471884171b4d527e38c95650e85526e3329706a4db1c7c9364301860244caa43cd150ab633faa3dc67b051951ae28c942ea63b097494f504f8e321c94827526d8e36336a869c1652a890cfe3b7833e8dcf0aec33445198dc21b9c28c50cf92924abc39097c6a0f32dec18d8b9ea09f1c8466b40038092000a548ca9127c1411e09c83208afb15f48274a918b72156cb6745b9a8d649b42dc457d88ea11e482341538afa2a440a9506182b241e20a9d0e302a6055c83045f186e61c9498e922e886317c42184fe79fce433c86945a986de16a2a3ac31b0cd12f962e585d517c951be0268047206d4a462069290a39b0aecba9509989b613ca625d1cd0a124262603cc070632312aa35d26d188101ce03a8072a8d3057ca94545186220c6c65c543d849e1ca433b94508f2b0dd41b98b7a8877) (q (ReplayFast.packedGroup 6 0x16b62d6892f204e315a497c7b718ea13041b0892f26d23184bc68361125e4da463089d1015a4c741ea8cf0925f195c4e88929124220cc94b921d15e640d46118177125e2e241ba82af049e51ec97b8d48a06b2bcc558885717125b7c6205027ae462bca2d6c78d0f760fbe1f787b70f5619a463b90230b5a308a811c66d0c9a0aec129930b06a620ac47b929a8a33145c28c84d930ee4fc21ebd65b0a0a0f5a810c231046a1a6a80ec70306ba508a80ccae3163a074458b831b2a7540461b58b1a9ff30ae40014c2b8e3230aa7efd8dd0eed0296336836f014a4ba2055c5391211028605580a09f5710943e1487f8e1e13cc27892d3007e21fa7c8c6e126710b9e173903d00da01bc19042e785ce014c028902713510b9e011806f05ce010481142e79f22014480c82eb05ce404481f819d0342065c8108fdf224240727c8c05120320154826850920ad3dd67ba9314948f0404b3148b382c258a2174c165120906b60ac8411092d04960ac988081e7514cbbc401381e646040ac90dd03a603cc8c081550026419a079d18101e6419c2b481d30027004c9ec90868227107452340f38ad203cc009908700a2462465a918b0822049427d96012172044c0d693d2824b46140099087140642e4a8181030a661fdc29b958f03663e42079d15101e6540c85c8569024a0ba40c99162858b13649a740f38ad245441628ff9100222cc1e2918b0ffa207c009908702be03cc7d58565083a3d1c5238221048644b4886804b05d657ecafb858322e2117ca774faba2a20b147fc8013210e2004459886b0fee14dc031852709f6280c85c8103230a46242998551087e53a47c8cf9120690b1640088b3078a1fe4409886b0ffa207c00990870aca0b1403180df01ae149c86e903509f606cc86f91890a0645ea162d18b083a46140518013210e073486e815f01f63d1c1628a472312090c85c912d0a6644342a8855305d657ec227826b1f9d0b1620e8f470486064c1624e8d82a23a32009c0130ad11f9645685268027004c2b24173a9161f92009d189230246140a785071f5645c4204817321724cb40099155089e06447fc4faba31246042838fab29c6419a7d5cfab076a04b48d781fd30de128a8d7d1892302141c0a79185206a063c85c853329913eae8c4918122f610147d59067031e46248c0917b080a141c09390b8a0730ed4251480d8a6602144065037a5ea196ca774011802240ec8d7847723510046008903708ea40e2008c4790021405eab4908a9ca7394c80b5343a7b206aa99ec24f0562467a97dc19325c149e633885cb279e6042924c7ab24d539c638987ab24ce15a4738950aa347080c10392f91bed41de10382af049e5a5283ac4b90ac901fe03f900f20ea124c71850758e1e4fc2807c7b931253f86073977a93b341d47f0907713b2403a4f0c18313c11e7e347879ea217204c8c350a78d221a2c9475027a04e0bfc80c4fa78d1a620c9224f6d9cae0c741d3436386c62a6276ac657271259ac1374d5780a24df26a8d3d32ec135361b6910b123d352e1ae967d26ce2a626a4c2af14960d84b9d40a5888a029242bd25d243a0d542ad98b888c70d5412b84630d961b3c42b93fc9a8f0d443b38253057615b26a1c64d057606de41988e9036d34fe2f2934299bb0364073848281df0e1cbd08cdd01de074cc2381c32df2071e7c081a481df1a4c66e86052f420e1c7d381d3038e159cbff80ef2d4201f42654cddaf261ccc34783872cf62c94b648cdd19ea31ec67b933d03a1337666e8d6b2e22327266ec3530576337464b8c9b19d719ac35b4cdd85760dac1b39152964b1eaca8447a98d1e47e2385c7a90e160d945928cdd12f639ac64d8c95057654da66ec70b1cd618ec3918b250f524ac449b88e90e160d94b3f8c2f12f6429c3af4c91871e0d22592c70b06ca1ea431d98a10e4628c47b68d4f0ab20d943c98935099e1d8c4bd8e6b0cd2355c2b98c311d763262385cb250f5218ec391870b192230c4958893711d21d7c385863b0f5232446188723256224ec43a8933247624dc474883313620296336864d06a6094c41582bb284e3b041d2869f075208b4207815701493246385906b18661144601470b8f5218ec3918c9120d61c2c8d18d5719ba4ac2385c70b05ae0d4431d87232f8a2644266870906a20b5c93c8c6e99231c8c3898c2b0e4631bcbfc92c11a7e24ec3c9855924c23542615c2d706a25f14423870306364f7ca654b25982a1ea46158cf5164a0c6c7568cef0a0a31ec1a787f2985741ac97d47a986e60dbc1ba87a918f52c96b2e8cf28f530d9457d9735172118ee3d48d4d249230ac5dc8d4b0c761ed46a487b71a8e1ea46a695b5126a233c42387190e060c6caa38ead0b8a350c9188e6b03de3b54675463b8c762ee46a58365185639ac648897b2696350c6a4966f1a8d18ee3d48d4d1772352c6758b251a9230ac9d3863b1a852c966158bb91a962c948358d46964b33ac1a887a91a9a19b4c118c908f531ea459252e7ac3613c294ec6ff0e325f3269cc31106be1c1cb0383a50c1e56144374bb9964a30ac5dc8ceb0f5235344f38c90977332443d48d4d03a61c941b98c2b06be1c1c18891392f7e2ee433c95631a7149663378f58a4930dcc648516da4b24da2269d23b0f9e134c48f47a98f5235246a2c7af24d51ea68b68ceb0f52) (ReplayFast.packedGroup 6 0x1d4caa246fb8df65512620d3d91867542ca1784f10a2a2fae38a849296a315942b4818f058927e63d8986b0ad2063ca85457d8afa41624fbcb5516ae17545a8491f85925a1c00949198bca5c5244fc3190622027a3e4d19f10e518f61b5934087d30fa4312d249057d151e18d86ff0e3a0d544a0886f12263db41d283a72a8e488c07284b588225e221f4c7b103a6622215fc89f03be151c15f8d2f19be311c334939920c90afe2a381df057e2ec46438c471ba10afe0ef82bf07d2195c1b6966918190fa61aa9361258224b4623943b0cd10afe0ef8b9d188e357c33441df988e0fa444f868d0c7a0afc3129261015e077a1f4c89f0d1a18f415f86250f920d5432480af123212d439a84d92252505cbca81b50ace124c24d93f10dfa63b4494892111d249741f444b58d1a189405783550c92074c2b38b85093612d4c768929124223a492e83e927ea124c24684f11f0207040b4943f29122dea1f4c11d0d32187433583e892335834a8c962d0c0604748e281d32a163e040cb81c2913f0e1c44f462585661892483c2d906aa192437f8501117e4fdc42789132ca2177479047c985761f220efc36906d65464b168b9f1736261c4c48b95172e2e442a781de8f930afc31e83550d1a311c31287c906d20daca8c889f173e33ac5cd489fac5a241a3e4c63d057e0d5462387c9125a21d41d481cb074a248492e892911d21a34312889f06320c6c38a8b7b2f565e840648fdb0dda3e04279489f8d1a18941aa8649113e1a6c34f9021081e039c0ab934d13ee27e424b489f8c3a19ac9638b9f2f3e335a3e4c64906aa5824a7a809e8c4b0d5432487670ce2095c1b686250eee1b2c3678d4d123e02c443088e911e65e6420f87c88c4b095c33887671252248494b88e924ba1894bcc977f0162126cb86445586aa11541d286cf113e21ba1f4d2c717350afe6238c3307d2246431e9261296a5a944838ba1133e26745eb8be117160dac26783510e064c644378913074e0e947b689c1057e0b04290849692332fec483c1d32f5603247ed8f812a150fa6159863d188e0fa46718fdd18e90fa6623827707d230cc31e94b52f36241c620922718d5241e9db9261188e1a3489e87332f360db415982570ce209dc3b381d31882159c16c83190646316461a849b2d2a10943259799040623e42dd83251bce3d3a1f4cc470c7a0fa46718deb06d6216c63a43e9a4c230cc326863d0ece1a34a5a83e9120e0e1ca8c857b26f6349c6da8cd91b9a594426782d92965241e1f494b50ece074c62082d90ace126c4838c632f362faa483c5731d52246448988e9120e5e645f084cf17ad0fa6381870118c50846bef92f907e60fa41088fed0272145a619d7a10c7a151c6238c412e222feca568c329883338c5d0979b182130ce9b093e32346218494b926c865f094c1ad936d065d308e3738c198592004a3ced19f03a118f62a3868d0c7a30941778c4703a64e1c69997810ace33dc24d864b0f3a0744aaa83872f4252d42bd479d8a8e322c39995192f260da45da840b11f65e6231ec547188e1e740e887332a325e4c1b48c19184654641b4863c981f53d420589268f3b151c6238c0f2f4258b41b48c190f3a308e04f93dd17651e7661185cb0f3930666448c012f6e2e3a607c66b188e303c6448c0106be074c2e593051bc1303e6238c190b96303c3ce86ed2f26308e9138b7c98332fd404f86ed27ba5e4c5d94bf58ec2343404f951129ea1c1c5fa8926981f172c3ce8c192a22074c17c8c1b2f02153c60a479d9f96599a2bdc57b259623ec064879d2de20934c57479d8aea19ac2e5857b11ae4b2c19288fb083e4aa22a3c68d09d20e140bb81d3038607147c081a50a175e04a7444f591f25e62198c5490a8e18d4c4142efa55a0bbca088fa72d120ec41fe91f90f3a1e8c37683230a8e5a947d091ab2376424c286817916990bbe4e887af0f624984b1294130f0e05a4316841f066236646b58d330cd21274325866f013e0b5c67196a506d650fc27a965710c2217c5fd885d11d2211c428850b2e5a0afc2e28c0f1a4e37dc38a820f0e5217348d281ef28f2546c1774c0f8e665e4c5ba4331a826589493084db0f621db41988c251a5e340c67b8c8b0e3e303c2e285d50b9634840e887150e6604648054331ad121e1c31a962502d2504c93084db0f621ebc4e8931f2d4a30cc399951906d20cc4430885f11d221446208c23195a32746948cde933312744cc4c4198e2310c61a8c110c965cb438f944a98674c7c6198c71188630d46088c6b0c9650fc2e594d310c130cec6d8c33195a327466f8cd90b96303a619c703287e13d442f81cb108e159c179811f269d308e16b951906d2472c1984c0f8c96551cab9972c97131a0493e4af38cde108424e848293a3544c73d49cfb23a647a4e5d91d18f126b64ea8355135924be87981912011027e04f926b15e516b633c92de886b05dc88c4333886a54fc341902b2619027e199809e87df218449b94ae86670ccc63a85ad07de30ca2d6c33318ea1eac63b87b7088a19a2199c35513a2315c1998c770b5a30cc2a789ab181d0cce57981d313a2315c4e589cf0f6219a42b3849b184630cc2a7947d066624a45c4885d2f2624bc8ac4c23893619244e88c570eca12bc62082530576109c3378fd90d3e1b2cb4b49d1aa262bca497c3c11f21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f40b9878d0892259c0c1838d00aa013c02891e1213a4764820850d08fe258c9238960889310f40b484491aae258a224c17302461c8c267853d2f9219b44b084b912dd10f60b481730246015402896b902f205dc1b4843d141a145c5058723099e14f4be4866d140e12e450b443d82f205a4b5c836909321124960892d10c61f440b9812300aa013c21e9365098211d45428a290caa4b3a23ac53f08e910f622492c1125a05cc02a80510a82145c21e4541950a29f41aa857e887b44bc21e4449a58224ec0b9805500a215a43da87b70a2e15042248a672b6a29aa2a0ca812b6a29f224cd6b906d2509a23ac90d14b111263919420887b2434538418d824605cc3c6806b00aa014c027806f00e21edc26582d10932539427c986d26d505ce091806d00d60154027805100de01c40c681730ac6145c53a843d148211244bf8a552d720704545836902d205dc21284cf0a82288445e92c12912277221ec173087a05cc09184c1156a12bc52e866f0936277423a93d121e22b1223ac05500a2145c53a855708e914ae02a80510af911d655f89dd00aa014428b8a7500da01bc195831b0af911260b9818d00aa014428b8a7500da01ac0378a4108922a2c2a78ac50f6a1edc55f8ab513ba0cac168831b202e11d2224c06d00de01ac038817314aa25fa21ed41315150a4e02a80530d6a613a0b9c293031a048c02a804f00a21eac3d785630a2e05cc7ed865c82e7063409187b100d60154027807102e64a4ca0984ca82e701ac037818d05261ec4167812300aa014428b87af0f5644f424d80710a560afc0b984cb087a11244c5443d887a285c0e889df244e286a21ec43d05662acc55089f5212a19a221ec06f00e2182c02a804f206648ac1aa843d15422ab44fa443d8c92118c21e452b92de256c56b897912e625341aa86ff05663f62224c9a1131e266c2808992887b29e44f4899524f22a02149c43d227a0634091806d00d6013c028806f0f621eac3d78563059e0ca43a38959129a25bc4a993dd0a550636224818d052610f489e806f00d60b3c3c18aa113ea27244cb872906e20c4416a867720ed14ae0298ab313fe275418889a11b9a0acc892443d870614aa149c29306ce10f2163c9ad058e0d4450f443d831a0a4c036806f064210f44bc818d00de01b4190843d05260b1c037806d064225640298051213644d417f9196887b01ac03781d32a120b3c7e242c786be26b20c6c18d2a1201bc03582c730d61bb4370806d0f5a0ca402781d300a2070482984f2831b377414988f5031a1eb40c1865c831b23d46ee8123098212e4149876b00d6008400f802500de10f40c6936f0c12014c0278383054123d66ee8123098212e414988f5291a0cc430448f59bba0a4c3d6865d92f225cc4ac89630a02256a304d13d12f225844b48967129a25744b187610cea15d412786590a9e22e2149c29300d601bc168860900aa014c027962329ca0fa436c90cb27791826149812300d601c49d484ca85273ef4c30913d0ed6048c035801f004a01bc03884b909821a04835865d11ea10f432186090526516a235c49909951126036806b00de01c46e8856885530154029802500de01c422482a9274e4fa4313846b25a5379e53c83dd1489348602a8051268925ee1b2897a8f070aec009452b8a561e0ca83456b8562004a091c12300aa013c55784911a4215aa6e6caa91342081c4ff4a9580aa014c54a931b279a1714c278aa89a9b490404f4d4983a615ba420c4d91081349e94f8a9498ef27449144c619cca29c2625d4f5136d29364998a498f9e5fba306d67f013d169e98588f70ebd11d602889dd06360aec841412380da0154027805100de1244091913d0f5e05cc23a8aa51aae3524531832b138629e418d85570afb405c8474475809e0154248812302e601b4035806f0f6201c43d78fc308ea31dc2b381d312de172c4b9447580da01ac03781230f6201c43d78fc3009e015424881730afa11d423f847918c2183402a850723d511d6036806b00de048c3d880710f5e3f0c0278055092205cc2be85a708ea292428390449493013c02a8491024605cc036806b00de1ec403887af1f86169c23a904b0c1b355c53385cb14d5169e02a8053009e318481285a7208515f602a8053009e014483f857d08fe11d480a457d80aa013c02890a108f2404a0b9c06d00d601bc3d880710f5e3f0c89e805500a229245268a510b96355c52189b706560c6c80b90908247048c6ab856703a6258a091c60d1a9a37346938055009e01442ab8e530afa153c2b381230a1205cc1b08c4a9ba3074c4bf4dcd9a4e2b142ad8427009e01446ab8a711ede133c49989792576074cc4385429a9b18346a68d49150936d61ee8aa89a9b355c6938d49151629842ae8967009e01440e981c102d205dc91c8a0c9a93136cb129413004a01c42b3818f28692956027805103a62952693c04f00aa12442b38d2183a6258263bc055009e47f482d8477240931d63978fc698c3015402791f108fe41424ecc2bb139118363da87b70f56013c02a849100da01ac028806f00e2159c28b81d30c1a129c4bf460d80aa014428b896312de013c02a849112c201ac02a804f00a201bc038857d0246394c28491ef093a05cc282860d23fa1a5c168917682e701548f7804f2092053c0cf819d13b24034080817298af) (ReplayFast.packedGroup 6 0xefa20fc0190d450f5e00c8cb4871b006451f403f803200fa0eac01903a9007600c801c8653006421b42ed8032147a173c01905d90b4600c952a858f006450842a980323d92152c0190c650a4e00c8f6084f300647af420980323d420eec0191e95060600c818082f300647a1417380323cf2091c0190a9901c600c87d280df006479d406d8032242a035c0191e65015600c843280a70064216405180321472027c019250900ce00c8032804b0064a5540238d5a4184871402180422c2c3d580211616499c2b4893f25d900864aa89570d1a1d846238b0900462bfc0128021282e2c12012c02315fe311c58486ff248e2c042a78afb282a4edc5828fff31c9008e6238b090ec21c74011926116022b842a784cf06be41a457d8929124e4edc99d82e51605008e6238b090dfe19243b0895512ae1a343ba89290042008c5828ac92a321ccc1b4933c8047311c584876112aa255c3468021160a54641b4838315f2151c57040218dfe19243ba8927119e24a447488db0aea19ac2e58f0b240e1c6cb78974b0042408434c815b083e58fc479882304f2077410440218cd6172ca6695910d31007e336911c803305cc091801f0972008c27d80190ab2129c2ae95131489006601180210246007c26084b9003200945129625148a153c9d2920b0f722942012c0230042048c00f84b9003205cc24d806d00aa01bc33c8f6f126e226cb12802508424b542408de70526227419489e923760c645404025803258940118123003e13040b9849b00da01540378a29084e554c5168293113a0ca44f191bb063228da011c0210246007c26084b902e6355c521863b25aa2984a8989628043048c00f84b9055205cc52c802300421c643918ab900fe29c2011c55d0a190086154801f024612e42608a3d14b2108424d81730cf21e3c49b889b0902008455c8935119e008c03789d50636551c54a85c50e2a01041e1402180aa01fc44e844914e1007e00f82a902e60dbc0108ab306aa272416b870714fe592c5338717108100860b982a9003e0dbc19680190246126c33682c70042192492d929d302a188c012809f130a399463a89b913861c8caa988cd136e12bcba089b30a9e26fa012c173253a192402a80510e0e0b9c9628e6509b2146c552402182e60dbc0108025258224ecada92b115721c8c630402593aa05cc336836f0246126c035805500a6013c038960b13a62684126861731361a7c2e282ad2c860a9455486910b8e349c265402191ee3a844ff401f855200640b9806b00de05e473282d1003e00844ea967f13fd00860b9866d0246126c23a802530163dbc0108a0d2e82281a012d0f113710086029804f0e464ac4c0597dd06d20a84ad388b515a5007e0b982a902f239945598a1714ce007c49987cf2482272200fc72300a6008400f8023004a5f747b7899712de138c4b642e78c9205cc336812309360154029870706be3f64a018de1258a0acc39185c514c6590c4c9417982e61e3415487bb00d601bc1688013003201b419589d902f2227c18d89fa82f3013c173805300a2430c8499133011605e2154c0192cba0aa41eb801902e60e34295843d0932277a21ec43d1352609c4fd452b93ea10f450b43d78e260094038836509fa0f5c549449982e6048c24d866d2d3a11d649b846b91d25f4221ec4510c1a19a2154c7b50551105e3329022871b05cc1b4837306de50744ef41b18e42592a0c6c7192c9505e62da94be803305cc02a80510362145c1c687b500321c643918a6a803306c41c687b7003205a40b9818d02f205dc53e89bf284a28320c6c16902e6259c4b78953030619b44b8895a803306c41c687b70f6a048c2b1805500a2145c0b4817300da01bc00c84af0e16109419584170ab2258c0c696b8882f05cc20b87c30a5651d44e4441780aa014428b804f14d626e418d91b121ce46a420b903a803314bc0d8838d0f6e1ed4091856300aa014428b816902e601b4035806f00e210f41b2877f00325ae41b4846b093229ac4dc8c2b141511ae2ac855b148510f6038812300d6596c265438d824601ac038856903261e249a5939d08d506c60d88475071a05a40b9853d1aae290c2ad843d02ee258a29ec38d1aae05a40b98a6114aa060c253843c871b048c257850d0a7a355c1c6453d8a9e355c5dc450d9aae29c223ac1b102d205cc0918475030605dc28684b9095e14f45428ab31f5628f229ec96702e6153cc3c8a31124253d44d9450d88ea05dc0c184fb036205a40b9878d0246008400f8023004a1b444bc850d148a153cc3c8a2512421304625896c8a1b05cc7b78937126623a495d850d2b4a259a286c1730cf2048c24d8615084e108451484c122ca29f223ac47514aa14344bc8a5509f605cc25381692472256a286d26108eb05cc3918169024601b4035806f00e200640e996b906d211d4257850d0ab2133c3c989332576150c2128a3d24722812286c173141a2a1453f89be88eb52f4286836f24722a1423a8a588a1b283499f8a06893312645228a0d2ff226fa24cd12f284e281c23ac8b728cd11266da8a58887b282c91c8a70871b498453041b182460154028838d0396063c21e84490362145c2b18d2112c5112602a804f00a224bc83891e1213a4764820808301ae440a21ec173089205dc1b9836f13bd0e360b9843d071a11261b98958871b)) (q (ReplayFast.packedGroup 6 0x119233bc1712d122d42332c35f2a8e4f5c914460d82ee3a1a26fc9cf139511a63b28427179d0e5e0cd846884df0e5c1374017802e57b210ec4df05c21cfa0b9d8a10e2609cc1b2965b02e65494bb78e6b09f2486c164862709fa0e140ff86ef2d0e25ec19196cf03a6452488290d1035213bc0ac8039223e124c814946f27da451406c8603043a12fa2dacc7300ae37a2139c3652ede16d473581732a4a1834a92965b09f2191416481ff04e6303466682af00ad09ce3e689370cf6093c3198c5518be30c42b982728c671c949e1460d8ec61c4c5ee8b87173a1e44735872505aa07fc5f385730e120d740fa92810d8e445c29887928b6b5dbca9285b51cd607fc164860d16f65b2c5cc460dacb605ccbb78e6b25da486c1b4871309fa1bbc27c86270c9a549439287b509de124c15d93ed023a44c22dac5b506d2486a2dad76f2a4a05cc3898e6b09fa1bbc27c862725da1934b2d87130f6a074c0d484ef0146124c9f6904f256224dc41988e905761e142da835d264517d62158f1a8a23559457544ff89265b74a0042f98bea536a177c411290507b60f687ab0f5e0be20f6c68f2762542417781ec873b17242e58d1e85df50449d3901883db07b49d69509162507b617c82ef087e13fca848145073a1bfc0f6854f274a64048548af9124e141cbce41ed83da542458a439daa122c7217cc43f09fe0bbc0f687b10cba1444bc982bf0dda1ccc0e8860d05f22fd433442f9873a153c8468cff05f231f2306c60d1a19144621f84ff162607b43d8865d0a222c5439986328cbb1c1c37f809e8a231ec458e8b15320214443198af9124e58341b4840b15c518ce2a79533163518366838a091a16153c855439d9a2a0e7467d4511a11a2c420a2c13f028a050c37a84f309e200bc03d943285df10fc17784ffaf42136439a8c4122510bbe6998d0f05de340c27f8d2f0f62542458f44ff83da34642ab8425093a38b40e887332f262c7a177c3e9163d07b60f68fbd05dd07b63d49513163a2b8cb1281ed15f1124633a9733049a34b21ebc6ff2b1a503a160c0ad004904161eb849117521c745be8703020a2edc1608bab0eca133c27f8bb10a221eac5da94f51252249c565933b119e0b9415f9547175a2e9c2e2908d253e2e92288d26b159513fe1608bab020a2edc1eb8b7d06361ce43d8965d176a2b2c7488323174a0eee2a791b885830f5c0828bb71f7a2ed44e88b7d09222ea438e92612c4a1e1ca098ba70c5a19045d29229124e233caa385c513f22ec41ce85d503a22eb41dd871507a6494a082c10517560b045d2972315950b060828bab07ae12445d49261174e157425b8937126623a43e782c118ee2ed2160d65d1a522ec2082c2c1176a59745d8810508f50b062488ba90ab20f5c5be831b0e061c741af93a3174a02bcac193252b3e1714327929f175904162488ba90ab20f5c3c68b7d06361c0c38e8739131a2ec43dd866d301652e449b89350b8a17542ef85dd11d2211c4678bad244648c429181ef253e14145d2834f0c960bdc17881050fba1284160869e892313fc5da84910a222eda248c49109fe59745da4491892218cc49b860c8c670f5c5d881d10b9623a43af44918e6e12441eb8bb10e3213fc5da87690c1a24dc49a933b11d2211c46784d9107e1c4c08f988d0e7e2eb416993b90a0a2e941a7864b2e5a2df4911831b0e760bca306c49107ae1c64af28bab2fea2b2a248cba70922505c0e84491974e0f5c5d8878d015e2e943258acb092224dc68e95b48923172c33688db11d260f434c83d90936124428b81b30acd13fe1eb8633176213fc6ff85cb0baa2eb427d85c52e921dc439c878d0f764ee45d292d517565894bfa901f16a113fe3198bb107ae1bfc5db84d90c1a5e541ec84ff03a254641b48b8f181e2df2319c633175a3774332865d03a62b2a332c64f07ae2edc38c86ff0cf22df41af8d1d2805197625e8ba68c674ee45d28ddd176e18cc5d392d51756560c32a84d907ae1c6437f836128065444910463389b218cc9228baa8c6737745db97d703a24ee45d2865507ae1bfc2a78d1d25b118361eb8319171d11ee34982bb18310f5e5d983d7176a1ed483582c90f062ec21ebcbb307ae18345d4847b174e2edc7b789330f9e2df4383835f29ea1ddc5d88655201e2e92306cbb308f62e9c56583d7176e01fc5d897f51756156c96a8ba5277234745be8b8506be1a7223dcacb03a62ecc23d8ba900fe2ec41eb8bb70cda159c2b4849b0c1a11ac494447b97660f5c5db8acb03a649845d58559015e15a45d287b908f62ec2306c7b9176253d45be43d7a36e0f7c3d783d68c13133c2ac921e8b6b317404f45a78cfe131c6b9457d8cda169a269c35509a5153613b820a873b192437f985f07ba235c96584ff0f9e23ecc76839d2de1150636786c906a6555a29fc7070caa219229ec66b06aa1ada295c6370c5e03c490a451f879e00ca28ec3312da215a40c7909883db082416a871f06261dc438181831cf648a4493884710a20bcc178811f03de1e1c98090990c8207b4c1a8d2a8033006443f451b803227821f6c01907d9143600c86bc89ef006492644e780321e9a253c0190d4910c600c84308933006498e447580323d0212ec01904b9112600c8772887b00642734437803260ba219c019242d0cee00c833a885b006427b43bf8032) (q (ReplayFast.packedGroup 6 0x3a1201dc879007600fc75780490af215dc0cd818f1c663b4c033c085020e1ef201fc73b0aee15cc01f8f9500ce3a147c084fb1f3a102428983c680cf019c6f88ed3020600fc7ca873b1f3a545c3b9406780ce01e476981b91cbe00fc7ca8f9d08123bc439d874710f6442a03cc03f1f2a3e742048ef100f23a143a39505012d01e601f8f951f3a10242bb85750ae63e0427d8079110a3e5a03ccf811de201e407280e71ea63e6420a873e80f33e0427d803f1f2a3e74204847680cf3bc47ce93d91d0a00fc7ca873b08121d1c43d888111562004293809709f642bc769403f80ce4f6401f8f9901d63d4c2ba8573016a057ca4a942b022a01e4464881f01723e94119840f0d2e178205cc02d1d0a383405d8f7304621dfc9938f1880f3019c05a942b022a00b4a4a815f00f23b4c9ec8e851c1a1ff405c8fa501763dcc99382751e3102ee27286fa817322bc03380b5292a13ec01f8f990e76103c2938f9c816b019c0758f531c1a3bc41d18f731f524f4c726832280f3019c9ec8e85006e03ac7a9803f1f3203a439d8df127aa42bc7788f731f3a13ec118840d0fba22c44578821118e02e4145877f0ed23e5c0258f191f4a3ce40f0963a80cf03ac7a980671be206ec03c406780ce3e8a03cc0b51de1019e769803f1f323e7420680eb1ea603a439d8e0d00ce3e5c20983b500f206d40d98f8f1cbe09fc23c80bb1d4a1fbc3fa843f115a229424984ab0e2a1a5c2938fa509f60fe42d9946880f33b4c01f8f991f3a10340758f5301d21cec7788079037a397c746847901163a1405b8f810fde13ec3f24079816a3d4a033c03f1f323e74206873b0aee58c42818888807f3e7420c80eb1ea60bac778803f00f2019c0898161019904f62bb8575080a47b2089d3d9004a4bc407b81a280f300dc01a8e851c66057407b802480cf019c7d2841101d63d4c119803f05d63bc40728419027a3e5c1da8079027200940788e5f008e06b203cc73b09463fbc72f406785d63bc40758f531c1a019c03c8f3901fe3e5c089813d046208ac7b98f1902c207842cb8377151a548a089c03902263c640189326827b0134072873b0aee15d43e2888307c6140c7d14113807200d478c8fc11c6503fe1da85b10b26044a03cc22500f1019e0758f5305d63bc4072873b1c1a019c2028f97076a16c42c981131e7203fc4119330822758ec2db81e72716190a07fc5790aea044a01fc0eb1ea60bac778803f01fe3e9412480cc8227082c13d827d1f1e06f472f40ff8442104403c8f39047603361d18f7280f3039439d80791cbe06f405ac39b1f1d01e602585790aea09f41058823104e1f143f78001016900fe110807900ea0bac778841901d63d4c2bc857725e204f40a193d91da6009c07f84fb1d0a044c01b8f73007e3cbc7d28f390822012c066893d1cbe022c3de42eb883203ac7a9873b0af215dc0af8f471be203ec1108ed305f65254a1593d909f6009c07f8e85006e044c7b9803f1e5e3e9479c84110096033472f80db011648ca066c579019a0f947cb41139d0a009c2ba85730a5a3e9412181131e323ce4175881b04ee09f40658e5e8a5b3a14769876911c21fe4a8142fb9be23b4c110815f01d63d4c2bc8575036a06cc7c78e5f01b609fcafa87ef104e221c1058f3904764d1c7b987691f4903ae2bc857501d6106407e87891ee614b4778815f1e8e05e47fb8221047e3e9479c8f191f3a1da446f88e110462074106877f05f63a147a68f8e8a5b3e7407587a71f023a1439d852d087e117c71980df001d14b607587891ee61e9c7c08e850fb63c6407e8fa90d7620d423687ff118e1da47d287d329be1ce429647ff9f023a1439d88190ffe461ca818e5f1da606e485747db845a1dfca6b94e08fa73a143e98f728a5b1cec2bb85750a5a22a44568883102a0f848c38f972072397a3d3c0eb0f123dcc3d38f9c8f1309143c447a781d6106439f84fb0f4e1f7420887db1f491f7639d85268fb73a143e9c5790ae61f4ca6c8f188fa716649b847a781d622c4463876905da3e9239fc4fb01fa1cec0ae843702f23dcc7d28f9d0e7a1044a3f876888371da427683c481d7106c07584fb1de23e647ce840d01ce3e7423bd3151de103ae0758e5f008e3e04742803708363bc47cc8f9d081a039c3d38f730e76547c39d887d0fb63e9411682271e32625479c40eb88ee38cc20d8ef10f4e3dcc04880eb0e7d11de7c0841b1f32028c23b8e5f0fa642bc0d147d39f0228ba23bcef11f023a148ab846d08ee4fe47cb441b9f3a03e40af87a71ee63e6439d85790aea103420d8ff7004a3ce41108247047e012c7d28f190ed200e446f88e7118e01a44118e3901ba082c7198e5f04ee02440d980ca883715dc20d84131f4a3e5c3b488df110658c47d147a98206005a3d3c16127951e2620c80fd1b4d1dfe2bc857305d607da3bac24700e11dce2bb8573039d1da62ba85730e7a08d420885e28e8f15dc2b983c68e7f0e647c7473b8e763bc40ac8f9c8e771cec7b9815b1f391cee39d8e8502aa3e7239dc147033638cc9e589051ea6099c78c470b810a1bd60cd8e328d8f063c76946bdab164e2235bc6c90d9e55dc47b43f38cda19bc6cd41898b8e2262091c189024503061f9832901820842356d3972549143e24b81590296143a352c66b2ae91a8e1b7825306a65f9a232c5670336) (ReplayFast.packedGroup 6 0x101c026803501be02e403180bb045208bc79a95ad1e2902ee026840700c604f401f84fb1f023aaa05cc0df006a025c203804d01fa15e42ba85731efe08d43ec8fd11042231c35d96410bc63c9418d81f6812f055c0ac8f7e80c708d4ae3876880c3067470f405980b2017e0ce8efc80b3101c2bb8575033a3bb43b488df11060f8c2818f04804f101c2bb85751ef63ebc3b488df1106009c1f14037806e3a2201fc0490a1204f201bce13006e00fc745805900be3a043c4809680bf01640308097095e10649fc8e67064e39fc0318e4901e2017c6d34063887e15e42ba827d0416537441240599d1e0f2c7038e8300c63a0420d8e950b6255c425793f9285e4d4402c4097a8d612bc9fc40639d060bb420d8e9480c3018c741823504623a5474080fd00c1018e04b8e95045e08a40314097812e3a0435c92a2812f08ac11280639cfa56b473f403f806e0f5422b845d1c2600d4026803f1cf2037c04b80631d06055c05c8e95080e08d403488e70ed23a3a05cc3d508ba115c04b80631d06055c06f804d006a02e4747840500c20e8c9668e810e72149205cc0fd07463a02031c8830832018c74a80b9098a228c3a98e96817309246d38e731d1e101403c4097887e20443f18e1d079239d472480f128263c9c7399635067e33f2031c4071106018c7408267040239f2031c7891d1e01e4739403f806e106470980fb007e3a0c03681671d02009402fc24100b100fe07d804d08ae11742bb8575007e3a54747840502b6018402f888307c6140c7494061846208b47408e7d0d72590202fc0351c0e38d43e28e4901c23a0414a82ca807f106c74740379c2600dc740803f1cf2037c74b8e8f02b2073402f810d1d05017e40a88ad078a0bb474a4037806a106470380e1006e3a5402c806100be3a2c1da80630b3612e424381e3234e3a0c1d1803f1cf1017e119804d080e025c265846d00be220c3e28e97028e158c012824102a5025e203804d0aea15cc34985e111ce232403488af028e07741208e83078a3a3a030c03700b23a5411980e1006a03c425d8e490106018c74580610fde56b4b078e7e80c70ed416293f880c303ec73c94f902b23a3a02cc2671cf900fe2b18e96806f099c5478e7c8017000c005803701ee117c0cc81a11cea381c20c803f0c4e118481b8e4911a6067c2368e7901b212a498b88111c8e3a3a01fc1a11c0e117c07b806108b600fc74080630d56598201fc1a11d1e068404b8e4900b200fa04bc45f29d1018e07b845f00c2106422d94ef25661aac10788d30d220b2a030c63725e901660d0845f01ee2a3c74a9521234e106c741403f81b6011c07b845f1c0e106473e803904561fc4a7792b30056067c10785b11cf23a2c0ac84be806f0684744401787463dea005c003007e002c7d780370af215dc2ba815503323b5c08181210fee1fe44118813004e3eb402c8f3f0096005c040808b1cc2067c7088ef504ee391c030820a80b3009c7d6841502aa040c09087fd119213ec07b927b1f6a1da47bd823b1b4e3ad42838fb2808708cc07280bc804f140c7d9400b800600fc27d806308be53a43f8811f0dc600ac01480270102067c0aa80f70332106401b85790aee025c05c80cd234e016405d800b002e01340238e628017055401b800b02063b147278edf01b2010a05dc0370af215dc04887a91da1025e20c803701ee15e42bb87db0122005c08081031da2606474c4091809601240238e4b1cba53c472c40638122000a01fc003007e018c048819f1dea066476b80970fee200429b88c310d63ecc36986190c221b2c299855302de633c2af409183321fc40408091033e03a401b85790aee39a405d8efc81d3040c76d40cd806e15e42bb8ec91caa3b8408180bb808e054400b40b99f823b2472a8e431dc1018e7d8819f03323c0476e815102061fc401b85790aee02040488017008e39b201fc003033e000c01f8ef503323b5c081960100c64a3201fc45f023e1b8c0aa80370ad202d495b845f083200fc46940b589b230ca01fc0a309361b4c30f86110d9615d431d8453111a224c42e8891243a20dc49489010eee00fc34686890d2236dcbee8bd0807f028c24d80030c32184431092b30f0229bc6dd96a90d320af415b9852800700fc75780031d0a04047ce80cd1bca201401f8eaf00061ecc742405f8aee15d420383e08007000c7ce403b81fa10da001c0cd00be00ec7ca803f1d5e1cec7068575016a38cc0018ef101be016c98a81cd1f2e1044408881502660ed47d280ff104622b421f96151e72019478c82230e72434c7b94003816a38cc36380cd000600fc75780490af215dc08380850f7e20146f240b5819a00fc75781951da601740cd8ef080bb4484031812680b71014444807880b303dc22f83b527f2166c24592f4800700fc757805b00ba01647ce80bb0005017e7ce805f1de23e6405a8e85007e3abc05c81070d8d02e67cc805f1de202d474280cd0172063c3858ed2819b00fc75780bb8a0e3e8a05cc03f1d5e01242bc85771bca20143df80350de902d67d1803f1d5e04042068507265901e62bb85750a120f8a01dcf9d0ae615dc0e78f9d00763bc44408801007e3abc03c8a471d0901e643c803b1de201e4769803b1de221ec409803f1d5e06547938e3280f3200c01f8eaf026a3e8a01dc881100200fc757803b0036)))) (q (q (ReplayFast.packedGroup 6 0x294c78a403b82ba5702013c41d0af215dc0138049007600fc023819705ce139c76280f11c3e02140838e51006a1f043f794bf009a3b92023c03f1c5e3bb407d816300e2090c1338f14807f00fc7a78eed02c605e201fc16509ce05e4774403b804e107401f80471c5600ec7174047883a011c03982e6808f037c0a5841d1e9e1ae47bf80831cba03347be850900b500fe01f803904ce012420e85790aee38bc0cb816505ce386c07881071c1e022c3df87ed297e58a4713403f883a00fc7028e2f1c460b9c2cc932703ca00c4275955b0e9655e201fc14b032e01a45298ec8804f3aac70b816502f23a9c1338a531d3d008e00b8023004e00fc0ce8e9a807f05740bc803f033a3ba201fc06114a6099c0ce8ee0804f009c70b815d02f20e8c715402782ae15e42ba857301be009c01f804702ba05e41d18f31044e065c76781cd026e20444098815087e208c40e88ad151e083478881f71f020c4c27d8064808f0bb406b403f804e625401f804700b23a9c07e86b921de0e647594059b12a099c74f404781be00d40ab815d02f24d1c0788059032e099c72d80471c8e125c4088405262e3d747f183b508da56da02cc15d02f26254033403f845a018c74f815d02f1009e75e815d02f20162011c0170046009c02f803f029a01a40cb8ecc807f00fc00b406981be01e201fd89500be009c176805900c600fc1d18e0901fd019e1d18f1080c708b41188f10807f037c01a814d007e0e8c7ae405f8046009c0ce8ee5009a0bb4774404db12a099c770402780461074713823d004e387c07d81630049009e0118e27074638ac07e86b921de0e6471b4023804e025c0118829074601340cb819d1d89013601a80490af215dc04281070f8d009e17682ff1c56017c0138035083a03ec01282431e22063c0268ece80bf058c013cee901be04c40cb8ece802f38ec00b82ed1eb5008e1138022802f005c02f40238af215d446e4017802e10740cb816505ce139c1248ed702f203c477a8f5b1cc2008c47f8eb48047011c04280350af215dc08387bf0fda0abc77f40098006002c01b802300123d6c7d7802700bf067477a40279f6a10441198e3b0aea15cc0ac80271ef6059403185e30e720cac120805e80c73ed411980e1006a239c034826700963c7cad68f3e804f05642088e3b01c200d41878063004e02f402580471f5a057479f8e61082a03c4012823700bf099c78f40098006002c0118037001238ac02f80671c5e025e0ce83a31c3d019e715819d1c8a08cc70f815901ca591c05d405f80163902004c0030016008c01b805f00ce00247bf815d1ec624141338f2481234c3c470400982ba067400480911ed63c240708159039a3e0440a84fb115a099c0328f2b0e72417a048c41101223ba406f8f74812310442ba857304663e0427d96470bc613b40324009883206740ae8f4f1f0a3bb42088233012e002401280f11cba0a6c40b80b880133bb40708233012e104401a84190aea15cc03a80990bc21a4c05c8813102a4c3c09294f9001202447be80a7087e100a05dc4110aea15cc2f18099910e547a033c099033a00d40cb80db01c2019c7618e9b082208cc0ac849704ce012c74f95ad1d45019e07080350092053c0338ec5096a3b7a033c14f0092038401a85790aee0214033810710221efc72380bb1e11036e7748ecf1d4e037c7238067102102ee20882330fad02660ce8f631d7a3bf4070814b032e3b6c03cc0672661017e001800b004600dc04c805f033a00d477480e11d36012406d405f8006017c06f815b006a01e405d804901af0e8c753405f80b2017a04cc0d700be02640ae80350832056c0ce8f091dd2038405d80471ca2099c0788ee1046e009206bc3a303960c3c7b18f6b0e7a08d406b409981323cc40ce83a31dc9026601a804b033a026477480e101b5026606f809881b73c2477e815b01750266025803502ae016405d807987463daa02cc3a31ec50136042804b0af215dc2ba8223020e5d0a011c0370696013403c80231c5e106c7204023833a0264011815d01fa15a435d964101b6035c39e8f7b1dda106404b8ff700b23cd206dc235045e3c5206bc4110aea15cc2f18887102a106c05cceed01be391a04cc02302ba03f47d78f7f083208d47fb8f45033a3bf404b8fd100b3037c35d80588047067401a80231f723df475b8ef70822418402480df00c5008e01a80b91dea3a6c77e8eed00460ed402487690176237c06b80671ca23b1424684a303fa026414c98548107037c04181cd1022204c98b930f2c4e029c236843f303d033670583b5091a128c20184fb08ba115c890829501323b4205ecf7b1d6a012405d40b981be025c0e680b91022205403388871d7a1da475540bb8822018a05cc097039a205444381971da21da476d4079809a0d2c7228fb51f9a3e147df815b0172067403c815d1d863c240e6881100ce065c76f4067809200d42bc857700cd01e67e68f0900f2056c20c80fd0af215d47fb80251e9208fc0cb8edf039a04dc408843f1046124c10582770e2a0f0c16440598af215d40e6881110461534164404d869601647228fcd1f0a00d40ad8079009a02e606f819d1e1101e611682271e5656b47a4404d809a04f401f84fb1f023b0a02cc34b0aee15d42038059017238bc720876911be220c1f1807909f63e0470b40b9812e) (ReplayFast.packedGroup 6 0x5b2007c08b024e546403381a30f6205dc0d981c7036a3ac486d819920f63edc7f890d12052418c8ab847f02a2003c2369145089e4a3c8a141c783661ec416441b3824e019c3d8825b0d1e0a4415582392d6e159a045c0670346049c0e290ad0366019c09390ad038a4f640e38067024e071485681a30f62022a0e3c0670346049c3d8816d034206ca033c1dd024e077c0e3856700ce4e8434697da838f049c0ef81dd0f621eac15f81c32bce071c0ee81df024e546439a84e90c6e0d3437c8567054614520efc1dd02ee41742b341dda5c251940ee90ac817b02f4845908f0a0642220eec1972a1507560bb8b06839f10742b341b5872243841ca839b227d068e3d7832282db0b2483d8391200a4382093c383070a049c0d1816c83671ec4164907b216243448318e43205105b63d783230f620b243d5907b02da42c48a6914b2dde5894a768ad315d64f745ac408b859241ec85891491fe245348a5808b2105068e1c281918f5e529a0bcc2c920f61582093c7af024e0c8c1c181af0322158c1c287b1294e0b2483d91471fe245348a58d652051049e19c834302fe0e141c1879b0f621ebc3b582c9024e1d3483d8323294e45247b8913f21060d742838ae882db19a45838ad91b722dc2093c12708b2159a0a2d3d9016a05120b1c72f0b7d057e3a9976880c30ca4348857b03a1002e0059302803b01846668163022e32cc0308ccd003a01fc667401d82be334c58186ff0e3205e400e83690702320c1aa964b05ae302a00ec17902be334c0b68cbf1606045c6598061199a074c00e8ca525aa4c2464a417982be334c38c86ff173205be1ba867b2f7d057e58181171966018466686810e6a5e843d687a5199e057c5cc411782da32fc5818061199a045c66987ad07d261ac7488ccf194a1b8464a8557274a5fc4668411780c233340b185591606074c0308ccd022e333c9d286ff192a130432f816f194a5c14b6f80a32e522e620b7ca4d1edd05b6a898b0282cf1ec428e40619606059c6698d4500c21eac592847a80c3333c0b38cd319a21bfc03095191996172cc72416782ce05b46418445082e32520b3c16d1906302c6688167050905b6605816d19a249040b3c167124105b633689eb13da25ec667864d02ce0c6c38c870306ba0aec43688f712221d0c3a0869f075a10342ef8e572e35059e336921d1606059c1b4836f190605b465f82a50d5a1c8c659416da43a19b4581816706de320c1ba8b9904b60da495f816d194a109caf2855b0daa1b2438b87190e42150c6678ccb02d214ecb4d86e90df2456c66895970b8a1d6c9f584f282db4874c058cb31606059c1b78c8306ea2e6419484e3107a086cbec41678cda56d495792a5199e332c3918cb32fea32fc97b8ca50652030425d821082c75974668415f8dfe0da41f48ca5070a320c12b83550cfa195c9c484631fbe24a465f86db1d965c8c64a4061870e0e141b486ff0ee21924030815f1732320c4f689eb194a19c426982b306aa01dc43788f92e8a3f64810831d1fc249c20afc387070a0da437f83190e3e057c0b1810517ca22fcab0416386321bfc03b875682bf54641b48385181e241c60e415d8926490c94740db8ede122407890b701b5056e1c990ec801b10240064153960e1754581414f8ab64c920a6c19d0ad1051e7e98d08827f14649ec80b4827b189c995413780ea45e209ac177035104ce1dc84f08263062c5ed41279be24d0a086cbfd17c62efc5ec93a517fd041ea6a8b7880331ee408380190add041e083810d0f72132426386b9086e4b4c7104019821a041c12287b900da059c9f58018820f045c083810d022e059c3dc807f0dd646dc96986c530ae542c25c81dd0a8a09040e9819d03361b442c041178f7215a2089d4b11a3a0e2c8e290eb237e47040ac9140821b1ee49ba875d2a161804086812b03b904363dc875d0bfe15bc20f86011d39041e2ff8601083d0406329924e81ff0de416c8725134d03f639184cf281624843bd860f0c2a4f9a07dd50b09e613c45f581f881ef1ec495340eb86ce52c401140e996ee62cc5ab40e18b8259cc2dd40db81a21a0c90a40d78e4a5fb2066c76d066501de1598454803301dc00c40bd825a405a05dc3732a8502e60c5948681330cb48e840538e4a014a04bc6f3067500de03e80368117141c40640838e0618a2010c3e9004101e61b98d3880e31ec4c44406983a6558a033c63f0a55018e3b7821c80c31a4c0ef405f91820b9202dc76727c901662d290ce80a70de49c6404d8eca22e2024c6792391011e02981d480831dbca91403f85fa427a01dd19d23be1cf48f3403787a60104b1c40178296005a017c55b2531009e3498402804700bc011909b004e57e4837402f80464e4a013c569004e008c84d8107005e008c84d91cf27263792017c8051016008c84d81070ad2066c803808523a605b429991d4804f063c86340238ad2008c6f890c68047008c8e991d5239e009c83781d327b1009e08f9503100202d443580268047473c8ea8a03218e008cacd813f005e045c837856523a6540c400886b269e009e21f85508047280c86391d5036640fc7c0906f0206473c0aa808b02421fdc29b816d0a66474a00bc1070092039ca2c400b883a12cc01240098016000c01b8009002e008c013815d02f200ecae08f4e8077009c01d8e2f04ce)) (q (ReplayFast.packedGroup 6 0x59442e285bd040624945784061805e06cc38c87630f6e1ed4643831906e601842b985830e02528c0e8817306463084a20976d06ba5fac0fa88d1099a041488783c10d1607ec37084ee82e706cc3db802f190e01841a78373063228545098c2126a638642ed8847109621c448d8607074e270405cc2b9035901860d987b7005e321c1b983190e32347c33087110a0a0d3c89c81051842111c49a98bd255e062c05c81d11a2a15646858329163500be007802f063238a4b3f83731d5a0d3c28281b706320dcc7148ead2cfe605c1a7850515da05dc0b9402f83c60da40178061003a3b1c3ca825b03c90186735802f80c2078c326866d0366003c600835d1d8e007433085051a8624dc017406183c60da40d9824d00c200747638c0103cb456c570406183ca24dc0f1864d0366003c3308e6b005f60341ba81050ae200bc63f8f6f301631f413c954c805f0da438c876301da00bc0308c7c83cb078c1ba83690c9a0aec33681b30f6e23a434d96f10b8a175400e92311cd6074408295ad0d164154a8e41e3857606ccada95371276007443a8505069e0e9418d8e6b180106ce007810f06de094c0f1866d057656d4a9b8937003a06cc28241e386de003c08787190f6e07940f192a483cb1edc007810f065a0dbc339867b0cf233545ce8ca911aa498493185592902078e499923b18de30320f0c1f704d902860ba80c30141077e1b7854a838f0c6c99941b7983a105c56a41b38c9a0d3c0db40afadbe02ba0d1c12b0525064e8f48792812b2d6404a8b7883230d242fb86370c8212520bed50d07f6131c362417b801e1eea0bcc17916b62c3401086ff02f6043ca968b2082f71a4c9308b4125a249620bcc66d2202008437f81790ae25efa0bcc0210cda1bfc0bc95592f7d05e6b74834f253a0da4491415386c24fba010c02116ee027cb3f8b0881a3027c068815306ca0d74011415381a200845bb9451163a4e9c42d8b6081a32dd4383802116ee0d7cc768921243a5a74584402181a2054c59e85690042588c0e583691ce22dd492b809e82a703442b4817916ae109c068941116d219ac0a98b7502f605f458e835500460674a85987282fb1a4ca468c2282f7064c011835f013d05e6068941116d20cc41d88fa72d1205f45a58b3d07fa15a41ee91f723fe566c28390a482db117c4a24153b0c2027c36c8b611a8e0d9458e4145b1863802076c16d02a64ebc2b192472d1203b4bfa814482a7054c2b38df102e105b60a980cb02e1054e9238518822b0dcc18c949e81db1384c1f85170fd2159a065cdf10ad1022e33c8938801f1ebc3d587b1001e022c065866901da2c1c8088b7101df1c7c18c82d90dfe0d542809809117e213c4378913060e625c1828f6d074a0e9cb28812d044a03943a68a6530a503b633482bf03a6544c0768d5f1952330c08a8cb70aae03bc1b4836d2a322e7466a979307ba1b84a2290fd07320e6c8d48fd522ed0456a898cc3084e0d5437f97a1173a303412b867d0636480445d811f003a1c54a1740ef93e227cc07686690a8e3032076ccdf06a60daca898dd3057e365433480ed1b76155c0778bf7070e5e4ca8c86e11be651148ed40ef86324d8492e886d286103b6bd0874d17ee04b4638936125b651da068c08b0f621eac3d780d116ea338c1b582bf1b32544c6eb96a50646027cb2b8bfb070e5e84b90919a8197022c00787b10f561ebc06594ad01da338c1b5934d0576497443696a5074903b600787ab0f5e1ec404580cb01a3034432e86de81a32c2406895131989034615f8cab04a619243b38463156e2e7c00e83872f425e4ca8c8cb91f22335c2ab83d50b0e03ba065c0ed01a2045407683550dfe63b4490864904a60aec29e816d0196544c0a940cb857e032c1c397932a323e44a858ca70782047c23481d30012159a0b6c64905760d5437f98ed125220cc1298271124249743b3836d0ce201dcbf188092efe251cbac40cba4ba2e4c5cd8469019654620a9ccc10d0e1ccc2aa9793172d045606883550dfe63b449488e90c92094c15d8ed503de008457e8d292e8a2bec2ca815281db03b4b888b0a81db0afcb8883530c9a32b43379513198e5a94191931f06ce109c8c89193000614cc86c408b801e1ec43d587af022a03b415f816d0116340c3378c8b0e3e0c640e995130ace4e1c68c832329620d9c612849b2322464c001870305aa5f4429897f6811752c415d8ceb03a21a1c39995192f260da4045810482db0afc6998d010cde027c38381d3024f4c147ac40ed8f5e003c58e87af0f561ec40078115163e1bfca5898ed124e233c57c96511d52171458b929f01d904563348d2f190e0c6437f97fb2fde041449381ed119e33ccb2885c5253e0e740e887332f262c6a076cb1f15c62c3c9ee81ed020903461b5890681970da4bbf408b8c920acc1b097ef049e33ac3ce892880230c3c1a7839f0721003e00781770f56049c3d8800f2a320afc00881c5038642b4af381a51f0254a4151856680cf2bfc18c8b4a8023074c007c19100ce003c0938011285652546f881150e6a5b8c1a64011801e1ebc1918067024e158c3d8878d002242b40bc90ad01da0344065868d01365f6a008c01125f606ba008c18f2a3205ec0c995ab09ee022c28b80bd00222cca045d28f09e1019e0e9800f811605dc0d1808b001e049c3d881970366) (q (ReplayFast.packedGroup 6 0x109c02692e30a9e2da459685d116c215b404f40f580060084334800f16122dd432b876101ea5044596914f16d10136267867d0aae013436586db1dc508b61b88b08844f2bfc2ae85591602498457e42259932006464d4223801e147210ec00f03060cc210dc89f20f1084e001931324d103ae00180ea8423283c2608b18841b1c1c16b97508417082c1068ff504ca3faa106c26b04d24422105d11522a6099c801420180062de20ffc2c900f907f664f81f98ae607e20fdcd31269a3382090c10326c604820fcc72b0369056e86b839b02b506d6384976c80230e440da801107320e8c8a941f7afea18ea0a4c7670cde094c0a441ed967a2cb43518b1c83cf4a647c541e186d243fc8f1839911da46e2060cb3d282e2da205bc24f1066251c991408d8006021c0f0890f06ea09dc326866d011a5e6447b921d107248bca7388fd19b232b4391820325f232ea046c08703c2243c1ba82bb0c9a023489887250e46336465694171975023624d827708f61a4c0bd808703c20b244878375057619b40468937245e539c5858cd9195a1c8c0608cba811b175c127866d0ec64a5cbc2982901ba023405b87ef0fea21dc4529771087e108c221844107c245d4249916e83c3093c1ba85730c9a19b43b181e12f3223e447b8325243a20e4c19847d3051078612783750ae61934336876303c224dcc19847108f20c9441d88ee83c3093c94b98c108e660a2043c1e105761934336801d2cfe5a743928373126e24d44999131106623a442887cf2fa2103c25081ed06c2594c043857f12d61fcc3678251089a0c5c18a989703cd078600e81ed014f193415d872506e644c4336969d126e23a4be8840f127621d449a8851106659fc1b09653010e25ac3f983a90d9e09541288317062a039cc4b87d7261e207405381e083db0074b3f80e38006318a043c2bb0c9a19b43b186f70fe65a743928373062e24dc49a9403106623a442886cb0d9e25acb5497d1312e038c4a380871cee543a0f3c7d71ffa09b20f2c3110c79078e1bc9659247a23920eac763243a50dc3f041b783ea2304423927683670d7415d83ac829b1c6c0ea413382e62c8208ed407236501f683d801280b746ec86185332371000e02d80030ac9016e38980032736016c03e813309e501f6001814d0b8501d603e8075099501867fd91ad2341016e00193a6805f0b242b540038f6a003c3db802f0006439408e805b0636003c030810f005e304a02dc11d001e0184087802f00b61c0c609405b823a003c030802f00b6043c60982bb1e26007202dc11d001e0184087802f1826018408e82d70a0a0d3c389800f021e00bc32682bb04a64d640f792310b8a06cc80e811f09e620fc266805b0e3a32f20d9c2bb0c9a2124423884b106623a4438891b0d420eb43a087453192103438e931480c306cc0e98003023a00bc00782bb184e0c6c3818ec71a46018408f9305036e07bc91885c50d4223ec42388cf2e724072030c02f001e000c08e8c271d8e348c33081b32a26346c3b2870306360aec32687132a1613cc41f84f1099a344438e81d503a2078c2e28061041d078e3268c270e0655d430c82c3191907562e586a48367000c017800f03662c820dbc35d05ee212441988e91d821874be841b3823a00bc0078173821e2c3202dd5750c32016a0a4cd292fd223e2001c11d005e1edc007836509f21914b2d8e6b302e000c639831b06ba0524b4382c9227e08042da4149ae6a2dca001cbc300065cd457b8ec716c9000e1648003171a316c6328671049e1d9421285730baa5a62001c2bb06ba3b1c001915d1eae371c5f684250ce2093c7758325089a13d208ec02f0f6e003c3da8669023a0d94735965b013e37b46b6835d0e1207d40a4809f19ca0c8cb6782d511a2113c8c8414986ba0aec1368831108e530c672411d8f6e1ed4334802f001e34d4180809f2d9e5ee202bc2bb0cda24dc49d88e910ea5f443af83a9074a103c07382352ec900be3db87b5005e19a40a4805706ca04720a4c0570f6e1ed4017866902e605220bfc69f02ae40847f0417386de1e041a7866d04a64c2c22290231a86533c41688f7146a2184052414986de015c3c0834f0f6e1ed401786690cda0524129882b0afa4c2c22298232046533c01a882d146a35641d483a52702175c2ec815701be0c7a0a4c02f0f6a1edc37340578f6a1edc01786690042015c282809f2cfe00740a48c8880af19a415d85052e6a05dc1649525013e07fcb3f80570039007e391855d003d04c60fa92352e7a09b208ec94b013d0186ad69616805f01841b2802e822b6154ab7821507e100be3db850500c200bc3da832302fe04c40d981150c0606dc18d835d2fd646348ca811d070205cc5af82d506ba0c6c38c87632eda234426683c113ad06de6068c5f18ce0c64a5141b38e021c0c62f413186d20dcc0ea8346822b1edc01787b5064601840078131022a0c6c1ae918d071e11240bb8272822b1c646068b87138e47344e283192fba19ec94a8937126a24ec08a8205252e233c43a88ef2ca20eac06c84112a9104c6389813082ff15cc001835d18bd04c63db802f00c205ccb1b81b3001e1ed40984173960e0754bb74131a4aa18bc3138505026205cc54984ef04b213f40bf805082e7124c27f82130b8104c637787371f220d1424983810262520449a8851119e) (ReplayFast.packedGroup 6 0x1cb419140f581ea2b6a214c00f2c45034e06993c706990df61be840182ee003c88c437d86fa1cb439a806787322bfc5688b4b00ce511a1bec72d0e6a1bbc9e4948502ee065c1918c07215e003c83695f921250d5ea078361055e4d6a11bc65f0bea167210cc8e910660aec311861b084e10a4b5497d12eee4ba20fbc4250a9e24ac59c408398f612fc67c8237097619b40418cef0c9e1c142b981f708da1c943b0837d03a2171c1ab84fb01da33b42658a230432162c465921d0fc214c490c4219846e12fc67c81f708da020c67784bb06fa07442e38aa7020a0d5c27d864f078210049f894a90e1e086467a44cba83e2a7449484012e110df61be81f68977020c67781f7097e33e425d8cf526420dcca5181d106fb505c1abc63b010633bc25f8cf9046e07dc392876124c233b42678559317a24d442c8c14810712fc67c8583046e020c0538cf28107020c67a837d03ed08660fb8691097e33e411b87250ec20da42bd8b0e8107305411b924106ae249c4908847119e4874041966703de171410c932919e508662e284bf19f208dc37f81f72ca6531410c92250c761e1cc058cec83ef33a42658237182a1c1c0fb8cf3097e33e433c872509be18ec2ae86572b3d137e11b8707097e33e433c872501da01fc6768cf50ab65794acf89350c8a193c6428cee83ef12fc67c86790e4a08dc324959f0ab6157458781f719d9132e1b08236898b19fc32d87152ffa083c10b96fd309912fe1af8b0e89770064679435f801e49aa088c75b02221d520a8cc5b097e248492e81511a364d34664426f84a6195c1af826f1e1d0546148835f097e249c4238cc905aa0c4454c8dc709761314148835f1baa41a4496887505761c1c5438a8919924f7418894c3096a2f8cba381b303e6047c0a8836916b605dcb4d98e70996373c33598e51fb21734b8d44cb8df2179c34593bb01f51316148835f1baa41a449388cf05761c1c20b8dd902f60c6c675847b0026373c3458fd51f1233242629651096a3aec33185c5023e133407d44bb8522196c25d8dd92fde249c262cdd905220d7c6428cc8897f490414844bb99920a441af870705aa0c44a618a9903de17ea25ac2d52eb512ce5c88375193d1296b7484a4896310dc60c40d384b6034a0a2c17b24d5000e0018144812b000c04a41078006041a255c00327090436001810c87e7000c1f944a98006137a252c00313a112560018de28917000ca0c4489800654ba23fc003285111f6001987c88f3000ca7f4477800653ea239c003265d11c6001926888d3000c939446380065b3204cc00301311186001941a88bb000cb63445b80064c4222cc00321d1115e00194b086af000c1ab44558006129219ec0030679114e0018e7a889f000c71e4449800662fa221c00324c9110600196a4886f000c9cc442380064dea20dc00326f1105e001937e881b000c98f440780064c4a202c0031b45100e001897687f3000c4ba43f18006295a0bdc00302f50f960018ac287c7000c4ce43e1800637ba1e9c00315810f2e001899e878f000c51d43c5800633621dcc00319150ed60018cc68763000c65d43a380062f821cfc00317e50e760018b8a8733000c5a6439780062f5a1c8c0031a050e1e0018d7886ef000c59f43678006310a1b2c00315b90d4e0018b0a8697000c6b54349800636621a3c0031b7d0d160018b748687000c69943418006343a19fc00318490cee0018dd68673000c5ac433380063462193c00318e10c7e0018ba0863b000c65643178006339a18ac003163d0c4e0018b6a8603000c67142ff80062fea17ec0031c050bee0018d9085db000c5b842eb80062f22172c00317fd0b8e0018dc285c3000c69b42cb800637ea162c0031b750b0e0018cde857f000c6ca42bd80062fda15bc0031b350a8e0018d6e8537000c7004299800634ba14ac0031b050a460018dda8517000c6e9427f800637ca13ec00306cd09ee0018c1084eb000c63c427380062bd2136c0031899099e0018c5884cb000c635425980063502128c0031acd09260018bbc848b000c597423f8006354a11ec003193908ee0018c34846f000c67b4221800635820f5c003147107a600186668303000c5b141638006362209bc0031ab50446001811106ce1d243a78119922e018c16f851a82270b840194111801e000c08c87b90eda1d3c3a9940502221f2c2a4862d0c8218d47aa859f1e5904463a7940524c2136c3b68749122e1d4c84c81112a223544a5d93f902ca5ba40c7819505c6000c26d951124c21ce40c081e903d60c8403983412796058c4458221276604dc7db800502250466b74876d0e921d3cb1281192c3e1d2448b4089881e10440444235801e3774816939f2822189c31a9529251e07642b284f1072e4a22116caa3171103d6001822d165a03d45ab80210cd22dd4bc880a32e521c149e08b60845b000c11a8b3d06e2093c5ba8657055e0084334876108424b8c1168b690e6661aa11ac0f5046349845ab40f5800603d459e8b7506c20084334823129324da42a78b6109622cb2118c92912424a5c90e94390f9a2da45bb800f282103d621380f5045b000c1b88b750cae2ddc880922d01ad03d600182af049e0dc45ba86570ec2109c9718b6904ee003c4538389000600843348ddd169608b41278b750cae0abc1b0876116121cac07a8b3d0cfa))))) (q (q (q (ReplayFast.packedGroup 6 0xe64007986b06625a2439980cb1f4e0ff418980f707ba42948ff850723ed08d6007989284570d4c1b581812baa09ca088c3451bba0e6438e803b06d20c5419c83530e2a0c64229865904a64d3408888610cea20cc928831282230b643b3934d0aae1084430885f10c6226c42887d1060a4bf4101891906265ccc1ee844b0901017e0a181110dfa1c3c38a81ff02f619dc115805f08860d843bb8929124223a490e823516623c8c5b2423583fe1c646ff95e513ed04460a180ed022208ae176836104550446236942f023e03b40a1805f02220d841bb870729ea249c4908847243a12d425f92d515f504460a192d102222cc202fc46d048a02540ed849d00bd08ae1768b5500da1de45b941db9cce4f64519411182221c1c57b4111a7e203b41e08b5b22b2223cc80405f8d2607fc3378201096e24dc474805f048a4ee4b93818080bf1a4c0ff8201096e24dc4748d28809303dc022820107320124122864b093a0aec00f4049808a08041cc84ab01ee09cc0248f6f126e236c02f8313143a60942e2929f0301017e7b78937267624d438787230ec61cbc945818123ea17140888339099e21641a9404984e610fc1cc87230ec6100c34981ff0e0612dc49b89352676236c474985f062601240c086470baa39bca50805f31361e142c684090a46134424f822b1f35012638a929f0b2a198c1ea953d313217142f48a9f0b460f3437886ed2506471c9f98364808b03dc3378693046a0114024838508ca307c49b893311d21f3c26281ff0996137c0ed83fa89bf19241258f2915d9132e3248715253e198c1ea953d0b8a17a420f9842898b4a2c1b094f526d22bb2232c64915d211943928afe88cb1c1ca5b4385a8263892024c045046a192407b8385168e11945a285c700922eba232c649253e1714024924115d10e16022823501ee3dbc49987cf08ca4a7c2e28a1d0709119602280f71ede24cc3e78baf07f749045764385a4822bba022c045169e08d41c28b650e2a4a7c33183d52a7a0fec2f482c199e20b0416343fb81ee4f045ad8427169e4a7c2e286d107aa2db4a93849b08ca13c21c2c761070a133c57b9241124e36945864385aa5a2d6a022cb2115ee2d3c11a804516b62bdc383918f16190116324953112fa4f040228b64846b08d434992d101ee19bc8788af686ef2b9496a8aea846b08d407b8f6f126e24cc3e788e90cde2664a7a8ae4846b03dc337863b093a43c457440f786ee2bf407b8b11046a2d044f38ae6846b03dc007803b315a49fc8fc823481ef2b9c57e80f716760ddc9ee94f5159e24840ee921d2d3a2d0207bc377070a2c8c262800f00761a0407b984b06d20ab41fd81cb166e0d848b683a8898b0e14591837700322cf437f8b410e321314bee8acf0d0a0d8426597b5055a4e2449688750c0e2bf2265c385164613041bb83610b8a132c50784f10336159a265c37707820f547e78b36898b006459e84c512661f3ca1d8376898b0d841bb4385887e0e1409f8b32870b0ddc32a8019167a1bfc4af84c5001e2d041b08777124e24844968851119e487443a8afd05b71c74bee83610dfe163c1b9965128c60c64c5e8607070a3db420882330a0e039416d44c5898a14745a08019167a0ddc57e8373070a072c2b444c589f60ddc00c8b3d0dfe2cd49d186d1230602f411a44bfaab22c04ad18b5489772d4c2c78b00893333142c7922f0f9a372c33c8bdf0652360221ac11f096910a61ea8a0f19e202b424c4211801e1a04ace85c506c23f3c1e0821087f70f5410843c9a8f257e425a438586c25a321aac0bd24cd0d1e1b98ae0859f6114219427986e60c7a0c4c727031109be9208929124e2484419884724ba09bcaa540b7928224cc1ac94af25e648fa048c763049e19c4158864d24821c1cb36892928063b54419929711d21b4c39081f3264651ec8e3869f016e0f24048913681ff0d1c1678d0d06fa370407f92ef0cd103fe1aa834707f60d1c1be8dc1059e34345588bd506aa196c2d68d7704f2368465c8b4b01fe5b7c1c243fb9b560b3c686837d1b821c14be98cb886ab0b3c6868355068d0e162a7863a8663003c198437d801e0b3c686834706aa50446d98b4b2a122f5465c8c071e050b3e04f82cf1b820df45ea863319710df65a582cf1b820d1c034944d1aee035c65c42cf80760e145a5428386464662123c5e5098908d659e837715fa2ccc2808b1083ff0084334403fa132501420c804e807700ec007879f007e03aa077c669160e404417680ef163501f657f8d5f162500ee007926b0076003c95a403b80fa00ec0ff8b5480fb00ec00788a71df610a41768ad916ce2cec5a4857500fa235c5008b0680fb109c33e8d9280db2d542a78b2a8077003c935817d001e01f411a81d929ee0b3ca8a806d048e0084851803a846b003c2b441ff801e1e843d186ed278901f6007926b001e01f20bec0bd001e23ac21a80f48287003c11a8568817b003c2b48143007e0e1439a949506fa1ccc396817d0972131c1fd8323294e02f20bec00f0ac9050e01f8385070603d600781fe81a703d4584403f801e4af4396817d007e577cb7a403f8e6605f493786ef08521004069800f0e5a1cd4b7d8143294e00fc8ce903d22660a0c564417d88021cd400784bb08520df4399872d293a3f5ca4a801302fa0abc10d417d8026501c0be907a8977) (ReplayFast.packedGroup 6 0x5b3c17e847f06c21dbc9c48bef0182249c08f884729860d8c0f78ded01a22ddc0bb81d30702061405a98e7085a4ca401e81a481a305ec33480b501a103065fe82fd08fe3394b6797fa816b06141c0827705fa0d8455e8abb065a11fc04f938902ee074c493892d2d36639c67283232d9e211c43a86e905a6530c25a8fd71c2a430c1d68a9903e2047c08191111bda38fcad780c3053e00cc02383af29d2203c0429000807f02d400980c103ae07641b08023033e0674074846709e20f0401f8685055e2b3201fc019165a0d8401f80f9017a12e4362850d0b8a3f3c59440f98c8a193c35f825d165103a631a928730ae4a9c263825d25cd03060cc834f033a006401f854f28fa24a442e85650936174c8ac40b58396006401f82ad06c2030405a854f28fa24b443a83ad07520da401d80a324121cf490686b90ac903061b08023098203e40eb819f08ce283c3ba915e816b00645968361055a072c05a892d10ea0eb418d8ae4816b0064bf78b2c814702d45bb8361276a03fc0518b570182531c49987cf26d22d849e08b2d0caa1ddc383809e818303fc9da823101470d842ac813101fa153c596865f08522d84327870526d201f4acf89290d0610acb82861d267620cc0518ef2816b01fc5bb80ed16ae04c42b3807f16ee03b45ab8131013e072c0ec80e908da03043908673027e08dc59680b50a7e06740c78369032104fe3838361163a5144b3a40e986c22ddc0748943161104c626084b9165a4b5407b40bd80fa0d8407b80672c1224a44938921267620cc90e80bd01f7156c25b40bd919e211c1b08b4f15ee02f407d8b650cb61c542238b0c81f72bdc39c96d309b21bfc1b090b316da19fc88087410b8a03ec08f84b5161902f657b87392da613042148b6521662db433f91010cbe1bfc1b087410b8a1b04156813080fb03dc297836100ce0f9c00c807d2c121c749d289271242211c90e95e5166210a45b28af71c322c3203ec0670a5e0f9c5bb872325aa19e4596959f08521c145b040678d02006401d8ddd001e02f40338369007e1bfc1b09609124e24b4467887500fa155c9d2813f0106197c260978715f104fe00c800f007e02f46ee806700fa155c9d28d5f15f610a41088116817b0064007803f1bba0df42ab8067163a133c1b08b090c261c145b08429165a153ca21947c80cf003c01f8ddd017a23ac069800f06c202f4475803b06d21d8437f9609124e529c191806706ae3e242678ac71d762b22099c7390a5e00fc00781670402498409986450caa193c598813f16c9059e39c871901da1e6407b867903065ba445a834f294e0da49528935126624ec4238851119e1f3c43a83a7074a5fbc1cc835304e60b54a3c87030faa599c80e8521008504fe26083d531a504ce1b086ff0eee249c0078167027e04cc32d8715161a111c57b413fa75e04fa099c0f70266136c49388cf108e24a446d86ff06c2003c5a798d916da19fc58683192ca217140f68adf04b649f407d811f096a2bda0f6d7e51619059e1b086ff0eee248490e80f70cf212dc9179413027e089a099c921243a003c5b28f6f2e9e2d12066c6ff007e0d840078b5b0e32033407b86790cae5564a0140cd8cae00fc0078b5b0dfe0d843bb8921243a03345a194170975033601f800f16b60d8437f8777124248744968875124e233c4288166807f06d4066803f03da04cc07b9261042e0d545ad86550dfe0d843bb892d10ea248490e8927119e21445a1816792ca0b6c580413383da033401f81b50266059c10bcb151abe2c020b3c1b5019a00fc0f681330dfe059c5ad803b017a23ac1b48b0115a60c641ab41678caa19e4712811a826704cc3c586790caa085c33c87190caa1bfcc678b1282671e2c0b38132842f157408d41ed819a10fc01f80b50ad206740ccc3610045046e1b0824a807f033421f81b50672498409f83990196080407b86791ede24dc01f862d0cb606042b998131ef20c5201fc1990cfe0e64065820101ee3dbc49b889b126619e421084ab0eda1d8c21f85a7007e06042b98651064a093432184392c360fd408d86c3053a2aba08dc0cb040219e43b185731ede24cc2108651064a24dc99d811b0b8a1ae4c4282630025046e7c8811a807f032c10086792ada60042f2849b099212041ec811b309e1b8411c83c306a6085c01f82972c9106661cc80cb040203dc7b7893711b6226c4998679084212ac3b68763062615d450e920f07ba172490985c5093612140c094fd22be196c3218715288a1a148fd836508960a02066c1b50332091419c865f09824ebcc6980cd07320f0407b81ed278206020f6c0cb04023dbc49b88db26761c04c6c83130cfe56742e29736833306d40cc9893164d066637f81ed0456197c11684c1085e5e3c05183610046066421e972915bd08ae0f68b3130d602f457d8d5f010507b693081ed01ee5fbc490921d1ede04fc31d41ed81ee130432f978f29a24ebcc6993f9155d06d61a28b5703da2cb432f822d098210bc9d780cd16ee06d4a6389330f9e4da49818b6083db2d5c0b381b500462ddc1a28655087e619407b81ed0cf20d14ba7809f01fe4ed41ff41b586c20d12065c03b036a032c0be8388836b003c0ee80ea8197006406541118ae606d2065c0cb062a02f4c3540cb801e41d419680f7046a09141a280cb001e044411540cb9bba)) (q (ReplayFast.packedGroup 6 0x4a7c2e2800300ba04540e88c211a1633fc49887070d7904569e0928b27724a7c2e280030ec2195c1298115189231546338c3f0aea19d44988427246d045632b811f0b2a07bc38382d705e901761ad933480070bb408b829902620454001800f0536048c27d8381058662f43928373126a477442881d302ee0c9c87a90c900ba51e208bc003001e0a6c1b78123022e0b0a098c003001e0a6c09882c2800715a408a800303b20cd2001c2ed027e0a6c33480030586048c1b991e5070212c209fc1430229048e091828b022a04fc15f855b02860a6a09fc2ed24d604540bd8731027e0a6c161832705aa0c44a0b84790be204b4894413f822a003c9cf412381da0456161811505da048c200829a82470b14091828b0ab20454176872b03a605dc098827700d20e04b4d82bf064e0b4c377867911b2109c1888373126e24d444d8851124a0c1c101812d037e02c424283d907ba09fc22485c082630af4319832682471d8c08a832d05da0b14395818b28aa5e0c15e82510f3219ec3cb82c9086e0afc49b824f1ece5bda08ac115058a0a6c0988123053104c62ac855d0516498415f412386f2045ec5188e4822b0bb431282bf05320b14007950928220af4237827e81f3179ca0496d727f256b43fd40a381460d12067c27508c20cfa018c11f17dd00b62468031005200b43f484a3022a033a074c00f06a9031634180c507d901be1c081772d361bbc37c86e931ce0614064806e81bf0f840fa82748193074cc238033012f0ef428a406fa8aa0e0401d841700de5cd430681772d36639c04b80e901f20f8418b82750522023e26781f880df01a4037808f28aa5cd430681772d360e04c73809705a61ba41a7825b0192037c38281171876035c60441178e0a0d3c0989369194624a4493892103ea4cec423921d2d220bc47b785c5061e4f846848cb081bf007406f8c5081930d3c064801d022e037ec5e831101bd045e61792d5187903261a7869301926164c5e40c98192301496a8c0281930d3c9b48927108e24a499d870523ea0d8c2e2831b01924b5411240c9861e0d3c64785b90c723424650406f811e1e34a2a97350c1a05dcb4d838131ce025c169834f04b601bc09180c90ab6156408b8131191e328403f854f15223c72098c373062201e49b482ad124e43144288a2a822f156c00e92dd1a760dcc188807f0a9e0a0a064c1770702639c091806f0e0e023ca2a97350c1a5a6c04b80c9003a035c6bd40c982ee01bcb9a969b0df20b4c374834f0e0e4da40db892680df023cb9a860d02ee5a6c1c098e7012e195ca2a834f04b606143b780c9181231441b98705258a035c6298c3b00de20f402a86b3260d032604794552e6a18340bb969b0702639c04b81850ab615640648123022e30f2064c1c9019230e208bc55b0f1a5a6c169838131ce048c6028c290e4a153c03f83731dce0c8c54885392179023eb9a860d02ee5a6c1c098e7012e1d84a2a86ef05a61a140c2808f059a05440ad8117027e304c0988c64827f023c34281772d361bbc166945502a20e04c73860d05a65cd404b81850ec2056c08b814b124e211c09f834f0e0e0bcc08f81d320e5056e27d8557099e07240648caf188a07e46c5408fae6a18340bb969b0702639c04b9455011e24840a581dd069e05449b48c6521f235720a5d7350c1a05dcb4d838131ce025c32b945505a610040a8811700fe0d3cb04803c8247096c0c2876f055220f406486b32755023e95f97350c1a05dcb4d838131ce025ca2a808f03ba1d840a884cf272230dc0fe8d5c811f5154b9a860d02ee5a6c1c098e7012e0b4c1a7825b030a0cb42008151022e04fc0478c130246334a047c2d302a2045c32b8151109a4afc169834f0262319454d8a971aba1c1c2a792c30efa4e3c8b58929124e1b5426b84d52bf220cc423830905e2080c0f890c5101e0ab4042c085011e09c2098c1510df21ba41a78705026230dcc758927119e01fc04f96510b8a51b408a9915308d04fe03f96ce82630d3c188812385a623441e08a92822f18ec6278cbd1b5e153caae40f989f603e408b40978dde1ba41c0868504b644ec69f865b255610ec85b8097076e0aaa08bc60d047a196413d87230ec605dcb4d86ef05a61ba41c0868509f6515403483b5063a101426784251ede24dc49a84910b0a0f1469f811681f30dcc0bb969b05a65cd41a7838104b603e406f88e5024601a420240f98032227a074c2e301f203a41cb40f985c609b431983b081d30ec40bb9735030a096cb4d8381069e0b4c13683110762037c9178679039203241c340df86e624d449d885110ea289c1d28203055a4312068c53528ad00d6c1994810cd100565ed9245139a2dca006c1ab002a003400882e9006a0ba47f34035872600d47f240c18196080201ac26b21990056006839507363fcc06f8035002a008c00880c102c222cc62b912722c2012c114832302821ce427d815b02b20bba060c00d072a0e6c0118011210a0344060916081a31d4c19140c1829600341ca839b1fe6037c0e68817102a00d40ad9081291e08a488395ad224d003606080d10742470c01190031f26039400881ab02ca315c8e282330416090419593ff0e9213ac8e091bd02b20032068d1530022115cad591a7041503067f490d504d243aa05ac03d19ca0bf469a847f0dbd00f604f8ce505aa) (q (ReplayFast.packedGroup 6 0x44a051c7072ed501ee1b08266805f09dc017400986a2002203bc3611fb101b61b092c480bf028c0ff405d86da01da02cc459018101361b08454805b03c401640358e4637e2011c3612c11005633692af126e23a494b82890c2e0a1c05882770d265e8c02c400b8e5241da004c37326ad000e00a800300120134011800b006a32a40e98069173a19ec02e8cb70c625e0464c405d806a002c0268023001232a40348b9d0cf61e440e98003282e5e046068cd519321c8429f403580160174670400b8016017402680230012365c0348bf906e2000c639870706220d5a005c03500be002c00180091b0a1c141b08117187e249c16a8311108e0d8a02fc04d004605dc0048725002a14bc0018d3d0caa153c02f8bc507020614b4d8c3f31ce11d437486ef0e0e0dcc064945d28bd017e00180150a9e19543e68361292d00d6026802300d21c9400a8003006a0d8402f8b8718ce5f7433d9417126631243e7863126d204c202fc37300060d8439280150e0e0b5402f806d126a211c42883c880db4a94be78949282e2f4a02fc3610ec2133c2ac8f6903aa24d449089ee806b00d4339801500060d841b98eb900be3124318813080bf163c49a8851108e0dcc1b087250e0e0b54a3c84b50c1257e201ac003009a19cc011806902ee074c392876f09b249ac2b3978102f61cc47188f9f091a0b4c0e2830d06d22eec29f8b868047017402680090006017c0118d3119fe505c0e88c870ce61c840e997811842020c1b9853e8047017c011817b1cce047c01a800900060d841b7806d19523034a0b870705ae06c466a406d802a000c4f38f171356153c098403580ba000c670803501ea31cc5348311124e1c1ca48405f8006013402e81d30012005402f8d3119fe342c2ac83610ace03f4257854f0105017e02e8003002a017c6de8c730e0e463c670405f809a074c02f80030ace12bc00a806d0c76153c4d58cb680db0dbc00180150ab24b5a02fc05d0012005429780031b2e02b46ba836f25ad01761af804d801203dc02680e9188e03ba026c05d000601343838af080bb195c001404d96e6002407b804d1692505c5b387210ce6000c1b0940306e62c1a026c00306c22dcc00480f7002a14bc2ac80fd00da4edc5af936900ba248201ac00306b231ca004c46d00f60134004800f02f603d449092bf24ba07ec00a852f00061d8402f8dbd015a133c9c8803518e607e4670405f8ede000c7cf8e6719c20b4c08f811918e500260268009004649ac02f40f5802a000ca4c93690245017e56c81dd16e5008e03d827d0045013600a855b0cf2013403d800325aa017c3918725196d017e00186572b3e04043838130809b19e400a855b0006195c08d8009009a19a4236870f1c6228cc02f81d30ace4fc403a8fd3208e342202fce3108da1c3c9f8928f001628cc09c800303a6159c149853b173a2e1406b404d8006017c0058b5f0e0a035c58340098012093c33e8015084e000c07a804d027e0d8452588bb022904fe00480f5009a11b400a852f06be02b433e8003084e1c8c32b83752f7e1b2c386404d802a0d7c12780030cae1d846de84cf06c233843958c73009a07e4091c54f006903d613b82c90012000c00a8427169241ec2ab812301ea2dca091c6570e463d9c3864009802a109c00187610012017c0058b5f318224a45d7400980060d84b98814502460f04733811f0011048e9f8870f0289002624d824f0cfa000c32b8015084e1d8445d80090fbe492c448892922b24904098411986222fba01acd69001637a200ac0150cd2059409f8003006a367c08c85011a29046601a8a7b02ca367c00180150cd21bfc09f83610296249c490892d10a2233c90e887505b605f46ea403582320874196818b05ba000c00a86690dfe060cb7488b5069e0da408b8921243a00d45b94119aa26005411194a4802b059400a8167169100560b3813f0e56000c1b0815b002a0cb40c5926102322dccc5e984906e624cc3e7936916be002c595853f15e10466387872d0231005600a872d0246056a00ac16702b6059409f800316e62c6c26d8361002a078a0b3d51302b7000c1b08b5502b63454634813f1baa0dcc6ea815b1a2a2d540b28d9f027e000c62a87070296249c4908851243a24947b487cd040651742718bdc82b72d541af815a82cb03b45aa80ed02ce063c62a80ed02ce37540b2813f00061c1c03c80d7055a20f46bf418f81da04fc6ea8bdd0c6631520b3c16501da04fcbd084e917ba1a1c62a8dc922d250f20b2c14301da3454076815b9baa04fc00189e718a904fe09f8cc28297000c9b487771b8a19540058d4e827f544c58341319862002c62f4123801e37f208bd3890005045631d800b1b5101ee1b0800280bb4874c5e8b0680173e1c02e842b0b2a4a7c121812b0015017694f805d2772045403d82c70336073a08ac595253e090c1ea860b1f22165494f824303463c32056d45d022901769dc83d127820174a2e80ad07be5aca08ad6b11b2d0176001836100ba165494f90f727824a2c9dc85c5000604546248c5518ce30fc2138575126219d457888d702ee5a6c6c98b86822b000c32b80030e0e0f4494593b9253e171408a88d7126602b41ef81171b7a48446d841178006045c6cb8b6f1b19045e4988f6f1be902b694f82e702ca02b416341158e0e561202ed28b2772) (ReplayFast.packedGroup 6 0x171418d90b3125a21d41b081e901920c8c2b381cb075a0ab402d8191028a066c078815d29d20184594409583de077202cc4a700a204a428f84ee8007000c0c0835300b209cc06087250ec6044202cc2730d9a02e4001818100b2032c1a980c106e61c941888019068a528c18980db09f604cc07e9417067224d404a84d710a2233ca24947930e21d0206dc399099e04cc19c40b986a602e4060400386a6030400180b9acfe09ca001c05906a6000c13940a58ce60c6449a8851126e236c1b98725061616bc09683d90a2d000e06083730e4a100c1fc82d506225f2c1ae83650006080cad693490306213c4288855068a2114438891b0e060bc41d283a71382599c0f980b88007096c18880f101820dcc0528345020e21c449a83a5255e0ab4189800301b60592083c0f1190903f606580c106e623949578107012a505c18940a581fa096c07880c1027e0c4c3399607055a000c06d81c880b30d4c06083730e4a100c18a8059256224dc499893b106623a491d887501490126930804880b303041a9831508a601640e783130ce6608a0fec64904021d940fe804b061e0d8410489fd04220c446278c27231e0dac365870518ca4e0c636866b269a094c19788610a9e0864479421193fa1c3c3b28c8d182632f4a7a8707099e249cb8e8cdb0e5e4e0c3ad801d0b8a12b2104c20104124bbc1b08c7f18021c8c2ac87070dc908261b0820106e6568cb2989330e0a1f3c2bf854f014d08060fe951302a24a640f8866d06c207fc18896530a82306a0ffcc81181229fc65841fd80960c3c1ef41f184ce0c441da404b809607c4a5341fb869e12920f8d6cf0882544c9f081f903e24b542dc81d324d6159c09280c883f3074c935812501ca159a0f8c89f18060c6c64d4003b0ea000a0bec69302f904ce0998002817b02f4001406780ce000a01fc03f00050336066800280df01bc00141b5836a000a0f6c429000501f603e800283d308dc00141e3848e000a0eed3290005075634984b0805f1a4c017416d8d2605b203ac69300e905760ae80028033006400140db81b6000a0e7c5eb0005072617c8002837f403c001407f80fe000a038c071000506de349956a83635a0c00141ad8d2612220d5c6932591068e12e8002833f1a4c2fc419b9bbe000a0ccd2b7000506462478002831f1a4cc0f418b8d26238a0c1cdad000505ee1f5800282e30b4400141678d26121a0b2d4710005056e6ee80028297490c0014145aace000a09fd35f000504c62f28002824b1a4c0bd41238bde000a08dc5ed000504663dc8002822f1ad400141158d62000a089c6af00050436354800282031a9c00140fd8d0a000a07ac683000503c632d800281df1a4c30240e58982000a064c4b9000503162648002813b1a4c0f4405b8d82000a025c35f294d006e072800780b6086c018836106d201ac493892d119e21d41d283a705720ad400389811306027c5bd86ff2ca206b4a31400780b60da40188361043601ac4968875074a0ad415c83a7124e233c42884010e0e001c0ac81cd102620543fc809d0096006c5cf8987024a279200dc851108e1c94a3c801b0969027601e89a3134a2e8c0929666800f00c4383805b06d20d84003821b00d624b443a83a5055a248490e8927119e211c200809d007a518c5d1409d8e0e4abc04e8b9f0e320f5a04ec0d705aa27045e3836317e22fa425c94708097012c492898880b700c4035821b00b501aebf78d4c80b7001c03596fb11da0ab401883612d6a074c2008177125a21d41d280f30ace1aec02d406b80d6074c064406b82ee639c0e980070ede01ac0e1813b038a03142b3939504c2027493a40c589720312035c06b03a612f4003406b800e00c40bb98e72d6a1004078847f17c62f645e5908d0aae2efc077865f098261042e2806b1bbe0d32078d6b503a605dc5e081c3038a436c0b08fbb2d5d03be01e8b8d17b2043438e93bb2a822fb2018c03101cb0064003403182ee00c4b1283a2806300c420082e480630bfc1e583e300620e5c1ce831f01a31564381831b0e3a0d741b998bd128651240c989350a420ad4072862b0a1d00c6003876f24be0c7c1728177073a00c47cf832305fe05c41d181d301a2156c25e82ea81a30c443b198bd236a43047c180d080630e741ae8007006201fc17f4031863e0e74188800724be0b9413c81770e720c8c0b883a300620cdc8cc90bd0a66466a018d0bb232214cc8c94007800605f400380ef05c9001e001817d006211ec0bd80f50cda03c4152817731ce074c00385670f2a126c87840f58ede2e8c7cf8e6705a6047c08c8b8c806303c40be80fd01ea247c0bd870f02ee2e3423a8ba309e60b54188803081fb05f417280f501de000a07ac00301ea2e04b3f8b9481eb03c40bb98e70412000c33680f50e0e2e145c1863127762dfa07ac00303a619b409340f181e20da400180f5069e074c07e83cb07c60c7c02b95a281fb19b407e8b7b0e0e049a07ed5a32cfe26044c1805681eb05dca92800301e20da4b74800701df0c7cb3f839c800f0d84003843f01de594c38280a681df26244c38b9700ae602c97b92af212d001e1b086490cda001c5bd8b9717221c1c31892d500da03bc5ca4007aca6568c383893317062dfc3e7800681e305f41b4800305ca2e8c0518b8c81df2e4ca0b8b9a81930c8c7eb40ad85be)))) (q (q (ReplayFast.packedGroup 6 0x4943878e311cce4f6426c84ef028603b439c816127962414b148f5500e6315c2b3849b2926009c249846d2c0a04f402281bb067a024c00640458c9a13ec0e581c522460da400d8671008a054415d869f11ee4874ad192af2521011602282bb008f45fc8be8533216901160ac8065115a20540e682b3206203648178533203501061af8002804b048c08d8024807f020c16b8a5a807b09f479b403b83a6000a01cc003000f01bc00340378cda21cc43688e9243a1a7c917844e8047070c00140178e6238c438794c1002e4fc41de85672f020e342fe95c4802f1cc47cf8e3129822a4c9478fd30862130c2b340138576004c075847b00760da400b802302ee000a011c0ef279603ac12d87590699005e01d83690576004c07793cb01d605f423d864d069e0cb40258f8d1f12000c0c281772d36430cc7382d30dde480c889801706e600f438f802304ea1c0c28d8151006e00e44788eef106605540428120807314e48dd40378e063e247c6834f096a41b4421819d1d7e14d40f040238e3e00e402580ef05761934035865d19d624a4493892d1066211c467890910ea3aa43a08109075a171411785dd1cae02140b58121101612d44ed8c6d18ca00dc3eb868b0b7603547fb40178576004c07793cb009603ac23d834f0076000c0bb969b2406444c16990c3030a3e240be802f065a005c1bf8c13062e00fc4348bef0282201caf79092802f000c0258369002e0c0413d8ed90046021a00bc66d007203ac23d81772d361bbc16986e900960aec00980ef2796430c7c48f8d0c9a01ac32e95971eb2249c496840f045e21d41d68017212601041528045013e302438c80ab049501163368f59057624b443a83ad17de039c063403f82ee5a6c16986e906d2639c0c2804b02fa0aec1a7832d06fe304c01e831710ce07d40358ceb17de202c00e892919b6040c345832902d6011c6578255193e19bc765403b88f60aec009800301de4f2c0758381233a05dc02587592d35008eb3f82bb002603bc9e580eb08f61934336800302ee5a6c37486ef24061d6402583010e061c64aba814d0b8a0f149fd859f0b421a2c31683cf082616ec0568ff70152061a010c66d2c8a0ea41d2817f2261003e9f8856709365402001c00300461974010836100d6249c423800f013e00fc9aa8b0905aa530c54c81ef16c204c40ee400f80760114010802300b6012400180230cae003c01080608093000c011806b124e233c88095470b8a211c32e802106c251cc024804f161a530c70c81ef03ba2d92027c0230042003c001806b026601f4490921d0ede1974bf58559277e62f45648afb04b6052a024c003004601ac49388cf2202488caa3841110a22d3c57f837305aa01e4a3b80bb1ff1011601d8003004601ac49688751242487449388cf10a2197457b894f0e32012c57087410b1e035c16d85c526e500ee007800300461974024803b06d20e0c0228ac680930084011805b00760c6c001802300d6249c007865d06d20e0c1ab840b159101160258356801f017c007805f00462c740108003008a2c4c076807d15c6016c32b94170179011602f8023163a0084022855d0ab203dc930807c808b000c02f8023163a29343c685711ed1008e00c802180060d843b0809502fa008457b870729ea249c490884710a24afc58693dd298612d416a831115be07bc08f80231cce4cdc7108b4f008a0544266872b0d223694a27959316ca2db42ca96d71662080c2a793911f920c22011c003012a05f40108af70e0e0d84a7a8927108e2c34a6181ef0622233c5bb812502f20c8cb388b650b2a0eec59840218042008c37b402180920084001836115c21c1c37281db044d0126011866d00061b24acb40238042000c1b085c5004601241b9837500c61c1c37287170e461c8457f84d90e1e1d6c5648b0500e63d54279853b009d018e1a380498046000c1b0869d30661c1c4a8894f00ad008e2e28021012a018c024802300060d8438397cd2ca61c8c57f4049812a00842e2806300920d1a031c76f0e623e7c519870f00c63542024c00329ea248490e837306d2012457f980b1601012649180948047008404a817d03b60124288402180060d84010929d06e62b8400186490042008c4968875024a0c6c2b481cb03650256001805f15c653d4490921d15f25a74007c00f164101f6066800280e31c3c092406785ae1c1c1b0836f0319017e196805f001f003c075405f8006017c9778af700064bbc15d81e51619017e001801900be043c03380f70b5a2c32033c0670006006402f97ef1242497490e810f06c2505c0388227317101c600c817300bd019e033832d012a2bba033c06700064b942ba85a504a60d843b091f305762bdca7a826f2d8a24a40f78b6510661654b5489471661019e00192e50b4a00640b9803f8006195c5b48067163a4b945bb800f02b606d407f803f00e201f2033c0b900bd016e02d80668173003c95e80d280cf000c32b805f001e019c07580e901ed016e02d80032482249c423836101722d7470c8b04817303c438a84471609025600192411242497407581d118de003c5b6405b80b603ac00780032482249c467871b2a8e1714859892124ba487404a8c6f0b1e2be204ac00316422d9404a826e80b7000c32b805b00c304cc05e80cc80b703d43b780032482249c467871b2a8e) (q (ReplayFast.packedGroup 6 0x514c5cb97cf001e1c8ca0b8bcc8027004cb6f801500d2544c1af81510cda0d8432481e7143207fcb4e8725126e24ec29f88e910ea26ec4de8c1b24b600840fe824d055a5f84029401380d2544c1af81510652079c00786c90e0e4ac4499923b18124d3460d400f86c21924b29806d198100060008013003601a4b6f802306c2192400a854f0ef624a442e81d3001e03aa011c36106be1924b6f80150a9e1dec490925d124e214403481d3004607dc0b4969f123a0da4096805700661b4cbbf94791919015e1af89fd06c219243bd892710a20d7c609872b03fa0c1a019c361099e19242a7877b124249743b087072b26552c646402380d232f49a68d108037004c1af8caf00260d7c000801b124e3114383892124ba211c1b0934d096a341408f93012fb1006ea7a8c448027004c00d866d03a60d8415d805d0acd006e33683610c92006cb4e872506e624d4a0188510d9e1c1cc4b89b500ad006e9778c7c80270004b9a801300025f6437c86ef0dd205dc1c098e703a65d9c0c2876f024a5cc40cf9847004600cc04b94610b56156486d400183a6000400d82b300c60dd4982806680c7000400d835f03a6159c159867106c2126c02e80770e0e311202ec49b095e23142a7801480030d7c1b0806300022f2c15d907d00e100060318073056619c41b0864904ae134c1b6805d107621bc47c90212ec60a341d4869f0d3603740ab840f039a125c40880010fd501ce159867103a60d7c61385670e0e126c03b40638b520aec031806709365cc2031c2bb0b52018a038c0af002a153c13e915c80cf19b4324979900ee23dc364953880c719b40e983610c9201842b3849b00ee1adc34f406180360412007c071001d015621383da809f010402783f324c20a4433882e50cd60b2c30e82e1062e505c17184cf0e5609d423883170132274c42f885113224d241f0820314d9013e001804f02d20104170809903a609d42b39489093611ac430404f8082000c18b82e101320b640e982750952013c15b8567123a126c096805508d6214a02ac31128f20c0c395872904060b8c97c82ca809f026400a9513052210943258148807f10842128294802b00fc00a8041054500fe0208015009e000c01f8c9e809f010400a8003009e327a01fc03f0106010400a8c370e0e0c44051835700de2efa027c03f010605dc020801506e22efc61b969b05aa0c4437486f930ce2fba01fc03f00820d8400a804f186e1c1c1428927108e015431d8e67086a327a02ac015008230dc38380032a2635548c78c9e809f006401fc041002a35b40878c9e802b000c01f89330f9e013c00c80150cba015201fc03f009e01bc00d867b06ea48bcbee940d0e4618ec03f8c9a80ab503c00a404f807e013c001805500be1ce4001803f0036005402792ff0f1a0d84c768921243a1f3425980911805017e0e981770ede096c1c0809d038a008ca7480bf034a159c7c081671c61013e027800280b70dd400d405982ee639c294969b04b6083c6b186270c5a02b40c380c32f52062a027c1d3007e013c1b481770e2a639c02d984700b1016e0278583002a1e3405384b280ab0494935404f8006544c027801506c2015434e97cd2ca615642ad87210c76325ca0b8c8e80ab00541b086c90e0e4ac44d889af00ad013e00a8c2d0e0e00541b09653192500fe0418015007e279c02780451859013e0418015007e279c228809f009e156431d807f0cda2aaa027c083007e0de400a8d25112d00fe01f808318060054383835914fe019c1b7863b1936592c3908c9700fe03b432494f51926228449088571722000c1948c8e802b08f43c687630e4a0dcc02a863b01da08fc001801504b26174213804f126e11cc94b805b00de001ca1c98c10442078c09b405bacfe08ea00ac0550c76016c00183730e4a505c11092a5126648ec02f8015049201a49a68082802b0dcc10382b30029017e1b980550c76016c392878d00064a94a0b822100fe0d2c23980a5040e001a02dc6730cf20884a0b825880ab01540019513047e0f1c0f5834b01a208ea02ac019047659fc11e404f926a214411e83730e4a08eca3c812d1465004622b8041009e00440fd841700360d8402d80650f9a24dc94b835d00f60d9ca1c842704ca63040f180e2809f115c017801a8023115c00d8011009e00be092802e809f05dc0e981c12a4a013c0d3810b00a9004622b804100be018400880632bce04d2031c50b0269004602f8041071e017c03193db2bbe53cc22b804100c20042032c36106ba09d2031c05f2bd6115c02081a900c306bc0e9962b0136324202fc4572e6a000a02dc36106ba09ea027c0c9036101260e08023017e0e2a023c78f24221c941e24045aa26000a016c129094d009e36e8a190b2200fa006c4d9039615a409296e51cce4f642b3870f09de1e24718810b0e72315c24d814301da13ec1909629008a00340de821f005a009c2468e11087e117c1678ef9010219341a7827d0036012407982b10d3e011c47c8065105e22ac991930f22350126024911b05763fd2024c7e7115a01941599166801b072c2b384d90ad20494b72870f09de1e2471883bd1cce0ba49ec810b0286071402491230ede097c7cf800d066e0b3a024c415027a6154853820f07ee5bb4ae24045a7b20ba40dd8177032a065c0dc82a11a3a082a006c1cb0ad2) (ReplayFast.packedGroup 6 0xa6020802880a30104032404f8082033a026c04101bd012602080b4808f01040a8403f8082084a01bc04108e100d60208468806701042f94031808200d2017c041021d00b602086d0805701041f040238082304a010c0411b6d007e02083168037010417e401780820b92009c04105c1003e0208274801b0104613400b808236ba004c01b0005001600c80018006544c0058001002e0d7c002800906ce0adc17581ad00a50026000800b002e0d7c1f995130012188c2138267001e0542004c017065a0d7c000800508b6002c1f99513001a004c1ce83cb07c60e8c172839f05ae0d4497b8721126e24d449d88e910a221d40108a7300110016000800b002e0d7c1f99513000a099c0a88253001f0d44a89802a800b0004005801706be0fcc1968005056e0134007862325720c72007c35f0002002c15b83670026077c17d40058002002c00b835f07e6074ca898427002649ac09280230ace00143f4849b0066003c2118029003e106caf2988f126d007e16582e303120f8200bc1d32a26002c000801f02fa005c15b8151084e003403083812fb2611c05685690047002c09292a10009005e000800b003e05f41f9817703a6544c0118381030a639cc2381c5016200b4017801704cd00be00580010ab6109c0098047126e226c5798485002a0f641df402d86ce59fc18e4023aa26002c0008061001a00fc011401faa26002c000839106660cfc213800d06be004c17081d10722156c908893b10ea24d4428893711361c84213866f080e0ee41889479025a14641a083dd0f8629cc09784851c7e0eaa005c00103a65e040058069009e0054222833f2cfe0ee2005c1d32f020054325801f07d2498420b800b0cda159c24d802d2f3223e447b921d2fba1b4cc5b402d83a65e040058015088a0182005c3e900020b94159926102a209d400a804f0c9605dc2318317062241f40ea80652dde0494127800b28621d2434487c880574ae41da401f87d24984000957d002a109413381510002005eb3f83b4800b004c00b81250e1e00149f8928f1c6100160098017024a1ce4002870f03a6544c00a835f00025114014801f0056171401682b705c60b2c027845d093a0f741c0805923ae43ec1cd9172805b1c3c009944500020d7c014802b01120fcc20d878f126e23a4be8835f002600041f9802908361e3c49d8875126a18ac49b88e900561714250849d0d2e0fc417d8387052a173c2e390bf0a1e058c226802d07025f64b9a8059260206847f2402d86ce0fc41c8804d06de0b5c010402b87e600ac20d92eb0f1d00ae15b82e305961274a93401f80020d7ca898029002e04940e980150c96004c24d801f0b8a1d4c54190db06d20e0452f804e8053101415b82e30aae054200fc075036e005c092870f003e10647c883210eb5007e03a81b7031e524c05f870f03a60c843ad8f712a16065c895401783a615bc00b8419003d005e549802c8027005c0098029014200ac935402dafb203aa015c68b024a1c3c39792a101c2085401684328053074c00b80130d160d7c01481250e1e1cbc29d80f9005e50b40af93f30062556c01584dd094e04ac21885671f0204940e9951300022a0c02f8049009e293c0cb84050ea23c1a018c70f03a613c467884ef1f0210c402880bf02ea0702017c70f27f20ef427884ef2ce64faca9a40298026352400f8415083a10647c89400803f063c3c1401780261cdc26c81d330de49ac2b3851502720494387853b27e2411c1498146802700041af83f3001a0b94175839d0062116c00983972fea0e8c97b893510a200260308351072e5fd41d1808b0ab6002418f4013aff20182006c01f0286007c26c97f5056619c413b8001005e1cdc00981d330de49ac09c813b024a159c718870f1cce126c1ec93f102da01543b783b3026a005c014834f234e4fac18781ab0ea6003403a929f219a0eb401b80de80ab53ac19982e107224bdc2ad95508027095c196801f2fea0acc338800124d60494009805300ae09ea029c40d06a2593c7ee837b03e2156c18e402f83a649ac2b381251c621c3c1de87e8803f0d7c00f8001005e002c13a836704da0a9c132402f892a0f1418b83b1063a15d450e876306ea11f4aa989370d2a492a005c31105aa0dc4338967f00160b2a00fc35f005e014c000801f00a9015e22b92b880ab0d9c31982b6803f000400f827504da3dbc49b88e91a260054945808c803f014c000801f0c660b8a00fc3112a260dc4159867100021cac02b80150c961274689801f11f623dc48183e507a60544428862b112a21d42ab954f00aa120c1d582050166143a02bc417251618cc0a8808f07c1014e13b800107620c741af83171ede24dc4748d13004700540ea808d00660492009c36d04ae1d9c19686710952013c13a891500662184bc283e080130dbc1a883ef11361c94004947919ba4482007d26b1c620492000c00f0002074c3378126801f00041af87050e0e003c32e801300460054019c3d10b2a4a7c1ea82430581008e0438c64802719bc24e854f02a5003e383870500020d7ca89815118125a7449b88e91a52029a000d51306be00040a88361001e004cc768921243a5a7465140138e0e30ea007c1d32a260d7c00081510c92004c00d800f0d921c1c958893711d22e0c98297988037016c2d4400f86c263b4490921d2d3a))) (q (ReplayFast.packedGroup 5 0x52012c3610419008600087070045007e00380ed0037002400bd26b0005003e000800700fe01342e28017001e1c644f28911243a5f7400d803f0002003c38c807f254a19e4245401b800200e200bc001000e005c019817b0246107c2b481170acd005e2e28036801700540fc8002800f01140008007009a1714005800f00520e1c33c81c70035002e00080070b8a005c01280ff001604c401089e5003e551a005c007002e009407f831b06c21c1c02685c5005a1ddc4938847119e2794aa3800b0dae3f3c14782f2805b183c327800b1ae2053c6ce40258002076406281190add005e0008007002e006e00c80fe802f001c012801b002d00962e289e500432924489401b86c2001c2e2801b00163f3c1e08cf0803700042e2813100421c6c3328040802f00040d18025001642cc0104007800e15a4000804d09f600bc022801b005a005400381d703b205c4aa2802523765434018831b23fe005c23b8348802f1c1c32a93a306c2011c00b959e80370004026800701d600bc0028d490ede0314089810125ea074c0bb81a50036000406284fb025204ac012950d09f6012c0a0811c805f001c00080e50ac9001e00380010232171400a804500121c1c0218723277e00bc01a404380020114004801502321714024871d0cc900be9df802e800f000408c85c50006544c00487070086001c027872302dd013ea89804f0011010e00080032a26002408c85c50086000ca8980010012046402685c514fe49044938921119e48744f28f6f1a01013e00081bf0087012438e8037a48229dc493403594fe199468b402f8002011c391802382de00e2009c00100250036000806b125a21d402580232f5a00bc003800c80230004004811900d6248492e921d0e325f740018007002203ec0268c1731e23012008c0010232001c004806b1242497460d98f118110026000800f0232002401a803f009e00dc02198bd126648ec008934d06850046025803f001e013c0218457317a24d446789c12cce104439289430022064a021c00f06020ee4c019480806f000400781190ab6000c01b848a8013002400140118e0621444239477008612d2004c00100a2005408c804b001e01bc00380090022014c19d97eb04cd014e007867b084a0abc12791390cb20e9443a858880230d3c008405180020394015404d8002000c01bc1d30192159a015d7310005007e38d80208037434c0d240178cf219cc6be4013801201bc001400f800a000400980f1003e006c01b83190e2a003c028844710e250c401c401380a20004015800f0e12007c16a804d0622530c6a58843002e49749a6800300de004a020c1ed0029) (q (ReplayFast.packedGroup 3 0x407280150096001c01d80032a26002c0d481a5069e047c00b80090e0e19543bb8927108e0bcc17b82d503de07740fa801c8017000c935800b000203943b781988017000408a810d01ca012c191827d08ae3ddc95940078002001c03f800f00920004007800700fe007c39283010002007c390800f000e01fc02685c50016004c920892912424cec90e91f500424bdc6c781311b0d008600080ed00fe1264001400b8002007c392800f000e03b403f8cc50002007c392800f000e01fc026800b06de02dc2ad8caa8017000403f8d0125aa002a00fc001001e001c076807f009a007c0108003004a340468b92d503f2) (ReplayFast.packedGroup 2 0x450036000c00380050002003404f4001800e027c32e8001000e027c0038045002203aa000c0010e32008a003c001003200ac01d80070012000c0bb80ea8013000c022800906c2000402280090e0e001c0b480e502ee009c00a8655018a012c3bb8927108e0bcc08f803c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36439 : (runProg 6 (evenMask 217) (s36439,get4 s36439 0) p36439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h32 h64 h78 h86 h90 h91 h96 h106 h108 h111 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R Z6838 u64 64),(R u1 Z4 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4366 u91 91),(R (R Z7834 u108 108) u111 111),(R (R Z916 u86 86) u90 90)⟩,⟨(R u4 Z1822 4),(R (R Z5313 u90 90) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2710,Z5871,Z2710,Z2710⟩⟩,⟨⟨Z175,Z3641,(R Z7226 u64 64),Z175⟩,⟨Z1141,Z4640,Z1141,Z1141⟩,⟨Z1998,(R Z5423 u91 91),Z1998,Z1998⟩,⟨(R u117 Z2834 117),Z6121,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3831,(R (R Z7487 u64 64) u111 111),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z4958 u15 15) u91 91),Z1358,Z1358⟩,⟨Z2193,Z5539,Z2193,Z2193⟩,⟨(R u57 Z2948 57),(R Z6333 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4189 u90 90),(R (R Z7681 u64 64) u108 108),(R u78 Z634 78)⟩,⟨Z1593,(R Z5199 u90 90),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5729,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3199,(R Z6514 u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,(R Z6945 u64 64),(R u65 Z25 65)⟩,⟨Z970,Z4420,Z970,Z970⟩,⟨(R u53 Z1874 53),(R Z5336 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),Z5970,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3691,Z7272,Z225⟩,⟨Z1176,Z4696,Z1176,Z1176⟩,⟨Z2046,(R Z5455 u91 91),Z2046,Z2046⟩,⟨(R Z2884 u64 64),Z6178,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3873,(R (R Z7565 u64 64) u111 111),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z4978 u15 15),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2250,Z5575,Z2250,Z2250⟩,⟨(R u57 Z3010 57),Z6374,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4248,(R Z7708 u110 110),(R u78 Z695 78)⟩,⟨(R u32 Z1620 32),(R Z5220 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2610,Z5793,Z2610,Z2610⟩,⟨(R Z3260 u111 111),(R Z6554 u110 110),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3543,(R Z7005 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z4512,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1925,(R Z5370 u90 90),Z1925,Z1925⟩,⟨(R u117 Z2751 117),(R Z6009 u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z316,Z3749,(R Z7350 u111 111),Z316⟩,⟨(R u32 Z1202 32),Z4729,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2070 112),(R Z5483 u91 91),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2908,(R Z6222 u111 111),Z2908,Z2908⟩⟩,⟨⟨(R Z543 u91 91),Z3926,Z7634,(R Z543 u91 91)⟩,⟨Z1485,(R Z5011 u15 15),Z1485,Z1485⟩,⟨Z2320,Z5661,Z2320,Z2320⟩,⟨(R Z3074 u64 64),Z6422,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4293 u90 90),(R Z7736 u108 108),(R Z753 u111 111)⟩,⟨Z1712,Z5259,Z1712,Z1712⟩,⟨Z2663,Z5815,Z2663,Z2663⟩,⟨Z3321,Z6646,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3594,(R Z7077 u108 108),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z4592,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,(R Z5405 u90 90),Z1966,Z1966⟩,⟨(R u117 Z2784 117),Z6069,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3794,Z7435,(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z4937 u15 15) u90 90) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R Z5505 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),Z6293,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4080 u15 15),Z7650,(R u68 Z580 68)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z5044 u15 15),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R (R Z2425 u15 15) u48 48),Z5700,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6470,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4321 u91 91),(R (R Z7791 u110 110) u111 111),(R u65 Z840 65)⟩,⟨Z1788,Z5290,Z1788,Z1788⟩,⟨Z2689,Z5855,Z2689,Z2689⟩,⟨Z3359,(R Z6745 u111 111),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3441,(R Z6852 u110 110),(R u1 Z8 1)⟩,⟨Z938,Z4385,(R (R (R Z7845 u64 64) u108 108) u110 110),Z938⟩,⟨(R u4 Z1833 4),(R (R Z5319 u90 90) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,Z5906,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z182 1),Z3647,Z7241,(R u1 Z182 1)⟩,⟨Z1151,Z4647,Z1151,Z1151⟩,⟨Z2007,(R Z5428 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2844 117),Z6137,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3837,Z7503,(R u1 Z405 1)⟩,⟨Z1365,(R (R Z4963 u15 15) u91 91),Z1365,Z1365⟩,⟨Z2198,Z5554,Z2198,Z2198⟩,⟨(R u57 Z2955 57),Z6341,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z641,(R Z4195 u91 91),(R (R Z7686 u64 64) u111 111),Z641⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5205 u90 90),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2579,Z5741,Z2579,Z2579⟩,⟨(R Z3208 u110 110),(R Z6529 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z6971,(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z4484,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),(R Z5352 u90 90),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2738 117),Z5978,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3725,(R (R Z7289 u64 64) u110 110),(R u78 Z256 78)⟩,⟨Z1180,Z4704,Z1180,Z1180⟩,⟨(R Z2054 u48 48),(R Z5460 u91 91),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2893,Z6186,Z2893,Z2893⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3877,Z7569,(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z4996 u15 15),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R Z2265 u42 42) u48 48),Z5579,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z3014 57),(R Z6386 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4256 u90 90) u91 91),(R Z7715 u111 111),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5226,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2634,Z5803,Z2634,Z2634⟩,⟨Z3292,(R Z6565 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3568,(R Z7019 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),Z4536,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R Z5386 u90 90),Z1937,Z1937⟩,⟨(R u53 Z2755 53),Z6029,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z327,Z3763,(R Z7367 u111 111),Z327⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z4922 u15 15) u91 91),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u112 Z2076 112),(R Z5487 u91 91),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2914 57),Z6237,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),Z3966,(R Z7638 u108 108),(R u4 Z548 4)⟩,⟨Z1497,(R Z5025 u15 15),Z1497,Z1497⟩,⟨(R (R Z2345 u110 110) u111 111),Z5677,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3085,Z6441,Z3085,Z3085⟩⟩,⟨⟨(R Z757 u111 111),(R Z4300 u90 90),(R Z7749 u108 108),(R Z757 u111 111)⟩,⟨(R Z1738 u42 42),Z5266,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2668,Z5828,Z2668,Z2668⟩,⟨Z3326,(R (R Z6673 u108 108) u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3609,(R Z7123 u108 108),(R u4 Z158 4)⟩,⟨(R u22 Z1090 22),Z4609,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z1975 u110 110),(R Z5409 u90 90),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2806,(R Z6081 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),Z3800,(R Z7443 u64 64),(R u4 Z353 4)⟩,⟨Z1300,(R (R Z4943 u15 15) u90 90),Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z5521,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z6301,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,(R Z4104 u15 15),(R Z7656 u110 110),Z599⟩,⟨Z1553,(R Z5048 u15 15),Z1553,Z1553⟩,⟨(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112),Z5704,(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6482 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4340 u91 91),(R (R Z7816 u64 64) u111 111),(R u65 Z851 65)⟩,⟨Z1797,Z5300,Z1797,Z1797⟩,⟨Z2695,Z5859,Z2695,Z2695⟩,⟨Z3376,Z6784,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,(R Z6900 u64 64),(R u1 Z14 1)⟩,⟨Z947,Z4404,Z947,Z947⟩,⟨(R u4 Z1838 4),(R (R Z5325 u90 90) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z5954,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3677,Z7246,(R u65 Z202 65)⟩,⟨Z1155,Z4681,Z1155,Z1155⟩,⟨(R Z2025 u111 111),(R Z5445 u91 91),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2848 117),(R Z6154 u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3858,Z7513,(R u65 Z422 65)⟩,⟨(R u32 Z1395 32),(R Z4968 u15 15),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2230,Z5558,Z2230,Z2230⟩,⟨(R u121 Z2977 121),Z6353,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4205,(R Z7693 u110 110),(R u78 Z680 78)⟩,⟨(R u32 Z1607 32),(R Z5210 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2585,Z5745,Z2585,Z2585⟩,⟨(R Z3233 u64 64),Z6534,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3530,(R Z6979 u111 111),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4500,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z5359 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z5986,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z3730,Z7332,Z281⟩,⟨(R u22 Z1186 22),Z4713,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2059,(R Z5473 u91 91),Z2059,Z2059⟩,⟨Z2899,Z6194,Z2899,Z2899⟩⟩,⟨⟨(R Z514 u15 15),Z3881,Z7586,(R Z514 u15 15)⟩,⟨Z1470,(R Z5001 u15 15),Z1470,Z1470⟩,⟨Z2296,Z5583,Z2296,Z2296⟩,⟨(R u121 Z3028 121),Z6401,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z734,(R Z4267 u90 90),(R (R Z7724 u108 108) u111 111),Z734⟩,⟨(R u1 Z1663 1),Z5231,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z5807,Z2645,Z2645⟩,⟨(R u112 Z3298 112),(R Z6613 u110 110),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3575,Z7025,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 (R u22 Z1030 22) 53),Z4544,(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,⟨Z1945,(R Z5391 u90 90),Z1945,Z1945⟩,⟨(R u53 Z2759 53),Z6041,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z332,Z3780,Z7423,Z332⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z4928 u15 15),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u57 Z2097 57),(R Z5497 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2919 57),Z6249,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4059 u15 15) u90 90),(R Z7642 u64 64),(R u4 Z557 4)⟩,⟨(R u32 Z1501 32),(R Z5030 u15 15),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z5684,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3093,Z6450,Z3093,Z3093⟩⟩,⟨⟨(R u78 Z786 78),(R Z4304 u90 90),(R (R Z7763 u110 110) u111 111),(R u78 Z786 78)⟩,⟨Z1750,Z5280,Z1750,Z1750⟩,⟨Z2674,Z5832,Z2674,Z2674⟩,⟨Z3337,(R (R Z6685 u64 64) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3616,(R Z7141 u110 110),(R u68 Z163 68)⟩,⟨(R u22 Z1100 22),Z4616,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1979,(R Z5413 u90 90),Z1979,Z1979⟩,⟨(R u53 Z2810 53),(R Z6098 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3808,(R Z7452 u64 64),(R u68 Z367 68)⟩,⟨Z1310,(R (R Z4948 u15 15) u90 90),Z1310,Z1310⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5527,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u121 Z2940 121),Z6309,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4109 u15 15),(R Z7666 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1558 32),(R Z5052 u15 15),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2507,Z5719,Z2507,Z2507⟩,⟨Z3158,(R Z6490 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u22 Z869 22),(R Z4353 u91 91),Z7821,(R u22 Z869 22)⟩,⟨Z1805,Z5304,Z1805,Z1805⟩,⟨Z2700,Z5863,Z2700,Z2700⟩,⟨Z3386,Z6818,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3473,(R Z6916 u64 64),(R u65 Z20 65)⟩,⟨Z966,Z4409,Z966,Z966⟩,⟨(R u68 Z1857 68),(R Z5331 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),Z5962,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3683,(R Z7254 u111 111),(R u65 Z212 65)⟩,⟨Z1161,Z4690,Z1161,Z1161⟩,⟨(R Z2029 u111 111),(R Z5450 u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2880 u64 64),Z6169,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z3862,(R Z7528 u111 111),(R u65 Z430 65)⟩,⟨(R u32 Z1401 32),(R Z4974 u15 15),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2238 u108 108) u111 111),Z5564,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u57 Z3000 57),Z6361,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4241,(R Z7701 u110 110),(R u78 Z686 78)⟩,⟨(R u32 Z1612 32),(R Z5216 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2602,Z5750,Z2602,Z2602⟩,⟨Z3244,Z6545,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3536,Z6986,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z4505,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),(R Z5364 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z5994,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z304,Z3738,(R Z7342 u64 64),Z304⟩,⟨(R u32 (R u22 Z1196 22) 32),Z4724,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R u112 Z2064 112),(R Z5478 u91 91),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2904,Z6206,Z2904,Z2904⟩⟩,⟨⟨Z526,Z3885,(R Z7602 u111 111),Z526⟩,⟨Z1476,(R Z5007 u15 15),Z1476,Z1476⟩,⟨Z2308,Z5654,Z2308,Z2308⟩,⟨Z3052,Z6409,Z3052,Z3052⟩⟩,⟨⟨Z742,(R Z4280 u90 90),(R (R Z7729 u64 64) u110 110),Z742⟩,⟨(R u65 Z1694 65),Z5249,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z5811,Z2658,Z2658⟩,⟨(R u112 Z3307 112),(R Z6633 u108 108),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3586,(R (R Z7031 u110 110) u111 111),(R u4 Z148 4)⟩,⟨(R u117 Z1062 117),Z4548,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,(R Z5395 u90 90),Z1954,Z1954⟩,⟨(R u53 (R u22 Z2763 22) 53),Z6049,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3787,(R Z7430 u110 110),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R Z4933 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5501 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2926 57),Z6270,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4064 u15 15) u91 91),Z7646,(R u4 Z564 4)⟩,⟨Z1507,(R Z5034 u15 15),Z1507,Z1507⟩,⟨Z2413,Z5695,Z2413,Z2413⟩,⟨(R Z3101 u108 108),Z6456,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4310 u90 90),(R Z7778 u110 110),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1765,Z5284,Z1765,Z1765⟩,⟨Z2679,Z5836,Z2679,Z2679⟩,⟨Z3352,(R Z6710 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3632,Z7191,(R u68 Z171 68)⟩,⟨Z1130,Z4632,Z1130,Z1130⟩,⟨Z1986,(R Z5417 u90 90),Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z6109,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3827,(R Z7467 u64 64),(R u68 Z377 68)⟩,⟨Z1343,(R (R Z4952 u15 15) u91 91),Z1343,Z1343⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5531,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u121 Z2944 121),Z6322,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4116 u15 15),Z7671,(R u78 Z629 78)⟩,⟨Z1566,(R Z5056 u15 15),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5723,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3181 u64 64),Z6498,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4359 u91 91),(R (R Z7827 u110 110) u111 111),(R (R Z911 u86 86) u90 90)⟩,⟨Z1815,Z5309,Z1815,Z1815⟩,⟨Z2705,Z5867,Z2705,Z2705⟩,⟨Z3413,(R Z6828 u64 64),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,Z6839,(R u1 Z5 1)⟩,⟨Z917,(R Z4368 u91 91),(R (R Z7837 u110 110) u111 111),Z917⟩,⟨(R u4 Z1825 4),(R (R Z5315 u90 90) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2713,Z5872,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z176 1),Z3642,Z7227,(R u1 Z176 1)⟩,⟨Z1146,Z4641,Z1146,Z1146⟩,⟨Z2001,(R Z5425 u91 91),Z2001,Z2001⟩,⟨(R u117 Z2835 117),Z6125,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3832,(R Z7500 u64 64),(R u1 Z392 1)⟩,⟨Z1362,(R (R Z4960 u15 15) u91 91),Z1362,Z1362⟩,⟨Z2194,Z5540,Z2194,Z2194⟩,⟨(R u57 Z2950 57),(R Z6334 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4191 u90 90),(R (R Z7682 u110 110) u111 111),(R u78 Z635 78)⟩,⟨Z1594,(R Z5200 u90 90),Z1594,Z1594⟩,⟨Z2560,Z5730,Z2560,Z2560⟩,⟨(R Z3205 u110 110),(R Z6521 u111 111),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3498,(R Z6958 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z4469,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1877 53),(R Z5337 u90 90),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2735 53),Z5973,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3692,(R Z7275 u111 111),Z228⟩,⟨Z1177,Z4697,Z1177,Z1177⟩,⟨(R Z2051 u48 48),(R Z5456 u91 91),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z2885 u64 64),Z6181,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z3874,(R Z7566 u64 64),(R Z464 u42 42)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z4991 u15 15),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2252,Z5576,Z2252,Z2252⟩,⟨(R u57 Z3011 57),Z6378,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4249,(R Z7711 u64 64),(R u78 Z699 78)⟩,⟨(R u32 Z1623 32),(R Z5221 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2611,Z5794,Z2611,Z2611⟩,⟨(R Z3261 u111 111),(R Z6557 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,Z7016,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z4520,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1926,(R Z5371 u90 90),Z1926,Z1926⟩,⟨(R u117 Z2752 117),(R Z6010 u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z321,Z3750,(R Z7352 u64 64),Z321⟩,⟨Z1215,Z4731,Z1215,Z1215⟩,⟨(R u112 Z2071 112),(R Z5484 u91 91),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2909,Z6225,Z2909,Z2909⟩⟩,⟨⟨(R Z544 u91 91),Z3938,Z7635,(R Z544 u91 91)⟩,⟨Z1487,(R Z5021 u15 15),Z1487,Z1487⟩,⟨Z2321,Z5674,Z2321,Z2321⟩,⟨(R Z3075 u64 64),Z6426,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4296 u90 90),(R Z7737 u110 110),(R Z754 u111 111)⟩,⟨Z1724,Z5260,Z1724,Z1724⟩,⟨Z2665,Z5816,Z2665,Z2665⟩,⟨Z3322,(R Z6650 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3595,Z7107,(R u4 Z154 4)⟩,⟨(R u22 Z1077 22),Z4604,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z1971 u110 110),(R Z5406 u90 90),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2785 117),Z6073,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3795,(R Z7439 u108 108),(R u4 Z347 4)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4938 u15 15) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 Z2123 121),(R Z5506 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),Z6294,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4088 u15 15),(R Z7651 u64 64),(R u68 Z583 68)⟩,⟨(R u22 Z1518 22),(R Z5045 u15 15),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u112 Z2500 112),Z5701,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6473 u108 108),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4324 u91 91),(R (R Z7793 u64 64) u110 110),(R u65 Z843 65)⟩,⟨Z1789,Z5291,Z1789,Z1789⟩,⟨Z2690,Z5856,Z2690,Z2690⟩,⟨Z3372,Z6767,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3443,(R Z6862 u64 64),(R u1 Z9 1)⟩,⟨Z940,Z4388,(R (R (R Z7850 u64 64) u110 110) u111 111),Z940⟩,⟨(R u4 Z1834 4),(R (R Z5321 u90 90) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,Z5910,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z186 1),Z3651,(R Z7243 u108 108),(R u1 Z186 1)⟩,⟨Z1152,Z4648,Z1152,Z1152⟩,⟨Z2009,(R Z5429 u91 91),Z2009,Z2009⟩,⟨(R u117 Z2845 117),Z6141,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3839,(R Z7509 u111 111),(R u65 Z415 65)⟩,⟨Z1366,(R (R Z4964 u15 15) u91 91),Z1366,Z1366⟩,⟨Z2202,Z5555,Z2202,Z2202⟩,⟨(R u121 Z2973 121),Z6342,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z644,(R Z4196 u91 91),(R Z7687 u64 64),Z644⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5206 u90 90),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2581,Z5742,Z2581,Z2581⟩,⟨(R Z3209 u110 110),(R Z6530 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,Z6972,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4489,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),(R Z5354 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2739 117),Z5981,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3726,(R Z7290 u111 111),(R u78 Z263 78)⟩,⟨Z1181,Z4705,Z1181,Z1181⟩,⟨(R Z2055 u48 48),(R Z5461 u91 91),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2895,Z6189,Z2895,Z2895⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3878,Z7576,(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z4998 u15 15),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2266 u42 42),Z5580,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3015 57),Z6393,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4257 u90 90),(R Z7717 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5227,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2635,Z5804,Z2635,Z2635⟩,⟨(R u112 Z3293 112),(R Z6598 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3570,Z7020,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1018,Z4538,Z1018,Z1018⟩,⟨Z1938,(R Z5387 u90 90),Z1938,Z1938⟩,⟨(R u53 Z2756 53),Z6033,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z328,Z3775,(R (R Z7396 u64 64) u111 111),Z328⟩,⟨(R Z1231 u86 86),(R Z4923 u15 15),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2079,(R Z5494 u91 91),Z2079,Z2079⟩,⟨(R u57 Z2916 57),Z6238,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4055 u15 15),(R Z7639 u110 110),(R u4 Z551 4)⟩,⟨Z1498,(R Z5026 u15 15),Z1498,Z1498⟩,⟨(R Z2346 u110 110),Z5678,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3087,Z6442,Z3087,Z3087⟩⟩,⟨⟨Z758,(R Z4301 u90 90),(R Z7751 u111 111),Z758⟩,⟨(R u106 Z1743 106),Z5267,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2671,Z5829,Z2671,Z2671⟩,⟨Z3331,(R (R Z6678 u108 108) u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,(R Z7124 u110 110),(R u68 Z160 68)⟩,⟨(R u22 Z1093 22),Z4612,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z1976 u110 110),(R Z5410 u90 90),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2807 53),(R Z6082 u108 108),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3801,Z7444,(R u68 Z361 68)⟩,⟨Z1302,(R (R Z4944 u15 15) u90 90),Z1302,Z1302⟩,⟨(R u106 Z2171 106),Z5523,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2936 121),Z6302,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4105 u15 15),(R Z7657 u111 111),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),(R Z5049 u15 15),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),Z5705,(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6485,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4345 u91 91),(R Z7818 u108 108),(R u65 Z854 65)⟩,⟨Z1799,Z5301,Z1799,Z1799⟩,⟨Z2697,Z5860,Z2697,Z2697⟩,⟨Z3382,Z6797,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,Z6910,(R u1 Z16 1)⟩,⟨Z950,Z4405,Z950,Z950⟩,⟨(R u68 Z1848 68),(R (R Z5326 u90 90) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2723 53),Z5957,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3679,(R Z7247 u64 64),(R u65 Z206 65)⟩,⟨Z1157,Z4685,Z1157,Z1157⟩,⟨Z2026,(R Z5446 u91 91),Z2026,Z2026⟩,⟨Z2859,(R Z6157 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),Z3859,(R Z7521 u64 64),(R u65 Z424 65)⟩,⟨Z1398,(R Z4970 u15 15),Z1398,Z1398⟩,⟨Z2235,Z5561,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6354,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4220,(R Z7694 u111 111),(R u78 Z681 78)⟩,⟨(R u32 Z1608 32),(R Z5211 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2598,Z5747,Z2598,Z2598⟩,⟨(R Z3234 u64 64),Z6536,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,Z6980,(R u65 Z34 65)⟩,⟨(R u4 Z989 4),Z4501,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R Z5360 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z5989,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z291,Z3732,Z7333,Z291⟩,⟨(R u32 Z1191 32),Z4716,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2060,(R Z5475 u91 91),Z2060,Z2060⟩,⟨Z2901,Z6197,Z2901,Z2901⟩⟩,⟨⟨(R Z515 u15 15),Z3882,(R Z7587 u64 64),(R Z515 u15 15)⟩,⟨Z1471,(R Z5003 u15 15),Z1471,Z1471⟩,⟨Z2299,Z5584,Z2299,Z2299⟩,⟨(R u121 Z3036 121),Z6402,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z736,(R Z4268 u90 90),(R (R Z7726 u64 64) u108 108),Z736⟩,⟨(R u1 Z1666 1),Z5232,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2647,Z5808,Z2647,Z2647⟩,⟨Z3301,(R Z6617 u111 111),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3577,(R Z7026 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z4545,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1947,(R Z5392 u90 90),Z1947,Z1947⟩,⟨(R u53 (R u22 Z2760 22) 53),Z6042,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨Z333,Z3783,Z7424,Z333⟩,⟨Z1235,(R Z4929 u15 15),Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R Z5498 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2920 57),Z6253,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4060 u15 15) u90 90),Z7643,(R u4 Z560 4)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z5031 u15 15),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z5685,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3096,Z6453,Z3096,Z3096⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4305 u90 90),(R (R Z7765 u64 64) u110 110),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u106 Z1752 106),Z5281,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2675,Z5833,Z2675,Z2675⟩,⟨Z3339,(R (R Z6686 u64 64) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3617,(R Z7151 u64 64),(R u68 Z168 68)⟩,⟨(R u22 Z1101 22),Z4617,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1981,(R Z5414 u90 90),Z1981,Z1981⟩,⟨(R u53 Z2817 53),Z6101,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3809,(R Z7457 u110 110),(R u68 Z371 68)⟩,⟨Z1311,(R (R Z4949 u15 15) u90 90),Z1311,Z1311⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5528,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u121 Z2941 121),Z6310,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4112 u15 15),Z7667,(R u78 Z626 78)⟩,⟨(R u32 Z1560 32),(R Z5053 u15 15),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5720,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3177,Z6493,Z3177,Z3177⟩⟩,⟨⟨(R u22 Z875 22),(R Z4355 u91 91),(R Z7822 u64 64),(R u22 Z875 22)⟩,⟨Z1808,Z5305,Z1808,Z1808⟩,⟨Z2701,Z5864,Z2701,Z2701⟩,⟨Z3388,Z6819,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z6920,(R u65 Z21 65)⟩,⟨(R Z967 u91 91),Z4412,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),(R Z5332 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z5965,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3684,(R Z7256 u64 64),(R u65 Z213 65)⟩,⟨Z1163,Z4691,Z1163,Z1163⟩,⟨Z2030,(R Z5451 u91 91),Z2030,Z2030⟩,⟨(R Z2881 u64 64),Z6173,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z3864,(R Z7530 u64 64),(R u65 Z431 65)⟩,⟨(R u32 Z1407 32),(R Z4975 u15 15),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2239 u108 108),Z5565,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3001 57),Z6362,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4244,(R Z7702 u111 111),(R u78 Z689 78)⟩,⟨(R u32 Z1614 32),(R Z5217 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2605,Z5752,Z2605,Z2605⟩,⟨Z3246,Z6546,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3538,(R Z6989 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z4507,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),(R Z5365 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z5997,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3739,Z7343,(R Z306 u15 15)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z4725,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R u112 Z2065 112),(R Z5479 u91 91),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2905,Z6210,Z2905,Z2905⟩⟩,⟨⟨Z532,Z3886,(R Z7604 u64 64),Z532⟩,⟨Z1478,(R Z5008 u15 15),Z1478,Z1478⟩,⟨Z2316,Z5657,Z2316,Z2316⟩,⟨Z3066,Z6410,Z3066,Z3066⟩⟩,⟨⟨Z743,(R Z4281 u90 90),(R (R Z7731 u64 64) u111 111),Z743⟩,⟨(R u65 Z1698 65),Z5254,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z5812,Z2660,Z2660⟩,⟨(R Z3312 u96 96),(R Z6634 u108 108),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3589,(R Z7034 u111 111),(R u4 Z150 4)⟩,⟨(R u117 Z1064 117),Z4549,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,(R Z5396 u90 90),Z1957,Z1957⟩,⟨(R u117 Z2780 117),Z6053,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3789,(R Z7431 u111 111),(R u4 Z340 4)⟩,⟨(R u57 Z1250 57),(R Z4934 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5502 u91 91),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2927 57),(R Z6273 u108 108),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4068 u15 15),(R Z7647 u108 108),(R u4 Z566 4)⟩,⟨(R u22 Z1509 22),(R Z5035 u15 15),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2415,Z5696,Z2415,Z2415⟩,⟨(R Z3102 u108 108),Z6461,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4311 u90 90),(R Z7779 u111 111),(R u1 Z814 1)⟩,⟨Z1770,Z5286,Z1770,Z1770⟩,⟨Z2681,Z5837,Z2681,Z2681⟩,⟨Z3353,Z6716,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3633,(R Z7197 u108 108),(R u68 Z172 68)⟩,⟨Z1134,Z4633,Z1134,Z1134⟩,⟨Z1990,(R Z5419 u91 91),Z1990,Z1990⟩,⟨(R u53 Z2821 53),Z6110,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3828,Z7468,(R u68 Z378 68)⟩,⟨Z1346,(R (R Z4954 u15 15) u91 91),Z1346,Z1346⟩,⟨Z2189,Z5534,Z2189,Z2189⟩,⟨(R u121 Z2945 121),Z6326,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4118 u15 15),(R Z7672 u64 64),(R u78 Z631 78)⟩,⟨Z1568,(R (R Z5193 u90 90) u91 91),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5726,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3182 u64 64),Z6501,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4360 u91 91),(R (R Z7829 u64 64) u110 110),(R Z913 u86 86)⟩,⟨Z1816,Z5310,Z1816,Z1816⟩,⟨Z2706,Z5868,Z2706,Z2706⟩,⟨Z3415,Z6831,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3424,(R Z6845 u111 111),(R u1 Z6 1)⟩,⟨Z922,Z4376,(R Z7840 u111 111),Z922⟩,⟨(R u4 Z1827 4),(R (R Z5316 u90 90) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2714,Z5874,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z180 1),Z3644,Z7228,(R u1 Z180 1)⟩,⟨Z1148,Z4644,Z1148,Z1148⟩,⟨Z2003,(R Z5426 u91 91),Z2003,Z2003⟩,⟨(R u117 Z2836 117),Z6129,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3833,Z7501,(R u1 Z395 1)⟩,⟨Z1363,(R (R Z4961 u15 15) u91 91),Z1363,Z1363⟩,⟨Z2195,Z5541,Z2195,Z2195⟩,⟨(R u57 Z2951 57),(R Z6337 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z637,(R Z4192 u90 90),(R (R Z7684 u64 64) u110 110),Z637⟩,⟨Z1595,(R Z5202 u90 90),Z1595,Z1595⟩,⟨Z2575,Z5739,Z2575,Z2575⟩,⟨Z3206,Z6525,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,Z6965,(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z4472,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),(R Z5338 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),Z5974,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u22 Z244 22),Z3696,(R Z7277 u64 64),(R u22 Z244 22)⟩,⟨Z1178,Z4700,Z1178,Z1178⟩,⟨(R Z2052 u48 48),(R Z5458 u91 91),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2890,Z6182,Z2890,Z2890⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3875,Z7567,(R (R Z466 u14 14) u42 42)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z4993 u15 15),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R (R Z2263 u42 42) u48 48),Z5577,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z3012 57),(R Z6381 u108 108),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4251,Z7712,(R (R u78 Z700 78) u110 110)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5223,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2613,Z5795,Z2613,Z2613⟩,⟨(R Z3263 u111 111),Z6561,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R Z7017 u108 108),Z88⟩,⟨(R u68 Z1013 68),Z4524,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,(R Z5372 u90 90),Z1928,Z1928⟩,⟨Z2753,Z6021,Z2753,Z2753⟩⟩,⟨⟨Z322,Z3754,(R Z7359 u111 111),Z322⟩,⟨Z1218,Z4732,Z1218,Z1218⟩,⟨Z2072,(R Z5485 u91 91),Z2072,Z2072⟩,⟨Z2910,Z6233,Z2910,Z2910⟩⟩,⟨⟨(R Z545 u91 91),Z3942,Z7636,(R Z545 u91 91)⟩,⟨Z1495,(R Z5023 u15 15),Z1495,Z1495⟩,⟨(R (R Z2342 u110 110) u111 111),Z5675,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3077 u64 64),(R Z6429 u108 108),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4297 u90 90),Z7739,(R Z755 u111 111)⟩,⟨(R Z1734 u42 42),Z5264,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2666,Z5824,Z2666,Z2666⟩,⟨Z3323,(R Z6654 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3596,Z7108,(R u4 Z156 4)⟩,⟨(R u22 Z1087 22),Z4605,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z1972 u110 110),(R Z5407 u90 90),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2787 117),Z6074,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3797,(R Z7440 u110 110),(R u4 Z351 4)⟩,⟨Z1290,(R (R Z4940 u15 15) u90 90),Z1290,Z1290⟩,⟨(R u121 Z2125 121),(R Z5507 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z6297,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4089 u15 15),Z7653,(R u68 Z586 68)⟩,⟨(R u78 Z1536 78),(R Z5046 u15 15),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 (R (R (R Z2501 u108 108) u110 110) u111 111) 112),Z5702,(R u112 (R (R (R Z2501 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u108 108) u110 110) u111 111) 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6474 u108 108),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4325 u91 91),(R (R Z7795 u64 64) u111 111),(R u65 Z845 65)⟩,⟨Z1790,Z5298,Z1790,Z1790⟩,⟨Z2693,Z5857,Z2693,Z2693⟩,⟨Z3373,Z6781,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3445,(R Z6866 u111 111),(R u1 Z11 1)⟩,⟨Z941,Z4392,(R (R Z7851 u64 64) u110 110),Z941⟩,⟨(R u4 Z1836 4),(R (R Z5323 u90 90) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2718,Z5914,Z2718,Z2718⟩⟩,⟨⟨(R u1 Z188 1),Z3671,(R Z7244 u110 110),(R u1 Z188 1)⟩,⟨Z1153,Z4673,Z1153,Z1153⟩,⟨Z2010,(R Z5430 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2846 117),Z6146,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3841,(R Z7511 u64 64),(R u65 Z418 65)⟩,⟨Z1367,(R (R Z4965 u15 15) u91 91),Z1367,Z1367⟩,⟨Z2207,Z5556,Z2207,Z2207⟩,⟨(R u121 Z2974 121),(R Z6346 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z651,Z4199,Z7688,Z651⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5207 u90 90),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2582,Z5743,Z2582,Z2582⟩,⟨Z3211,(R Z6531 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,Z6973,(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4496,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R Z5355 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z5982,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3727,(R Z7304 u111 111),(R u78 Z269 78)⟩,⟨Z1182,Z4706,Z1182,Z1182⟩,⟨(R Z2056 u48 48),(R Z5462 u91 91),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2896,Z6190,Z2896,Z2896⟩⟩,⟨⟨Z493,Z3879,(R Z7577 u64 64),Z493⟩,⟨Z1447,(R Z4999 u15 15),Z1447,Z1447⟩,⟨(R (R Z2268 u42 42) u48 48),Z5581,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3026 121),Z6394,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z732,(R Z4260 u90 90),(R Z7719 u110 110),Z732⟩,⟨(R (R u32 Z1632 32) u64 64),Z5229,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2636,Z5805,Z2636,Z2636⟩,⟨Z3295,Z6601,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3572,(R Z7021 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z4540,Z1023,Z1023⟩,⟨Z1939,(R Z5388 u90 90),Z1939,Z1939⟩,⟨(R u53 (R u22 Z2757 22) 53),Z6034,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨Z329,Z3776,Z7399,Z329⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z4925 u15 15),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2083,(R Z5495 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6241,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4056 u15 15),(R Z7640 u111 111),(R u4 Z554 4)⟩,⟨Z1499,(R Z5027 u15 15),Z1499,Z1499⟩,⟨(R Z2347 u111 111),Z5679,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3089,(R Z6446 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4302 u90 90),(R (R Z7760 u108 108) u111 111),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1744,Z5277,Z1744,Z1744⟩,⟨Z2672,Z5830,Z2672,Z2672⟩,⟨Z3333,(R Z6681 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3614,(R Z7127 u64 64),(R u68 Z161 68)⟩,⟨(R u22 Z1097 22),Z4613,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1977,(R Z5411 u90 90),Z1977,Z1977⟩,⟨(R u53 Z2808 53),(R Z6085 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3803,(R Z7448 u108 108),(R u68 Z365 68)⟩,⟨Z1305,(R (R Z4946 u15 15) u90 90),Z1305,Z1305⟩,⟨(R u106 Z2182 106),Z5524,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2937 121),Z6305,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4106 u15 15),(R Z7659 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1555 32),(R Z5050 u15 15),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z5706,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6486,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z859,(R Z4347 u91 91),(R Z7819 u110 110),Z859⟩,⟨Z1802,Z5302,Z1802,Z1802⟩,⟨Z2698,Z5861,Z2698,Z2698⟩,⟨Z3384,(R Z6803 u111 111),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,Z6911,(R u1 Z17 1)⟩,⟨Z956,Z4407,Z956,Z956⟩,⟨(R u68 Z1851 68),(R Z5328 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z5958,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3680,Z7250,(R u65 Z207 65)⟩,⟨Z1158,Z4688,Z1158,Z1158⟩,⟨(R Z2027 u111 111),(R Z5448 u91 91),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2871,Z6161,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z427 65),Z3860,Z7522,(R u65 Z427 65)⟩,⟨(R u32 Z1399 32),(R Z4971 u15 15),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5562,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6357,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4224,Z7695,(R u78 Z683 78)⟩,⟨(R u32 Z1609 32),(R Z5213 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2600,Z5748,Z2600,Z2600⟩,⟨(R Z3235 u64 64),Z6537,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3533,(R Z6981 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z4503,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1911 117),(R Z5361 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z5990,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3733,(R Z7338 u108 108),(R Z302 u15 15)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z4720,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R u112 Z2061 112),(R Z5476 u91 91),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2902,Z6201,Z2902,Z2902⟩⟩,⟨⟨Z520,Z3883,(R Z7596 u64 64),Z520⟩,⟨Z1472,(R Z5004 u15 15),Z1472,Z1472⟩,⟨Z2302,Z5585,Z2302,Z2302⟩,⟨(R u121 Z3037 121),Z6405,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z737,(R Z4269 u90 90),(R (R Z7727 u110 110) u111 111),Z737⟩,⟨(R u65 Z1689 65),Z5233,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z5809,Z2648,Z2648⟩,⟨(R u112 Z3302 112),Z6621,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3579,(R (R Z7028 u108 108) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 (R u22 Z1033 22) 53),Z4546,(R u53 (R u22 Z1033 22) 53),(R u53 (R u22 Z1033 22) 53)⟩,⟨Z1949,(R Z5393 u90 90),Z1949,Z1949⟩,⟨(R u53 Z2761 53),Z6045,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z3784,Z7425,Z334⟩,⟨(R u57 Z1239 57),(R Z4931 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),(R Z5499 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),Z6254,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4061 u15 15) u91 91),Z7644,(R u4 Z561 4)⟩,⟨(R u32 Z1504 32),(R Z5032 u15 15),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z5686,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3099 u108 108),Z6454,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u112 Z791 112),(R Z4308 u90 90),(R (R Z7767 u64 64) u111 111),(R u112 Z791 112)⟩,⟨(R u106 Z1755 106),Z5282,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2677,Z5834,Z2677,Z2677⟩,⟨Z3341,(R (R Z6705 u64 64) u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3619,(R Z7155 u111 111),(R u68 Z169 68)⟩,⟨(R u22 Z1102 22),Z4620,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1982,(R Z5415 u90 90),Z1982,Z1982⟩,⟨(R u53 Z2818 53),Z6105,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3823,(R Z7458 u111 111),(R u68 Z372 68)⟩,⟨Z1313,(R (R Z4950 u15 15) u90 90),Z1313,Z1313⟩,⟨(R (R u106 Z2186 106) u108 108),Z5529,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u121 Z2942 121),Z6317,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4113 u15 15),(R Z7669 u110 110),(R u78 Z627 78)⟩,⟨(R u32 Z1562 32),(R Z5054 u15 15),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5721,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3179 u64 64),Z6494,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u22 Z882 22),(R Z4356 u91 91),(R (R Z7824 u108 108) u111 111),(R u22 Z882 22)⟩,⟨Z1813,Z5307,Z1813,Z1813⟩,⟨Z2703,Z5865,Z2703,Z2703⟩,⟨Z3390,Z6820,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z6931 u64 64),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),Z4413,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5334 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z5966,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3689,(R Z7261 u110 110),(R u65 Z214 65)⟩,⟨Z1164,Z4692,Z1164,Z1164⟩,⟨Z2033,(R Z5452 u91 91),Z2033,Z2033⟩,⟨Z2882,Z6174,Z2882,Z2882⟩⟩,⟨⟨Z436,Z3866,(R Z7545 u64 64),Z436⟩,⟨(R u32 Z1413 32),(R Z4976 u15 15),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2240 u108 108) u111 111),Z5572,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u57 Z3002 57),Z6366,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4245,(R Z7704 u64 64),(R u78 Z690 78)⟩,⟨(R u32 Z1617 32),(R Z5218 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2607,Z5790,Z2607,Z2607⟩,⟨(R Z3258 u111 111),(R Z6549 u108 108),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3539,(R Z6991 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z4508,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1919,(R Z5367 u90 90),Z1919,Z1919⟩,⟨(R u117 Z2749 117),Z6002,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3741,Z7344,(R Z307 u15 15)⟩,⟨(R u22 Z1198 22),Z4727,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2066,(R Z5480 u91 91),Z2066,Z2066⟩,⟨Z2906,(R Z6213 u108 108),Z2906,Z2906⟩⟩,⟨⟨(R Z540 u91 91),(R Z3898 u15 15),(R Z7617 u64 64),(R Z540 u91 91)⟩,⟨Z1479,(R Z5009 u15 15),Z1479,Z1479⟩,⟨Z2318,Z5659,Z2318,Z2318⟩,⟨Z3072,Z6414,Z3072,Z3072⟩⟩,⟨⟨Z748,(R Z4283 u90 90),Z7733,Z748⟩,⟨(R u65 Z1700 65),Z5256,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z5813,Z2661,Z2661⟩,⟨Z3317,(R Z6642 u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3591,(R (R Z7035 u64 64) u111 111),(R u4 Z151 4)⟩,⟨(R u117 Z1065 117),Z4552,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1962,(R Z5403 u90 90),Z1962,Z1962⟩,⟨(R u117 Z2781 117),Z6057,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3792,(R Z7433 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1251 57),(R Z4935 u15 15),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5503 u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2928 57),(R Z6277 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4076 u15 15),(R Z7648 u110 110),(R u68 Z574 68)⟩,⟨(R u32 (R u22 Z1511 22) 32),(R Z5042 u15 15),(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨Z2418,Z5697,Z2418,Z2418⟩,⟨(R Z3103 u108 108),Z6465,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4312 u90 90),(R (R Z7788 u108 108) u111 111),(R u1 Z823 1)⟩,⟨Z1782,Z5288,Z1782,Z1782⟩,⟨Z2683,Z5853,Z2683,Z2683⟩,⟨Z3355,Z6719,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3635,Z7220,(R u68 Z173 68)⟩,⟨Z1135,Z4636,Z1135,Z1135⟩,⟨Z1992,(R Z5420 u91 91),Z1992,Z1992⟩,⟨(R u53 Z2822 53),Z6113,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3829,(R Z7471 u111 111),(R u68 Z379 68)⟩,⟨Z1347,(R (R Z4955 u15 15) u91 91),Z1347,Z1347⟩,⟨Z2190,Z5537,Z2190,Z2190⟩,⟨Z2946,(R Z6329 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z632 78),(R Z4119 u15 15),(R (R Z7678 u108 108) u110 110),(R u78 Z632 78)⟩,⟨Z1571,(R Z5194 u90 90),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5727,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3183,Z6505,Z3183,Z3183⟩⟩,⟨⟨(R Z914 u90 90),(R Z4361 u91 91),(R Z7830 u111 111),(R Z914 u90 90)⟩,⟨Z1817,Z5311,Z1817,Z1817⟩,⟨Z2707,Z5869,Z2707,Z2707⟩,⟨Z3417,Z6833,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R Z6847 u64 64),(R u1 Z7 1)⟩,⟨Z935,Z4380,(R (R Z7841 u64 64) u111 111),Z935⟩,⟨(R u4 Z1828 4),(R (R Z5318 u90 90) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,Z5882,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z181 1),Z3645,(R Z7237 u64 64),(R u1 Z181 1)⟩,⟨Z1150,Z4645,Z1150,Z1150⟩,⟨Z2004,(R Z5427 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2843 117),Z6130,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3835,Z7502,(R u1 Z398 1)⟩,⟨Z1364,(R (R Z4962 u15 15) u91 91),Z1364,Z1364⟩,⟨Z2196,Z5551,Z2196,Z2196⟩,⟨(R u57 Z2953 57),(R Z6340 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z639,(R Z4193 u91 91),(R Z7685 u111 111),Z639⟩,⟨Z1599,(R Z5204 u90 90),Z1599,Z1599⟩,⟨Z2576,Z5740,Z2576,Z2576⟩,⟨(R Z3207 u110 110),Z6526,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,(R Z6970 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z4477,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),(R Z5339 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z5977,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3719,(R Z7280 u111 111),(R Z250 u14 14)⟩,⟨Z1179,Z4701,Z1179,Z1179⟩,⟨Z2053,(R Z5459 u91 91),Z2053,Z2053⟩,⟨Z2891,Z6185,Z2891,Z2891⟩⟩,⟨⟨(R u106 Z470 106),Z3876,Z7568,(R u106 Z470 106)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z4994 u15 15),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z5578,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3013 57),(R Z6382 u108 108),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4252,(R Z7713 u108 108),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5224,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2623,Z5802,Z2623,Z2623⟩,⟨Z3291,Z6562,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,(R Z7018 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),Z4529,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1935,(R Z5382 u90 90),Z1935,Z1935⟩,⟨(R u53 Z2754 53),Z6022,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z323,Z3756,(R Z7361 u64 64),Z323⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z4921 u15 15) u90 90),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u112 Z2073 112),(R Z5486 u91 91),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2911,Z6234,Z2911,Z2911⟩⟩,⟨⟨Z546,Z3958,Z7637,Z546⟩,⟨Z1496,(R Z5024 u15 15),Z1496,Z1496⟩,⟨(R (R Z2344 u110 110) u111 111),Z5676,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3078 u64 64),(R Z6430 u108 108),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4299 u90 90),(R Z7747 u64 64),(R Z756 u111 111)⟩,⟨(R Z1736 u42 42),Z5265,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,Z5827,Z2667,Z2667⟩,⟨Z3325,Z6666,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3608,(R Z7117 u64 64),(R u4 Z157 4)⟩,⟨(R u22 Z1088 22),Z4608,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z1974 u110 110),(R Z5408 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2805 u86 86),Z6078,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u4 Z352 4),Z3799,(R Z7441 u111 111),(R u4 Z352 4)⟩,⟨Z1299,(R (R Z4941 u15 15) u90 90),Z1299,Z1299⟩,⟨(R u121 Z2126 121),(R Z5508 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),Z6298,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4092 u15 15),(R Z7655 u108 108),(R u68 Z589 68)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5047 u15 15),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u112 (R (R (R Z2502 u108 108) u110 110) u111 111) 112),Z5703,(R u112 (R (R (R Z2502 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u108 108) u110 110) u111 111) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6481 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4337 u91 91),(R Z7796 u64 64),(R u65 Z849 65)⟩,⟨Z1796,Z5299,Z1796,Z1796⟩,⟨Z2694,Z5858,Z2694,Z2694⟩,⟨Z3375,Z6783,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3446,(R Z6898 u111 111),(R u1 Z12 1)⟩,⟨Z944,Z4402,Z944,Z944⟩,⟨(R u4 Z1837 4),(R (R Z5324 u90 90) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z5953,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3675,(R Z7245 u111 111),(R u1 Z192 1)⟩,⟨Z1154,Z4677,Z1154,Z1154⟩,⟨(R Z2024 u111 111),(R Z5443 u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2847 117),(R Z6149 u108 108),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3854,Z7512,(R u65 Z421 65)⟩,⟨Z1394,(R Z4967 u15 15),Z1394,Z1394⟩,⟨Z2212,Z5557,Z2212,Z2212⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6350,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4200,Z7691,(R u78 Z679 78)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5208 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2583,Z5744,Z2583,Z2583⟩,⟨(R Z3232 u64 64),Z6533,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,(R Z6978 u110 110),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4497,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),(R Z5357 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2741 117),Z5985,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3729,Z7323,(R Z277 u86 86)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z4708,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u112 Z2058 112),(R Z5463 u91 91),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2897,Z6193,Z2897,Z2897⟩⟩,⟨⟨Z503,Z3880,Z7579,Z503⟩,⟨Z1469,(R Z5000 u15 15),Z1469,Z1469⟩,⟨Z2295,Z5582,Z2295,Z2295⟩,⟨(R u121 Z3027 121),(R Z6398 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z733,(R Z4265 u90 90),(R Z7720 u111 111),Z733⟩,⟨Z1659,Z5230,Z1659,Z1659⟩,⟨Z2639,Z5806,Z2639,Z2639⟩,⟨(R u112 Z3296 112),(R Z6609 u108 108),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3574,(R Z7023 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 (R u22 Z1027 22) 53),Z4541,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1942,(R Z5389 u90 90),Z1942,Z1942⟩,⟨(R u53 Z2758 53),Z6037,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z330,Z3778,Z7401,Z330⟩,⟨(R Z1233 u96 96),(R Z4926 u15 15),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2095 57),(R Z5496 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z6245,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4057 u15 15) u90 90),Z7641,(R u4 Z555 4)⟩,⟨Z1500,(R Z5028 u15 15),Z1500,Z1500⟩,⟨Z2356,Z5683,Z2356,Z2356⟩,⟨Z3091,Z6449,Z3091,Z3091⟩⟩,⟨⟨(R u78 Z785 78),(R Z4303 u90 90),(R (R Z7762 u64 64) u108 108),(R u78 Z785 78)⟩,⟨(R u106 Z1746 106),Z5279,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2673,Z5831,Z2673,Z2673⟩,⟨Z3335,(R Z6682 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3615,(R Z7136 u64 64),(R u68 Z162 68)⟩,⟨(R u22 Z1098 22),Z4615,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1978,(R Z5412 u90 90),Z1978,Z1978⟩,⟨(R u53 Z2809 53),Z6094,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3806,(R Z7450 u111 111),(R u68 Z366 68)⟩,⟨Z1309,(R (R Z4947 u15 15) u90 90),Z1309,Z1309⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5526,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u121 Z2938 121),Z6306,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4108 u15 15),(R Z7663 u110 110),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),(R Z5051 u15 15),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),Z5707,(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6487,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z864,(R Z4349 u91 91),(R Z7820 u111 111),Z864⟩,⟨Z1803,Z5303,Z1803,Z1803⟩,⟨Z2699,Z5862,Z2699,Z2699⟩,⟨Z3385,(R Z6805 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R Z6914 u111 111),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),Z4408,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5329 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),Z5961,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3682,(R Z7252 u108 108),(R u65 Z208 65)⟩,⟨Z1160,Z4689,Z1160,Z1160⟩,⟨(R Z2028 u111 111),(R Z5449 u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2878,(R Z6165 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z3861,(R Z7527 u110 110),(R u65 Z428 65)⟩,⟨(R u32 Z1400 32),(R Z4973 u15 15),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2237 u108 108) u111 111),Z5563,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z2999,Z6358,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z684 78),Z4240,(R Z7696 u64 64),(R u78 Z684 78)⟩,⟨(R u32 Z1611 32),(R Z5214 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2601,Z5749,Z2601,Z2601⟩,⟨Z3237,Z6541,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3534,Z6985,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z4504,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R Z5362 u90 90),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z5993,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3735,(R Z7340 u111 111),(R Z303 u15 15)⟩,⟨(R u22 Z1195 22),Z4721,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2062,(R Z5477 u91 91),Z2062,Z2062⟩,⟨Z2903,Z6205,Z2903,Z2903⟩⟩,⟨⟨Z523,Z3884,(R Z7601 u110 110),Z523⟩,⟨Z1474,(R Z5006 u15 15),Z1474,Z1474⟩,⟨Z2304,Z5586,Z2304,Z2304⟩,⟨(R u121 Z3039 121),Z6406,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z739,(R Z4272 u90 90),(R Z7728 u110 110),Z739⟩,⟨(R u65 Z1692 65),Z5234,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z5810,Z2649,Z2649⟩,⟨(R u112 Z3304 112),Z6630,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3585,(R (R Z7030 u64 64) u108 108),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),Z4547,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1951,(R Z5394 u90 90),Z1951,Z1951⟩,⟨(R u53 (R u22 Z2762 22) 53),Z6046,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3786,(R Z7429 u108 108),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R Z4932 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),(R Z5500 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),Z6261,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4063 u15 15) u91 91),Z7645,(R u4 Z563 4)⟩,⟨(R u22 Z1505 22),(R Z5033 u15 15),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2412,Z5694,Z2412,Z2412⟩,⟨Z3100,Z6455,Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4309 u90 90),Z7776,(R u112 (R u78 Z797 78) 112)⟩,⟨Z1761,Z5283,Z1761,Z1761⟩,⟨Z2678,Z5835,Z2678,Z2678⟩,⟨Z3351,(R (R Z6706 u64 64) u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3620,(R Z7160 u111 111),(R u68 Z170 68)⟩,⟨Z1129,Z4625,Z1129,Z1129⟩,⟨Z1984,(R Z5416 u90 90),Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z6106,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3826,(R Z7460 u64 64),(R u68 Z373 68)⟩,⟨Z1314,(R (R Z4951 u15 15) u90 90),Z1314,Z1314⟩,⟨(R (R u106 Z2187 106) u110 110),Z5530,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2943 121),Z6321,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4115 u15 15),(R Z7670 u111 111),(R u78 Z628 78)⟩,⟨Z1564,(R Z5055 u15 15),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5722,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3180 u64 64),Z6496,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z888,(R Z4357 u91 91),(R (R Z7826 u64 64) u108 108),Z888⟩,⟨Z1814,Z5308,Z1814,Z1814⟩,⟨Z2704,Z5866,Z2704,Z2704⟩,⟨Z3412,(R Z6826 u111 111),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z6934,(R u65 Z24 65)⟩,⟨(R Z969 u91 91),Z4416,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,(R Z5335 u90 90),Z1871,Z1871⟩,⟨(R u53 Z2731 53),Z5969,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3690,(R Z7264 u64 64),(R u65 Z219 65)⟩,⟨Z1165,Z4693,Z1165,Z1165⟩,⟨Z2040,(R Z5453 u91 91),Z2040,Z2040⟩,⟨(R Z2883 u64 64),Z6177,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,Z3868,(R Z7551 u64 64),Z440⟩,⟨Z1418,(R Z4977 u15 15),Z1418,Z1418⟩,⟨(R Z2241 u111 111),Z5573,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3003 57),Z6369,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4247,Z7706,(R u78 Z692 78)⟩,⟨(R u32 Z1618 32),(R Z5219 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2608,Z5792,Z2608,Z2608⟩,⟨Z3259,(R Z6550 u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,(R Z7000 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),Z4509,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,(R Z5369 u90 90),Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z6006,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z315,Z3746,(R Z7349 u110 110),Z315⟩,⟨(R u32 Z1200 32),Z4728,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2067 112),(R Z5482 u91 91),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2907,(R Z6214 u108 108),Z2907,Z2907⟩⟩,⟨⟨Z541,(R Z3910 u90 90),Z7633,Z541⟩,⟨Z1481,(R Z5010 u15 15),Z1481,Z1481⟩,⟨Z2319,Z5660,Z2319,Z2319⟩,⟨(R Z3073 u64 64),Z6417,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z752,(R Z4284 u90 90),Z7734,Z752⟩,⟨Z1706,Z5257,Z1706,Z1706⟩,⟨Z2662,Z5814,Z2662,Z2662⟩,⟨Z3319,Z6645,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3593,Z7071,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z4589,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,(R Z5404 u90 90),Z1963,Z1963⟩,⟨(R u117 Z2782 117),Z6061,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3793,Z7434,(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R Z4936 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5504 u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2929 57),Z6285,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4077 u15 15),(R Z7649 u111 111),(R u68 Z577 68)⟩,⟨(R u32 Z1513 32),(R Z5043 u15 15),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2424 u15 15) u48 48),Z5698,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨(R Z3104 u108 108),Z6466,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4316 u91 91),(R (R Z7790 u64 64) u108 108),(R u1 Z825 1)⟩,⟨Z1787,Z5289,Z1787,Z1787⟩,⟨Z2684,Z5854,Z2684,Z2684⟩,⟨Z3357,(R Z6730 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3637,(R Z7224 u111 111),(R u68 Z174 68)⟩,⟨Z1137,Z4637,Z1137,Z1137⟩,⟨Z1995,(R Z5422 u91 91),Z1995,Z1995⟩,⟨(R u117 Z2833 117),Z6117,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z387,Z3830,(R (R Z7485 u64 64) u110 110),Z387⟩,⟨Z1349,(R (R Z4957 u15 15) u91 91),Z1349,Z1349⟩,⟨Z2191,Z5538,Z2191,Z2191⟩,⟨(R u57 Z2947 57),(R Z6330 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4120 u15 15),(R (R Z7679 u108 108) u111 111),(R u78 Z633 78)⟩,⟨(R Z1579 u15 15),(R Z5196 u90 90),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5728,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3197,(R Z6513 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4364 u91 91),(R (R Z7831 u64 64) u111 111),(R (R Z915 u86 86) u90 90)⟩,⟨Z1818,Z5312,Z1818,Z1818⟩,⟨Z2709,Z5870,Z2709,Z2709⟩,⟨Z3418,(R Z6835 u110 110),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36439 ok36439)
