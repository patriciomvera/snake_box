import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s40064 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 1153040262600785952) (lf 90117)) (node (lf 11879653541) (lf 7527046288075924013086) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 136353267253326) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 828739301277106188) (lf 892971) (lf 892971))) (node (node (lf 9887652990688889487364) (lf 3359091) (lf 1153049059096592422) (lf 9887652990688889487364)) (node (lf 131404458762415) (lf 9297969755648862617644) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609439694991) (lf 1022424876948422668) (lf 122609439694991) (lf 122609439694991)) (node (lf 974965) (lf 6789194530728616263694) (lf 974965) (lf 974965))) (node (node (lf 5838921759) (lf 95666571755566) (lf 8191327247407931654200) (lf 5838921759)) (node (lf 1515577) (lf 119858445107246) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 1022431475628900388) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531562716496056) (lf 792723697592205332) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1297054836638023696) (lf 1035940073541779532) (lf 1153049061244076102) (lf 1297054836638023696)) (node (lf 140200551866527) (lf 1135024762163740726) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 1022431477910601798) (lf 811075) (lf 811075)) (node (lf 3293453) (lf 140752387293204) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3490127) (lf 828752495416639524) (lf 1204363)) (node (lf 11611234443) (lf 963857187447685150) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 1144031961552912470) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 7969885229540465754124) (lf 1958059) (lf 1958059))) (node (node (lf 43433863667727) (lf 3473789) (lf 1044931877553012784) (lf 43433863667727)) (node (lf 3288719401) (lf 112161729380396) (lf 3288719401) (lf 3288719401)) (node (lf 62127843418185) (lf 1022424877082640398) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 8560117990604973473806) (lf 2056403) (lf 2056403))) (node (node (lf 14563942553) (lf 98965106638900) (lf 140750776483900) (lf 14563942553)) (node (lf 1116994424494424216) (lf 1035926877187260468) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12765696389844703002698) (lf 96763667513392) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304224653533) (lf 828759092217905172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 55528894341157) (lf 14362402902) (lf 55528894341157) (lf 55528894341157)) (node (lf 3825606689) (lf 9298086856935755857978) (lf 3825606689) (lf 3825606689)) (node (lf 1062977070778040516) (lf 7010402336126691033100) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3293463) (lf 8191102054232423186464) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3473755) (lf 8191291207615796346916) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 8043744273325080887326) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301381) (lf 15435956326) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 78069352267790) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 918821194462494750) (lf 8191291214212866113584) (lf 2214731791)) (node (lf 97318323159184) (lf 9150620983040286703660) (lf 97318323159184) (lf 97318323159184)) (node (lf 1794259) (lf 124807320944660) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 7969876223440722624526) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373259) (lf 1144013270459334708) (lf 1153030369009254462) (lf 14698373259)) (node (lf 8389107771) (lf 9150548929844295155764) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 124806918275128) (lf 16980353243) (lf 16980353243)) (node (lf 140204310257855) (lf 140749836845076) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412526040113757855876) (lf 15436144742) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940559313576148996) (lf 1144016568390123578) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805189808295) (lf 999876089398591500) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309863) (lf 7231952427191074488352) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384593) (lf 3457383) (lf 140748628918310) (lf 1384593)) (node (lf 26941189349391) (lf 9371972897029367824414) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784527) (lf 1135033558256975974) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 7674566188674247294990) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 837764097616855084) (lf 140749836877880) (lf 11879587985)) (node (lf 64324987297813) (lf 1035923578652377134) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1022424878290599968) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 1153042460416114702) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375858207) (lf 918836587625283642) (lf 8191291225207982391364) (lf 6375858207)) (node (lf 8523341879) (lf 9371981916323250487348) (lf 8523341879) (lf 8523341879)) (node (lf 122610245099727) (lf 122052435230780) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227907) (lf 1044942872669356052) (lf 3227907) (lf 3227907))) (node (node (lf 1035923583015338118) (lf 126452763590758) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393151171) (lf 138552156323916) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500738633) (lf 7674584201973245181964) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473719) (lf 7305793446681575456800) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548875) (lf 3260741) (lf 1153043561135718432) (lf 548875)) (node (lf 15637815465) (lf 8486276979910565527582) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 9372081009808703979598) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 8191183108030599725068) (lf 811083) (lf 811083))) (node (node (lf 9887797121270329483268) (lf 3252619) (lf 7674674293757002055728) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 11543167020) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491791) (lf 1044959917515800588) (lf 131406606491791) (lf 131406606491791)) (node (lf 974947) (lf 7674638246268285353998) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 963865986829303854) (lf 1153043562746331192) (lf 1253401)) (node (lf 3825655849) (lf 11677859886) (lf 3825655849) (lf 3825655849)) (node (lf 12691900403601495359512) (lf 140752723410980) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007707) (lf 936838887815544852) (lf 1007707) (lf 1007707))) (node (node (lf 1335331) (lf 1135019265209892940) (lf 8191345275000580702288) (lf 1335331)) (node (lf 139650796044446) (lf 15435874358) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859779) (lf 140752723689542) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 6789140497428692369440) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3342673) (lf 936838887815741476) (lf 1597587)) (node (lf 12550758539) (lf 102265185058846) (lf 12550758539) (lf 12550758539)) (node (lf 51132458688581) (lf 14630649946) (lf 51132458688581) (lf 51132458688581)) (node (lf 1663147) (lf 8560226075896518934540) (lf 1663147) (lf 1663147))) (node (node (lf 9961593105864873607183) (lf 3383707) (lf 7674701315354766327856) (lf 9961593105864873607183)) (node (lf 62125695672361) (lf 9298077842039919706156) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226405969936) (lf 1022438071222370318) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1728691) (lf 936826793187835918) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 981883683873701940) (lf 1044949469739221052) (lf 1302667)) (node (lf 34638710399019) (lf 837768494254080052) (lf 34638710399019) (lf 34638710399019)) (node (lf 14967070923) (lf 1022425978875985968) (lf 14967070923) (lf 14967070923)) (node (lf 2089087) (lf 891809487940616212) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044026257412) (lf 14630469637) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 119859250413626) (lf 1597507) (lf 1597507)) (node (lf 1062975421309026468) (lf 8190993956846249820172) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244321) (lf 792721499374354464) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3244381) (lf 792724797909237798) (lf 598033)) (node (lf 97318390243469) (lf 9371909846634584522782) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 16643981424) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 936826793187508238) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 10604306462) (lf 8560262124484747264048) (lf 3288473613)) (node (lf 3959873587) (lf 9372080991117006307372) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 124809334456340) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7674737325460087685134) (lf 7986798679) (lf 7986798679))) (node (node (lf 1810573) (lf 119855827861558) (lf 1153035866567475262) (lf 1810573)) (node (lf 4094074925) (lf 125356405981236) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1022431476971077688) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 118753161871380) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10846928735012546469922) (lf 16644104312) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 15369543875) (lf 927853680941187148) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 6125039685380314759180) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440941) (lf 8560118000500578123808) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1006739467) (lf 3309929) (lf 7969885243834116915238) (lf 1006739467)) (node (lf 34637770743847) (lf 783720896786710572) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 1135043453861691504) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 8560009904213916385294) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 927836090298646572) (lf 7305793459875714990136) (lf 1204243)) (node (lf 101716973740197) (lf 837765195719196718) (lf 101716973740197) (lf 101716973740197)) (node (lf 6376071255) (lf 1022438072430329888) (lf 6376071255) (lf 6376071255)) (node (lf 141303956299993) (lf 747685501624123412) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14966595743) (lf 1026922978548154426) (lf 8191345268403510935620) (lf 14966595743)) (node (lf 34638576148527) (lf 918836583665713206) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612319) (lf 17181728828) (lf 140202699612319) (lf 140202699612319)) (node (lf 3514795) (lf 999907975236206612) (lf 3514795) (lf 3514795))) (node (node (lf 3825541159) (lf 1135033558995271782) (lf 3825541159) (lf 3825541159)) (node (lf 963883583311200390) (lf 1144026463994773580) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835916005) (lf 1153011673955860492) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359035) (lf 8560172043696106668064) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 6789194542823244169252) (lf 1138821)) (node (lf 3154485291) (lf 6862972508620426952734) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 126458199326806) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 936825693676208140) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835723) (lf 3449251) (lf 1153022671488221232) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 102266124582956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 1022405085873045518) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811059) (lf 8560081961807954444302) (lf 811059) (lf 811059))) (node (node (lf 729113) (lf 1035923580733145134) (lf 972881979022753852) (lf 729113)) (node (lf 8120639541) (lf 9298194936729743179822) (lf 8120639541) (lf 8120639541)) (node (lf 136903762043033) (lf 124805710315558) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056411) (lf 140748494503956) (lf 2056411) (lf 2056411))) (node (node (lf 11208532131) (lf 13825064965) (lf 1153042465382170712) (lf 11208532131)) (node (lf 4228358193) (lf 17046683702) (lf 4228358193) (lf 4228358193)) (node (lf 57731139018789) (lf 140754334384208) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 7674584212968361459744) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3211609) (lf 7674701308757696561188) (lf 106501)) (node (lf 33538393350181) (lf 918821192918990878) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 9298194960918998990938) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 8191345237617185357836) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198828687) (lf 3506559) (lf 7969876242132420296752) (lf 113811198828687)) (node (lf 7583703057) (lf 9298140892434703007788) (lf 7583703057) (lf 7583703057)) (node (lf 114912791199888) (lf 140754333843470) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121131061) (lf 1044913185855340558) (lf 8121131061) (lf 8121131061))) (node (node (lf 1794195) (lf 1026919680013271092) (lf 140751984590908) (lf 1794195)) (node (lf 11585104750433446281258) (lf 918833287546896436) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 191321265094732) (lf 1022438073504071728) (lf 191321265094732) (lf 191321265094732)) (node (lf 14093884496544365527102) (lf 999895880608120852) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229436579) (lf 1035947770123173978) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 126456320278586) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 738667307118788620) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 7674638256163890004000) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152083657228292) (lf 3375461) (lf 1153018272770555942) (lf 9740205152083657228292)) (node (lf 792728653582860428) (lf 125354929586206) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8117504253868195217548) (lf 139654620758136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 140747017977870) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 1116979577932939294) (lf 1153042462697816112) (lf 5436219409)) (node (lf 12550824099) (lf 7896017207143898185774) (lf 12550824099) (lf 12550824099)) (node (lf 14564352197) (lf 17181925396) (lf 14564352197) (lf 14564352197)) (node (lf 16712130791) (lf 8117504219226196017166) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846479) (lf 126452897726518) (lf 1153042463637340222) (lf 2214846479)) (node (lf 11658900734477227950124) (lf 138550545711156) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 52232909938719) (lf 124807320944700) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304291885304) (lf 891817184522125332) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10847144912193109418018) (lf 17046741118) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 47834058006599) (lf 9298122895628379537484) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 7305631306099873546252) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457327) (lf 972865486348320800) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155211) (lf 3539307) (lf 8560226090190170095654) (lf 1155211)) (node (lf 91277957943850287122169870) (lf 9150368781461153497132) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 124803965157388) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 7674584203072756809742) (lf 16040714415) (lf 16040714415))) (node (node (lf 1728659) (lf 11543830572) (lf 7674737348549831868472) (lf 1728659)) (node (lf 12148162724) (lf 113261375242286) (lf 12148162724) (lf 12148162724)) (node (lf 122610110881991) (lf 140754333990944) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775325369) (lf 855771894291628052) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12819095695) (lf 1135009369605242938) (lf 7969930297422576746566) (lf 12819095695)) (node (lf 69823216705583) (lf 13690830902) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699514015) (lf 1022431477373730878) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211529) (lf 990906273405468692) (lf 3211529) (lf 3211529))) (node (node (lf 7046766629) (lf 138547525812336) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 9371909873022863589454) (lf 4899528773) (lf 4899528773)) (node (lf 128108541542568) (lf 792710504258076684) (lf 128108541542568) (lf 128108541542568)) (node (lf 3506491) (lf 8560181050895361425440) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 8117360116132747804708) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 9371756724247253647390) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 139652339056726) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 7674728317161321299980) (lf 1941675) (lf 1941675))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 936845484885508144) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 9371783753541599313964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1022418280012775438) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023651) (lf 7231952417295469838350) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 1116988374025961518) (lf 936856480001851452) (lf 3825475609)) (node (lf 136901614280857) (lf 9372080992216517935150) (lf 136901614280857) (lf 136901614280857)) (node (lf 104576584825608357357961290) (lf 1044959919260631078) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020088513050675347516) (lf 855775192826560532) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013854883) (lf 113258624057422) (lf 1153049062720471132) (lf 12013854883)) (node (lf 4228259873) (lf 112162668904506) (lf 4228259873) (lf 4228259873)) (node (lf 130307766132933) (lf 639588114242846732) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162391) (lf 6789149504627947126816) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155205) (lf 3342681) (lf 7674737337554715590692) (lf 1155205)) (node (lf 90671650296583557193433100) (lf 8486430102297896402974) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947084) (lf 15301738596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 720654007852498958) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842271574581174406) (lf 86870344515614) (lf 8117459201921619902512) (lf 7600842271574581174406)) (node (lf 97318457409704) (lf 138550008840236) (lf 97318457409704) (lf 97318457409704)) (node (lf 6107619411) (lf 124806381305876) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 8117423154432903200782) (lf 2023543) (lf 2023543))) (node (node (lf 12550660243) (lf 1116991672560844852) (lf 140752387293244) (lf 12550660243)) (node (lf 12550824107) (lf 9298086853637220974644) (lf 12550824107) (lf 12550824107)) (node (lf 16980353243) (lf 140752723509296) (lf 16980353243) (lf 16980353243)) (node (lf 141304358953151) (lf 855785088431357972) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6641602578041397330052) (lf 1135026961925505114) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 139650460008506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 882782497342128140) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162407) (lf 8560081971703559094304) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3539301) (lf 1153022670817132582) (lf 1187973)) (node (lf 1062944631225090188) (lf 138549069316126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1135032458745348196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 6789122473134578204686) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 783720902222528556) (lf 882806686598266936) (lf 14026940559)) (node (lf 33538930286629) (lf 9297969756748374245422) (lf 33538930286629) (lf 33538930286629)) (node (lf 14765719762) (lf 1022418281220735008) (lf 14765719762) (lf 14765719762)) (node (lf 16577781975) (lf 8191327224318187470862) (lf 16577781975) (lf 16577781975))) (node (node (lf 52229017165839) (lf 136348502523958) (lf 8191246189211708604484) (lf 52229017165839)) (node (lf 4228341791) (lf 9298185932829023305780) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418639) (lf 114355853721660) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249059064) (lf 1044939574134423572) (lf 17249059064) (lf 17249059064))) (node (node (lf 783718705347707014) (lf 1117018060839911524) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12027736546106405347394) (lf 125358016593996) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66527500755017) (lf 8560009903114404757516) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473717) (lf 140748226265120) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13624270987) (lf 3441009) (lf 8191345251910836518950) (lf 13624270987)) (node (lf 105015240155303) (lf 6862999537914772619308) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606508239) (lf 1022413881831981068) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312605488510992432) (lf 6494001589552452780046) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1243022085866012676) (lf 1116987274514333740) (lf 8117504242315940200504) (lf 1243022085866012676)) (node (lf 4228325431) (lf 9298086850338686091310) (lf 4228325431) (lf 4228325431)) (node (lf 999917878962176198) (lf 90166597746724) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136904835801273) (lf 972865486348091412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 999903581619609742) (lf 13691297868) (lf 1153040265150922822) (lf 999903581619609742)) (node (lf 69823216672799) (lf 1135020364117164086) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144036915530023070) (lf 1022435875822960708) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326217) (lf 999917870841004052) (lf 3326217) (lf 3326217))) (node (node (lf 11342766245) (lf 1144052852877934716) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 9371927887421373104206) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 7969786150348663422988) (lf 909421) (lf 909421)) (node (lf 3375425) (lf 8560226086891635212320) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 8191345248612301635616) (lf 155653)) (node (lf 12416524453) (lf 7600833264370896437278) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 138552290541646) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 7231952416195958210572) (lf 909411) (lf 909411))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 828759092486406192) (lf 9887797105876965343236)) (node (lf 131403519221903) (lf 9371756731943835041836) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 1022425976460066828) (lf 131406606491847) (lf 131406606491847)) (node (lf 958563) (lf 792711603769704462) (lf 958563) (lf 958563))) (node (node (lf 1252030385236410386) (lf 837765197128482862) (lf 1153040264211398712) (lf 1252030385236410386)) (node (lf 3825655861) (lf 9298140893534214635566) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 936838890701586468) (lf 1777753) (lf 1777753)) (node (lf 1153058409375531192) (lf 828752495148040212) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10805829785) (lf 112159112429644) (lf 8191327260602071187536) (lf 10805829785)) (node (lf 140200551768223) (lf 14630469686) (lf 140200551768223) (lf 140200551768223)) (node (lf 811043) (lf 1022439174492110918) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 140753058463764) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3211601) (lf 7674674287159932289060) (lf 1335435)) (node (lf 11745452195) (lf 10603642910) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 9372081014206750490710) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859787) (lf 1153030365653811212) (lf 1859787) (lf 1859787))) (node (node (lf 9961448981879765196810) (lf 3506557) (lf 140749300006960) (lf 9961448981879765196810)) (node (lf 3288719377) (lf 8486421102795223040044) (lf 3288719377) (lf 3288719377)) (node (lf 62127843418129) (lf 1022425976594284558) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 1153022669206519822) (lf 2056371) (lf 2056371))) (node (node (lf 14564139161) (lf 837768495797583924) (lf 972891874627551292) (lf 14564139161)) (node (lf 136351858360472) (lf 98963563135028) (lf 136351858360472) (lf 136351858360472)) (node (lf 14967087323) (lf 124806381404208) (lf 14967087323) (lf 14967087323)) (node (lf 1153060609606910172) (lf 96761050169364) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88253503491431971867082756) (lf 117656670568534) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441185969646010416) (lf 117660227125306) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1062977070778040484) (lf 7305550241306580729868) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326231) (lf 8560036935707285307424) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3490139) (lf 8560226089090658467876) (lf 1630343)) (node (lf 97318390292645) (lf 117658348077086) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 136354877866086) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 855761998686879758) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 927828393717252126) (lf 8560226095687728234544) (lf 3288473615)) (node (lf 1466419) (lf 9371981911925203976236) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 124807723646996) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 8191237152325639897102) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983952547978) (lf 102263507337270) (lf 7969930293024530235454) (lf 981886983952547978)) (node (lf 33539064504365) (lf 9298122882434240004148) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 1022421581366280248) (lf 16980353229) (lf 16980353229)) (node (lf 140203773386943) (lf 104457765879828) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1368103) (lf 1089648) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755716) (lf 9372062984415078187066) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266394310) (lf 1044912086343385100) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244331) (lf 7305739403486046912544) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1384601) (lf 3506535) (lf 7674701309857208188966) (lf 1384601)) (node (lf 34637904994343) (lf 9150620975343705309214) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104501263) (lf 1144040757645934694) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735087) (lf 7969714093854136991758) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 837764097751072812) (lf 7674701319752812838968) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 95665028251694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 1022425977802244128) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466164280) (lf 1153043559927758862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52231030431759) (lf 981886982408585274) (lf 8560226106682844512324) (lf 52231030431759)) (node (lf 4228243487) (lf 1144013269855240244) (lf 4228243487) (lf 4228243487)) (node (lf 140202699612375) (lf 127550328954940) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260675) (lf 140750642249748) (lf 3260675) (lf 3260675))) (node (node (lf 1384489) (lf 126452897808486) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 139651667968076) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642313) (lf 7969732107153134878732) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 7674728328156437577760) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 1153049058693939232) (lf 286739)) (node (lf 15637881001) (lf 9297933719155262193694) (lf 15637881001) (lf 15637881001)) (node (lf 5167996939) (lf 119861129461846) (lf 5167996939) (lf 5167996939)) (node (lf 811051) (lf 8560117989505461846028) (lf 811051) (lf 811051))) (node (node (lf 9731940491) (lf 3375481) (lf 7969822198936891752496) (lf 9731940491)) (node (lf 105015105872015) (lf 94565516623916) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 140752723214348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 7969786151448175050766) (lf 974931) (lf 974931))) (node (node (lf 204821) (lf 11678031918) (lf 1153049060304551992) (lf 204821)) (node (lf 8120639543) (lf 136351119769646) (lf 8120639543) (lf 8120639543)) (node (lf 1549304248486395928) (lf 1022413883576811558) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1007675) (lf 972867685371379732) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 1135019265344110668) (lf 1153042464845299792) (lf 2617548835)) (node (lf 1144019321196232862) (lf 917558) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 1044959922079203408) (lf 1859747) (lf 1859747)) (node (lf 3260687) (lf 738678303845810208) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3359063) (lf 990882084149493796) (lf 1597603)) (node (lf 6862972516324592599178) (lf 837756399626174494) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 136354072559706) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023323630321834) (lf 1153035863212032012) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 96217938927759) (lf 3408255) (lf 8560145030894435418160) (lf 96217938927759)) (node (lf 7583703085) (lf 113261241024556) (lf 7583703085) (lf 7583703085)) (node (lf 114912858316945) (lf 1022439170734014478) (lf 114912858316945) (lf 114912858316945)) (node (lf 1126035161941164210) (lf 972855590743670798) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1532063) (lf 12080021509) (lf 140751447654460) (lf 1532063)) (node (lf 94905178124558541550665770) (lf 9297996781644673400884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 936845486160740400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529118) (lf 936845484885409812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414894044227608580) (lf 14630821978) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4765294659) (lf 981886980865081402) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8559928838321111941132) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 7010555469509138186272) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335897) (lf 3342685) (lf 7674638259462424887334) (lf 335897)) (node (lf 130304007577765) (lf 119857371365406) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 16912449648) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484269) (lf 972855590743343118) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 1035914784774340638) (lf 1153040263674527792) (lf 5435957261)) (node (lf 12550840499) (lf 810743594062610478) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 124809468690452) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 7969885230639977381902) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832377997) (lf 1089590) (lf 8560262132181328658494) (lf 14832377997)) (node (lf 8389107765) (lf 126455917625396) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 1044959920468590648) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 122052099407892) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10847144907794660253730) (lf 16912449541) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15369609413) (lf 9298086866831360507980) (lf 15369609413) (lf 15369609413)) (node (lf 9076870067985174806694) (lf 6493974566855176880140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 1153022670414479392) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033271307) (lf 3359083) (lf 1153030367398641702) (lf 5033271307)) (node (lf 34637770743823) (lf 6862972516317008347180) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644899552838074382) (lf 1144052852273938544) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 1153009475066789902) (lf 16040911023) (lf 16040911023))) (node (node (lf 172051) (lf 981879285827190828) (lf 7674728341350577111096) (lf 172051)) (node (lf 101167217918116) (lf 9297996778346138517550) (lf 101167217918116) (lf 101167217918116)) (node (lf 5973401671) (lf 1022439171941974048) (lf 5973401671) (lf 5973401671)) (node (lf 141303956299961) (lf 792721498568917012) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 105014166282383) (lf 1035930177802911802) (lf 1153042464039993412) (lf 105014166282383)) (node (lf 34638576148511) (lf 12482723894) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202699579599) (lf 17181925436) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 1044943972181000212) (lf 3547567) (lf 3547567))) (node (node (lf 7046766631) (lf 1144040758115811430) (lf 7046766631) (lf 7046766631)) (node (lf 1035941177349128326) (lf 8043744299713359953998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915945) (lf 6494001588452941152268) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391803) (lf 1153029267484344352) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 792723698397610020) (lf 1204357)) (node (lf 3959791659) (lf 7895990176750040891422) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 14362214486) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 1044912086343712780) (lf 1941731) (lf 1941731))) (node (node (lf 11611021453) (lf 3473785) (lf 855780690384879664) (lf 11611021453)) (node (lf 8781442908838841073806) (lf 837764096207568940) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125265038) (lf 1022407284896333838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 679987) (lf 1153018271159943182) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 1035923580867362862) (lf 999903577189630012) (lf 2214797333)) (node (lf 8120639529) (lf 1135002771931398190) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 1022424878693253158) (lf 16711884953) (lf 16711884953)) (node (lf 2056379) (lf 792724797103849492) (lf 2056379) (lf 2056379))) (node (node (lf 11476967587) (lf 13825515598) (lf 1153043564893814872) (lf 11476967587)) (node (lf 4228358177) (lf 1035953265466703926) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280644) (lf 1044959923018727518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 8560027928508030550048) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3227993) (lf 7674728330355460833316) (lf 172037)) (node (lf 26941055082509) (lf 7896134291938117009438) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 1135026961187209306) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 1153042460281896972) (lf 7584194637) (lf 7584194637))) (node (node (lf 6420178585566483398790) (lf 3539327) (lf 8117450194722365145136) (lf 6420178585566483398790)) (node (lf 97318524526761) (lf 125355869110316) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027440272) (lf 124805307432980) (lf 14027440272) (lf 14027440272)) (node (lf 8389566565) (lf 140747018305550) (lf 8389566565) (lf 8389566565))) (node (node (lf 1532043) (lf 1026919680147488820) (lf 999920069864292412) (lf 1532043)) (node (lf 11585104751532957909034) (lf 9298077846437966217268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 191323345494106) (lf 1022439173015715888) (lf 191323345494106) (lf 191323345494106)) (node (lf 115457101795695841518534718) (lf 1044931877552914452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413531813) (lf 119855693824090) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 12483166266) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 792710503452540940) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 7969786161343779700768) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187975) (lf 3391845) (lf 7674674288259443916838) (lf 1187975)) (node (lf 1062946280693907620) (lf 126454441230366) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707800064226900869260) (lf 139654889193596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 6051252710184853962766) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 1134993976442454046) (lf 1153043562209460272) (lf 9731956877)) (node (lf 12550824083) (lf 8043591159733843034158) (lf 12550824083) (lf 12550824083)) (node (lf 14832787653) (lf 1022407286104293408) (lf 14832787653) (lf 14832787653)) (node (lf 16712130775) (lf 8191291195521168441358) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128799) (lf 8926396470) (lf 1153043563148984382) (lf 4228128799)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 107758783856700) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304291885304) (lf 936853181466918932) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 127004935774371) (lf 17046757502) (lf 127004935774371) (lf 127004935774371)) (node (lf 56630687899719) (lf 119860458373196) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 7674566187574735667212) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522863) (lf 990879885126238240) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11476770955) (lf 3285391) (lf 1153035864956862502) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 9297942734051098345516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945543) (lf 1022405085738827788) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129856913457) (lf 7969732108252646506510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182836929063844724740) (lf 1026915281966759980) (lf 8191246182614638837816) (lf 10182836929063844724740)) (node (lf 12349513892) (lf 8412643134799017001006) (lf 12349513892) (lf 12349513892)) (node (lf 135804250415303) (lf 1022408385884373028) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185305) (lf 882793492458504212) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14966579343) (lf 1135009369739460666) (lf 8191291226307494019142) (lf 14966579343)) (node (lf 69823216705567) (lf 112157702848566) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144036915530088654) (lf 140752723623998) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227913) (lf 999913472794427412) (lf 3227913) (lf 3227913))) (node (node (lf 3825606697) (lf 139646903238768) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 119860592590926) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129425576) (lf 7231916387398939181068) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522875) (lf 1153030366995988512) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 8191147092427720228900) (lf 1204359)) (node (lf 11745468587) (lf 837756396002263070) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 8486529212276024311894) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 8191237151226128269324) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 3391869) (lf 972874282441343024) (lf 1171471)) (node (lf 1450033) (lf 7600977387255553949740) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 78071969841166) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023635) (lf 7305739393590442262542) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 1135002772535476270) (lf 140750642249788) (lf 5972959257)) (node (lf 101716906541208) (lf 963869282075590708) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844770185298) (lf 140752723427366) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14020088513050675216444) (lf 936839987327189012) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013887651) (lf 113258758275150) (lf 1153049062854688862) (lf 12013887651)) (node (lf 4094107697) (lf 918836586081779770) (lf 4094107697) (lf 4094107697)) (node (lf 130307766132901) (lf 5903597691702104670220) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211543) (lf 7231871362397781671968) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1351813) (lf 3359067) (lf 7969885242734605287460) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 9150512888952648220702) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 136354743648356) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 738668406630416398) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574514024582) (lf 86870478733342) (lf 1153030368069730352) (lf 7600842271574514024582)) (node (lf 797232803100295312) (lf 139649520484396) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586627) (lf 124806918242324) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 1153025967741452302) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550660235) (lf 1135006071070359604) (lf 140753058463804) (lf 12550660235)) (node (lf 1126004372998078634) (lf 117659824472116) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810651) (lf 140749300523056) (lf 1810651) (lf 1810651)) (node (lf 141304358887647) (lf 882806686598234132) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412490009117514285188) (lf 15301910628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1026922977138868282) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 891789696731086860) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211559) (lf 1153018272367902752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253509) (lf 3359079) (lf 936839987327369254) (lf 1253509)) (node (lf 1062946280693858444) (lf 139648580960286) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 1144039658134306916) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 720654009731645454) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 810742499852582956) (lf 936849882932019256) (lf 10805715085)) (node (lf 33538930286613) (lf 837765192095285294) (lf 33538930286613) (lf 33538930286613)) (node (lf 14497235140) (lf 87967574491168) (lf 14497235140) (lf 14497235140)) (node (lf 1144050661371723990) (lf 8560262105793049591822) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 52231030448159) (lf 138547391594550) (lf 8560181070686570725444) (lf 52231030448159)) (node (lf 8523341883) (lf 9371972909123995729972) (lf 8523341883) (lf 8523341883)) (node (lf 52232641437727) (lf 124808529051708) (lf 52232641437727) (lf 52232641437727)) (node (lf 17249042680) (lf 140750239547412) (lf 17249042680) (lf 17249042680))) (node (node (lf 8486285992611741450374) (lf 1135032459349426276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504451858498) (lf 126457528238156) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 66528037642341) (lf 1153009474932572172) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522869) (lf 7674701306558673305632) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1400971) (lf 3457393) (lf 8560280133385698639910) (lf 1400971)) (node (lf 97318524477583) (lf 7527082324569524437036) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945487) (lf 1022418279878557708) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510795824) (lf 7674593210272011567118) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243022086067363844) (lf 1135001673023848492) (lf 8191291218610912624696) (lf 1243022086067363844)) (node (lf 3825655847) (lf 117659421818926) (lf 3825655847) (lf 3825655847)) (node (lf 1108007568621101266) (lf 124805576097828) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153058410315186392) (lf 999887084514967572) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1318945) (lf 13691314252) (lf 8191345269503022563398) (lf 1318945)) (node (lf 69823216607263) (lf 14362001462) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144036915261587614) (lf 1022439174357893188) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3195149) (lf 1044953867785797652) (lf 3195149) (lf 3195149))) (node (node (lf 11879653543) (lf 6420241643651337650206) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 125358150811726) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 8117360102938608271372) (lf 893027) (lf 893027)) (node (lf 3408193) (lf 1153035864554209312) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155659) (lf 3195205) (lf 1153042461624074272) (lf 155659)) (node (lf 15637749925) (lf 7895981169550786134046) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 139651802185806) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 7305739392490930634764) (lf 909387) (lf 909387))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 7010591507102250238000) (lf 81000834017446539126980612)) (node (lf 105015105904807) (lf 837764092583657516) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439662223) (lf 1022431474018287628) (lf 122609439662223) (lf 122609439662223)) (node (lf 958547) (lf 7010555459613533536270) (lf 958547) (lf 958547))) (node (node (lf 1252047977422454802) (lf 837765197262700590) (lf 1153042463234687032) (lf 1252047977422454802)) (node (lf 31339772813353) (lf 125356003328046) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549287205854838808) (lf 1022439172210409508) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1024123) (lf 90163980304404) (lf 1024123) (lf 1024123))) (node (node (lf 10805829777) (lf 1117004866700378188) (lf 8560262142076933308496) (lf 10805829777)) (node (lf 105015844126878) (lf 1135026961187029046) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876195) (lf 1044959921408114758) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 6125057710773940551712) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3244369) (lf 8560118002699601379364) (lf 1597579)) (node (lf 12550791339) (lf 1116979577059983390) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 125358956118106) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 7969930265536739541004) (lf 1859755) (lf 1859755))) (node (node (lf 9961593097067841052682) (lf 3539325) (lf 7231979457584931782704) (lf 9961593097067841052682)) (node (lf 7583703087) (lf 918828889500385324) (lf 7583703087) (lf 7583703087)) (node (lf 12396576851988690042896) (lf 936826794463068174) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 855761998687207438) (lf 1859795) (lf 1859795))) (node (node (lf 118759605141657) (lf 918833288956182580) (lf 990906273405468732) (lf 118759605141657)) (node (lf 1116994424494424216) (lf 1135006070465806388) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14832853195) (lf 138000520937520) (lf 14832853195) (lf 14832853195)) (node (lf 140754468946140) (lf 855780690384781332) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 88255274378863047984037892) (lf 117656804786262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441185969646010400) (lf 963872582355566650) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8707908163813707907236) (lf 7674485122781442850828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178785) (lf 1153012774809681952) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204817) (lf 3539291) (lf 1153035864822644772) (lf 204817)) (node (lf 97318390292621) (lf 9150548917749667250206) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 138553901154406) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 882783596853755918) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 981871589245796382) (lf 1153035865627951152) (lf 5435957263)) (node (lf 3691421747) (lf 1135001672419770412) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 124807857881108) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 8560172033800502018062) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319053) (lf 112159112134710) (lf 8117504245614475083838) (lf 1319053)) (node (lf 68723570860085) (lf 119858847760436) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810637) (lf 1022424879901212728) (lf 1810637) (lf 1810637)) (node (lf 9445881521099734106334) (lf 107756703416340) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30239724216359) (lf 1106032) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758931139) (lf 9372080998813587701818) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394278) (lf 140746883760140) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375405) (lf 7674674284960909033504) (lf 3375405) (lf 3375405)))) (node (node (node (lf 756688309946728580) (lf 3539303) (lf 1153025969352065062) (lf 756688309946728580)) (node (lf 26941189316623) (lf 9372080983420424912926) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 9298276032309361573990) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 8117288046444081840142) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 918828890909671468) (lf 8560145035292481929272) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 1135002771930923054) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401683) (lf 1022431475360464928) (lf 5973401683) (lf 5973401683)) (node (lf 13872496543863466033208) (lf 1153049057485979662) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805829775) (lf 12483338298) (lf 1153035866970128452) (lf 10805829775)) (node (lf 8523341871) (lf 9298276004821570879540) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612367) (lf 127558583386172) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293443) (lf 936857579513495572) (lf 3293443) (lf 3293443))) (node (node (lf 2751782949) (lf 1117019160485757030) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 9298185946023162839116) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 8191093036038052151308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277113) (lf 7969876233336327274528) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 7674593222366639472676) (lf 548899)) (node (lf 8560118009301034123428) (lf 9371720695450234617886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 9371927891819419615318) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1153022669072302092) (lf 614443) (lf 614443))) (node (node (lf 11610988683) (lf 3408249) (lf 8191183127821809025072) (lf 11610988683)) (node (lf 131403384938639) (lf 1144008871808253996) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 140754333827084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974899) (lf 8117360104038119899150) (lf 974899) (lf 974899))) (node (node (lf 270361) (lf 11678048302) (lf 891817184522125372) (lf 270361)) (node (lf 66524279136297) (lf 138550143057966) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885015) (lf 1022418281623388198) (lf 16711885015) (lf 16711885015)) (node (lf 2072827) (lf 999889283538255892) (lf 2072827) (lf 2072827))) (node (node (lf 2886000675) (lf 963883579015348302) (lf 1153043564356943952) (lf 2886000675)) (node (lf 139650795946142) (lf 16643981366) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876069) (lf 140751447810128) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7231862355198526914592) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 1044925280483246116) (lf 7158066364012550996100)) (node (lf 1417261) (lf 9297996769550045495326) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 138553095848026) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941613) (lf 8560262104693537964044) (lf 1941613) (lf 1941613))) (node (node (lf 113811198713999) (lf 3441023) (lf 1153025970023153712) (lf 113811198713999)) (node (lf 62125695672337) (lf 117659287601196) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027440332) (lf 1044959917650018318) (lf 14027440332) (lf 14027440332)) (node (lf 8389599349) (lf 990869989521588238) (lf 8389599349) (lf 8389599349))) (node (node (lf 1794207) (lf 12080685108) (lf 999917870841004092) (lf 1794207)) (node (lf 11585104751533025091634) (lf 9371783757939645825076) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1810525) (lf 1022431476434206768) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 972874282441244692) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413499043) (lf 14630838362) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 9298140900131284402234) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1152999579327774732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326241) (lf 7231916398394055458848) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598041) (lf 3318163) (lf 7969786164642314584102) (lf 598041)) (node (lf 130304007577741) (lf 9298140884738121613342) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 17046683760) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 999877188910219278) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 86870344990750) (lf 8191345257408394657840) (lf 3288604689)) (node (lf 12148170915) (lf 7527082325669036064814) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 127558583386132) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 1153030365788028942) (lf 7986667575) (lf 7986667575))) (node (node (lf 14765260940) (lf 1105974) (lf 1153040264614051902) (lf 14765260940)) (node (lf 8389107757) (lf 12080513076) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938767) (lf 140752723574840) (lf 52232909938767) (lf 52232909938767)) (node (lf 9408965512754617893054) (lf 127550328635412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144912192706764834) (lf 16912523388) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1026932878448541828) (lf 117661435084876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 6789122472035066576908) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 855771894291857440) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2885804043) (lf 3391851) (lf 8117504232420335550502) (lf 2885804043)) (node (lf 34637770711055) (lf 95669054717996) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 16845135932) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 6493992582353198022670) (lf 17114718415) (lf 17114718415))) (node (node (lf 5570207763) (lf 11543085061) (lf 8560172056890246201400) (lf 5570207763)) (node (lf 12349513906) (lf 9371783754641110941742) (lf 12349513906) (lf 12349513906)) (node (lf 6376054855) (lf 1044959918857977888) (lf 6376054855) (lf 6376054855)) (node (lf 136905775456473) (lf 828750296124751892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 122606352326799) (lf 102263507779642) (lf 1153043563551637572) (lf 122606352326799)) (node (lf 69823216705591) (lf 102262098051126) (lf 69823216705591) (lf 69823216705591)) (node (lf 122609976598687) (lf 1022424880303865918) (lf 122609976598687) (lf 122609976598687)) (node (lf 3383707) (lf 140750776483860) (lf 3383707) (lf 3383707))) (node (node (lf 3288670245) (lf 1144040758250029158) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575395639430) (lf 117661569302606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 7674593209172499939340) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440955) (lf 7674737335355692335136) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7010555471708161441828) (lf 1335429)) (node (lf 3959808043) (lf 95668115193886) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 136353804124246) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 140746884087820) (lf 2056429) (lf 2056429))) (node (node (lf 13758505101) (lf 3187075) (lf 882802288551755824) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 9150422824656682041388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092016033906830) (lf 1022408384407977998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111830139851395718072385586) (lf 828740400788733966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 95666438012974) (lf 1044939574134423612) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 1144009971320356910) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136354006220952) (lf 936839988602601510) (lf 136354006220952) (lf 136354006220952)) (node (lf 2072701) (lf 828753594659684372) (lf 2072701) (lf 2072701))) (node (node (lf 12013838499) (lf 13825531982) (lf 1153049062452035672) (lf 12013838499)) (node (lf 4228325425) (lf 1135043453861691446) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280612) (lf 140753059471464) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293461) (lf 1153011675298037792) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3277145) (lf 8560172045895129923620) (lf 303109)) (node (lf 33538393350157) (lf 8043708244528061857822) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458639373) (lf 9372081016405773746266) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 1153043559793541132) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600770206283894702214) (lf 774706006386376734) (lf 1153029268558086192) (lf 7600770206283894702214)) (node (lf 97318524526737) (lf 11543642156) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027423888) (lf 124805575901204) (lf 14027423888) (lf 14027423888)) (node (lf 8389566517) (lf 7674701296663068655630) (lf 8389566517) (lf 8389566517))) (node (node (lf 1794187) (lf 98964972896308) (lf 140752253059132) (lf 1794187)) (node (lf 12819325107) (lf 113261777895476) (lf 12819325107) (lf 12819325107)) (node (lf 191323345494092) (lf 1044959919931719728) (lf 191323345494092) (lf 191323345494092)) (node (lf 141304358953199) (lf 140749299908628) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125905692598437) (lf 1117012563415990362) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161600707) (lf 136351925076026) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 828739301008375820) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260709) (lf 8117360113933724549152) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253511) (lf 3424613) (lf 8191183122324250886182) (lf 1253511)) (node (lf 8707655931444491223180) (lf 10604118046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 9150621013826612281444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 6125039686479826386958) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 1134993976576671774) (lf 1153049059767681072) (lf 10805715087)) (node (lf 837768498751226002) (lf 98967723868206) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832836805) (lf 1022408385615937568) (lf 14832836805) (lf 14832836805)) (node (lf 17114783975) (lf 8560226076996030562318) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612447) (lf 9060614198) (lf 1153049060707205182) (lf 6375612447)) (node (lf 4228341815) (lf 8486529193584326639668) (lf 4228341815) (lf 4228341815)) (node (lf 52232909873183) (lf 124807723647036) (lf 52232909873183) (lf 52232909873183)) (node (lf 141304291885304) (lf 990896377800671252) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 127005338443943) (lf 125353251962980) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 981896876469731404) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 7969714092754625363980) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375413) (lf 999887084515196960) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13624254603) (lf 3375473) (lf 8560262118987189125158) (lf 13624254603)) (node (lf 105015240155307) (lf 9371729710346070769708) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967751) (lf 1022407284762116108) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 8560027918612425900046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1243006692703223812) (lf 94566926385196) (lf 8560181064089500958776) (lf 1243006692703223812)) (node (lf 31339772796967) (lf 8486430111093989425198) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631495) (lf 1022413883442593828) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956185273) (lf 891800691847462932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966841503) (lf 981896878013235276) (lf 8560226107782356140102) (lf 14966841503)) (node (lf 34638307647519) (lf 1135019264605519926) (lf 34638307647519) (lf 34638307647519)) (node (lf 1004422578034032798) (lf 1022425980218163268) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260681) (lf 1044949469739221012) (lf 3260681) (lf 3260681))) (node (node (lf 7046832169) (lf 1135043454599921784) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 981897975981359182) (lf 5973286983) (lf 5973286983)) (node (lf 136355080093864) (lf 7305703363693911605260) (lf 136355080093864) (lf 136355080093864)) (node (lf 3244349) (lf 7969930276531855818784) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 8560081973902582349860) (lf 1335431)) (node (lf 11611234467) (lf 918821190502891550) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 9150621006130030886998) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 1153029266142167052) (lf 2056431) (lf 2056431))) (node (node (lf 43432789811215) (lf 3416479) (lf 990888681219260464) (lf 43432789811215)) (node (lf 3288719405) (lf 7896125292435443646508) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434569) (lf 124804099702798) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023603) (lf 7674674275065304383502) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 1144009971790233646) (lf 936857579513495612) (lf 5973155865)) (node (lf 136351858458792) (lf 12080037940) (lf 136351858458792) (lf 136351858458792)) (node (lf 12765696389844770185290) (lf 140754334040102) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 14020088513050138345532) (lf 972868784883023892) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8338730055520019054755) (lf 1135020364855738446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107681) (lf 8043708259921224646714) (lf 4094107681) (lf 4094107681)) (node (lf 128108474179749) (lf 6493893502061884063756) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227927) (lf 7305658338692754096160) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1613957) (lf 3391835) (lf 8560181053094384680996) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 9298086841542593069086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 138553766936676) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 792711602964168718) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 837756401035460638) (lf 7969930285327948841008) (lf 1187857)) (node (lf 97318457409680) (lf 9371972904725949218860) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586579) (lf 6644269076) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 7305793436785970806798) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698373279) (lf 1135006071204577332) (lf 7969885257028256448574) (lf 14698373279)) (node (lf 4094124085) (lf 8486466143189543338036) (lf 4094124085) (lf 4094124085)) (node (lf 139103053766861) (lf 140754334122032) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304358887615) (lf 936849882931986452) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526037914533249156) (lf 15301927012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953832472922519257092) (lf 9298185936127558189114) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608413863) (lf 936825693675880460) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227943) (lf 828750296393383968) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384581) (lf 3408231) (lf 990883183661121574) (lf 1384581)) (node (lf 1433647) (lf 8486529181489698734110) (lf 1433647) (lf 1433647)) (node (lf 52232238784583) (lf 9298276031209849946212) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927759) (lf 7231844330904412749838) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 810742499986800684) (lf 999900278654730296) (lf 11879456909)) (node (lf 31339638464533) (lf 963865983540707374) (lf 31339638464533) (lf 31339638464533)) (node (lf 14765670596) (lf 124805307662368) (lf 14765670596) (lf 14765670596)) (node (lf 2039929) (lf 1153040261392826382) (lf 2039929) (lf 2039929))) (node (node (lf 4228112399) (lf 138547525812278) (lf 1153030369411907652) (lf 4228112399)) (node (lf 4228309039) (lf 1035926877858742324) (lf 4228309039) (lf 4228309039)) (node (lf 69825364418591) (lf 118753900298300) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162371) (lf 936856480001851412) (lf 3162371) (lf 3162371))) (node (node (lf 1035920284480454790) (lf 1135032459483644004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12027736550504854519879) (lf 13691125836) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 62129454227529) (lf 6493992581253686394892) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408183) (lf 8117423164328507850784) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1663115) (lf 3482023) (lf 1153042462026727462) (lf 1663115)) (node (lf 131403519221927) (lf 7896017206044386557996) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 76972458213388) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488242360368) (lf 8191102044336818536462) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3691241497) (lf 1144008872278605868) (lf 8560226100085774745656) (lf 3691241497)) (node (lf 4228309031) (lf 9150548926545760272430) (lf 4228309031) (lf 4228309031)) (node (lf 1108004270019068102) (lf 1022424878559035428) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153058410315186360) (lf 1044923081459761172) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214846489) (lf 1026932874152804428) (lf 1153042464174211142) (lf 2214846489)) (node (lf 105015911243935) (lf 1035945568885194806) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 1044959921273897028) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 140751984590868) (lf 3244301) (lf 3244301))) (node (node (lf 12416524455) (lf 774706000950558750) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 126457662455886) (lf 7047028805) (lf 7047028805)) (node (lf 1007725) (lf 8560081960708442816524) (lf 1007725) (lf 1007725)) (node (lf 3473729) (lf 8191327234213792120864) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286731) (lf 3227973) (lf 8560289137286418513952) (lf 286731)) (node (lf 12416589993) (lf 94568603549726) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1035941171509903438) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 7674674273965792755724) (lf 909355) (lf 909355))) (node (node (lf 9887797121270128132100) (lf 3539315) (lf 7231952435987167510576) (lf 9887797121270128132100)) (node (lf 96218744414351) (lf 918828887084285996) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 1022439170599796748) (lf 131405532684431) (lf 131405532684431)) (node (lf 958515) (lf 7231916388498450808846) (lf 958515) (lf 958515))) (node (node (lf 1252047979033067538) (lf 918829990421299246) (lf 8560289150480558047288) (lf 1252047979033067538)) (node (lf 66524279136309) (lf 126455514972206) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248486510616) (lf 1044959919126413348) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1040507) (lf 882795691481792532) (lf 1040507) (lf 1040507))) (node (node (lf 88521290481808) (lf 1117004866834595916) (lf 1153040265822011472) (lf 88521290481808)) (node (lf 139650796044462) (lf 15301640246) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 140750776721478) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 6493992592248802672672) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3260753) (lf 855774093315112996) (lf 1335443)) (node (lf 12550758563) (lf 7527109338470707314718) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 126458467762266) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 8191291194421656813580) (lf 2056395) (lf 2056395))) (node (node (lf 9961593105863934074890) (lf 3359103) (lf 7305766433879904206896) (lf 9961593105863934074890)) (node (lf 3288703017) (lf 9150503889449974857772) (lf 3288703017) (lf 3288703017)) (node (lf 12396716465226540187664) (lf 1022431474152505358) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859763) (lf 882783596854083598) (lf 1859763) (lf 1859763))) (node (node (lf 1302675) (lf 918833289090400308) (lf 999913472794427452) (lf 1302675)) (node (lf 1531963) (lf 102266661453876) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 1022424879364341808) (lf 14967070931) (lf 14967070931)) (node (lf 139105000063196) (lf 882802288551657492) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88255274414891845003001860) (lf 1135024762902249558) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441185969645944864) (lf 9298122885732774887482) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1044961022799544484) (lf 7969633027961332547596) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211553) (lf 6789194540624220913696) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3195229) (lf 6789194543922755797030) (lf 335889)) (node (lf 95119232770189) (lf 9298122870339612098590) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 139653412798566) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676909) (lf 891790796242714638) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 10604290078) (lf 8191327243009885143088) (lf 2214731789)) (node (lf 3959857203) (lf 1144008871808729132) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 124808529051668) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 1153029266276384782) (lf 8523800631) (lf 8523800631))) (node (node (lf 1810593) (lf 113258757996598) (lf 8560226103384309628990) (lf 1810593)) (node (lf 68723570860077) (lf 9298140896832749518900) (lf 68723570860077) (lf 68723570860077)) (node (lf 2072797) (lf 1022425979412856888) (lf 2072797) (lf 2072797)) (node (lf 9445881521099734106302) (lf 114354578489364) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 56628540203047) (lf 16644087928) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 113263388508236) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 6051252709085342334988) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391789) (lf 8191183119025716002848) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138699) (lf 3260777) (lf 7674728331454972461094) (lf 1138699)) (node (lf 34637904994319) (lf 6641611587432091074604) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364581849158054887438) (lf 9372081023002843512934) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 8191075022739054264334) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 918828891043889196) (lf 1153025970560024632) (lf 7674638256168252850316)) (node (lf 93091568007182266614972436) (lf 102266258800686) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775721031) (lf 1022435873407041568) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543862660726840) (lf 738678302235164692) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12819112095) (lf 12483354682) (lf 8560262135479863541828) (lf 12819112095)) (node (lf 8523341855) (lf 9372080995515052818484) (lf 8523341855) (lf 8523341855)) (node (lf 122610245034143) (lf 17180680252) (lf 122610245034143) (lf 122610245034143)) (node (lf 3416479) (lf 972886377069330452) (lf 3416479) (lf 3416479))) (node (node (lf 3288670247) (lf 1135033558861054054) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 9298194953222417596492) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 8560027917512914272268) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309881) (lf 8191237162221244547104) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 9518817198302440800260) (lf 3211591) (lf 7969741127546529169444) (lf 9518817198302440800260)) (node (lf 1400875) (lf 783713200205316126) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 125358687682646) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 855760899175579660) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758472331) (lf 3424633) (lf 8560118009296671146032) (lf 13758472331)) (node (lf 7010555477762724118670) (lf 7527109346167288709164) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 124804099375118) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811091) (lf 8191147080333092323342) (lf 811091) (lf 811091))) (node (node (lf 466969) (lf 1026916381478387758) (lf 936853181466918972) (lf 466969)) (node (lf 66524279136281) (lf 9298185929530488422446) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564384921) (lf 91266109374502) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 1044925280483049492) (lf 2089211) (lf 2089211))) (node (node (lf 3422871587) (lf 981897977524863054) (lf 1153049061915164752) (lf 3422871587)) (node (lf 4228358201) (lf 16912449590) (lf 4228358201) (lf 4228358201)) (node (lf 64328477483045) (lf 140752723771472) (lf 64328477483045) (lf 64328477483045)) (node (lf 3195157) (lf 7305649331493499338784) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3178841) (lf 140748494700580) (lf 1089541)) (node (lf 33538124898317) (lf 112160789856286) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140421) (lf 139652607492186) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 1153040261258608652) (lf 7584194661) (lf 7584194661))) (node (node (lf 113810124955787) (lf 3473791) (lf 7674728336952530599984) (lf 113810124955787)) (node (lf 7583703081) (lf 119858310889516) (lf 7583703081) (lf 7583703081)) (node (lf 114912791199888) (lf 140752723230734) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121131109) (lf 999877188910546958) (lf 8121131109) (lf 8121131109))) (node (node (lf 1532051) (lf 12080701492) (lf 1044953867785797692) (lf 1532051)) (node (lf 11585104751533025091626) (lf 112162266251316) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 68725718605901) (lf 936845487771353136) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544902398014) (lf 990888681219162132) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125905692565667) (lf 1026940570868416602) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 125356808634426) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 720652908340871180) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178789) (lf 7305703374689027883040) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598057) (lf 3514795) (lf 8560081975002093977638) (lf 598057)) (node (lf 130303739076749) (lf 9371927861033094037534) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 138555109113976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 1044913185855012878) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5436088337) (lf 86870479208478) (lf 8560280138883256778800) (lf 5436088337)) (node (lf 12148170899) (lf 7600869301964008489006) (lf 12148170899) (lf 12148170899)) (node (lf 14832836819) (lf 17181728788) (lf 14832836819) (lf 14832836819)) (node (lf 17114800375) (lf 7969930266636251168782) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302559) (lf 125353251864630) (lf 8191345265104976052286) (lf 1302559)) (node (lf 68723570810925) (lf 136351522422836) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451415) (lf 104460248924220) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304359002361) (lf 17180360724) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10847144912193109426215) (lf 16912539772) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1630279) (lf 963882477960216652) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 7231844329804901122060) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408175) (lf 936836688792485920) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597722763) (lf 3457387) (lf 8191291208715307974694) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 783720900679024684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945547) (lf 1022395190134030348) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718383) (lf 6789140487533087719438) (lf 17114718383) (lf 17114718383))) (node (node (lf 1466515) (lf 11543814188) (lf 1153029269094957112) (lf 1466515)) (node (lf 101167217918116) (lf 112161863598126) (lf 101167217918116) (lf 101167217918116)) (node (lf 103367511432038939215151174) (lf 140752723378208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456441) (lf 87964957016084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122608365609119) (lf 102263641997370) (lf 1153049061109858372) (lf 122608365609119)) (node (lf 34638576082975) (lf 1135009369000722486) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699579551) (lf 936853182742134846) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178761) (lf 972891874627551252) (lf 3178761) (lf 3178761))) (node (node (lf 3825541157) (lf 138547391594608) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575865442438) (lf 963883577471844430) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136355080093924) (lf 6789194529629104635916) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473723) (lf 8191246169420499304480) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 7674638258362913259556) (lf 1597573)) (node (lf 3959775243) (lf 98966650126366) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 138552827412566) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 8117423153333391573004) (lf 1941707) (lf 1941707))) (node (node (lf 13758734477) (lf 3219847) (lf 891809487940714544) (lf 13758734477)) (node (lf 8781505959783715618958) (lf 9297996777246626889772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1022413881966198798) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 7010591488410552565774) (lf 2056439) (lf 2056439))) (node (node (lf 5972893717) (lf 95666572230702) (lf 140750239547452) (lf 5972893717)) (node (lf 136901614280873) (lf 9298276001523035996206) (lf 136901614280873) (lf 136901614280873)) (node (lf 1794139) (lf 1022431475763118118) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347548) (lf 91263491948564) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11476983971) (lf 1035941173053407310) (lf 1153043565162250332) (lf 11476983971)) (node (lf 4228325409) (lf 1144052852273938486) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076771388835266596) (lf 140754334580840) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326229) (lf 6494001599448057430048) (lf 3326229) (lf 3326229)))) (node (node (node (lf 565253) (lf 3293529) (lf 1153029267752779812) (lf 565253)) (node (lf 33538124849165) (lf 113260301500446) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 126459138850916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 1153049057351761932) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842263877932630150) (lf 810734803405406238) (lf 7674737344151785357360) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 136350985551916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 124805710135316) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 7969849201842958352398) (lf 7852564533) (lf 7852564533))) (node (node (lf 1794235) (lf 98965107114036) (lf 1044957166320730172) (lf 1794235)) (node (lf 12819325099) (lf 8486430114392524308532) (lf 12819325099) (lf 12819325099)) (node (lf 14832853197) (lf 140749300326448) (lf 14832853197) (lf 14832853197)) (node (lf 141304358953183) (lf 101159096746004) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 125906229502117) (lf 1135026961187028997) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 138550948364346) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 76969840640012) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309861) (lf 8191147090228696973344) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384583) (lf 3457381) (lf 8560118003799113007142) (lf 1384583)) (node (lf 1062946280693907596) (lf 136350046027806) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 9298194966416557129828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 6493974567954688507918) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 783720902088310828) (lf 855785088431390776) (lf 11879456911)) (node (lf 1482805) (lf 8486313017503677579310) (lf 1482805) (lf 1482805)) (node (lf 120960776290500) (lf 1022413883174158368) (lf 120960776290500) (lf 120960776290500)) (node (lf 17114783959) (lf 1153035863346249742) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636831121423) (lf 136348368306230) (lf 7674737355146901635140) (lf 34636831121423)) (node (lf 4228341807) (lf 1026919678603984948) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451359) (lf 108858295500860) (lf 69825364451359) (lf 69825364451359)) (node (lf 17249059068) (lf 999903577189629972) (lf 17249059068) (lf 17249059068))) (node (node (lf 127005338427555) (lf 125353386180708) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027664488512367419458) (lf 9298140910026889052236) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 62129454243881) (lf 8191075021639542636556) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424565) (lf 1044923081459990560) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171595) (lf 3408241) (lf 1153040263003439142) (lf 1171595)) (node (lf 97318524510351) (lf 810742494550982700) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 1022408384273760268) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 1153011674090078222) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182836929063844724740) (lf 94567060602924) (lf 1153030368606601272) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 927837188266770478) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068487) (lf 1022418281489170468) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956054201) (lf 936836688792256532) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 122608365592719) (lf 13690830853) (lf 1153035867104346182) (lf 122608365592719)) (node (lf 69823216672815) (lf 13825065014) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144036915530088606) (lf 1022431477776384068) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293449) (lf 140751447654420) (lf 3293449) (lf 3293449))) (node (node (lf 7046897705) (lf 1144052852743716988) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 9298140911126400680014) (lf 7047028807) (lf 7047028807)) (node (lf 136355080077480) (lf 7674638245168773726220) (lf 136355080077480) (lf 136355080077480)) (node (lf 3350935) (lf 8191291205416773091360) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1153018272636338212) (lf 1597575)) (node (lf 12550774955) (lf 927828389891850270) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 9298194958719975735382) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 7674737324360576057356) (lf 1958091) (lf 1958091))) (node (node (lf 43432789794827) (lf 3441021) (lf 999895880608219184) (lf 43432789794827)) (node (lf 62125695688749) (lf 8043699245025388494892) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 1022421578547707918) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056419) (lf 8191183109130111352846) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 98964972421172) (lf 1044943972181000252) (lf 12416458905)) (node (lf 136351858458776) (lf 1026919677798301748) (lf 136351858458776) (lf 136351858458776)) (node (lf 12765696388745191374922) (lf 1022418282294476848) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 114852565098911132447113276) (lf 140748628738068) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (node (lf 4094042145) (lf 113262180548666) (lf 4094042145) (lf 4094042145)) (node (lf 130307497435301) (lf 6789041407241773760524) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277079) (lf 7674593220167616217120) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171591) (lf 3440987) (lf 1153030367264423972) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 9371873817837565493278) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 139653278580836) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 828740400520003598) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 837756401169678366) (lf 8117504237917893689392) (lf 1140973581)) (node (lf 97318457376912) (lf 1035922479812231212) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761491) (lf 15234203668) (lf 1761491) (lf 1761491)) (node (lf 8121147479) (lf 7674728318260832927758) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373267) (lf 1144013270325116980) (lf 8117459209618201296958) (lf 14698373267)) (node (lf 4094124077) (lf 963869283820683316) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 101161714024504) (lf 14832853197) (lf 14832853197)) (node (lf 141304358756543) (lf 1044936275599491092) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8412526040113556504708) (lf 15436128358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 9371972912422530613306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 972854491231715340) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260711) (lf 7010591498306157215776) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253521) (lf 3424615) (lf 1044926379994873894) (lf 1253521)) (node (lf 26941189349415) (lf 9150611968144450551838) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 9372081021903331885156) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 7305631307199385174030) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 94566925910060) (lf 1044936275599523896) (lf 14026940557)) (node (lf 33538661720085) (lf 11677384750) (lf 33538661720085) (lf 33538661720085)) (node (lf 14765719748) (lf 1022421579755667488) (lf 14765719748) (lf 14765719748)) (node (lf 66527500640313) (lf 8191345238716696985614) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375596047) (lf 918836587491065914) (lf 7969930296323065118788) (lf 6375596047)) (node (lf 4228309023) (lf 9298194940028278063156) (lf 4228309023) (lf 4228309023)) (node (lf 69825364353055) (lf 120952923586620) (lf 69825364353055) (lf 69825364353055)) (node (lf 3195139) (lf 999906875724562452) (lf 3195139) (lf 3195139))) (node (node (lf 1035923583082487942) (lf 1144039658604183652) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12027736550504854511682) (lf 136353133035596) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454227497) (lf 6789140486433576091660) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424567) (lf 1153025968949411872) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155085) (lf 3506545) (lf 1153043561538371622) (lf 1155085)) (node (lf 105015240155279) (lf 98967589650476) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439695047) (lf 124803965485068) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312604388730732592) (lf 1153012773601722382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3691241491) (lf 95666437537838) (lf 1153035866164822072) (lf 3691241491)) (node (lf 93696104730989123407855654) (lf 9298122879135705120814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568621101254) (lf 936838889090973732) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1153058410315055288) (lf 140748226035732) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214846481) (lf 1026932874287022156) (lf 1153043563685855302) (lf 2214846481)) (node (lf 140200551866543) (lf 1117010363385823286) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 140752723673156) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 1044956066809085972) (lf 3260685) (lf 3260685))) (node (node (lf 15637749927) (lf 6862963501421172195358) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 13825343566) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 1153018271025725452) (lf 893003) (lf 893003)) (node (lf 3522881) (lf 8560262115688654241824) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p40064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43b847758eea03d44398792a46701449198834a5eb4bd43b952f790664bd64448824a5e701443ba8873106a142a3d9c8890f654bc606c8064a34b46941d152ef82460192976c213068e0cba3f9c32f0fe61482975c1ed03454ba607184b2a5cf0b4c1688412a5231c3c33792908fe71fcc4008844a5cb1c3c36a86670e8d4afe38885390e4546d638691b4a4d703840c3519fa57e1d1a416c891105921ae260919e909f183c33b926b10d5206e32b84990c1e206c2324821909e2082971c0e500c94b8640087f2a5bf1f84430c87d10c1492630792490fdd4916385836d24894b7638582c906d60caa453c8a70fd21cb6383872d0d1a0caa96dd1d311314b5e38583552489477e385835925ae0cb430691dea5b3039425a52d786b2469a96ad2790c55206645488188b6715fc2d952d38d86196c39552d181ae02d2967c3d50b5d4b361e2802ca59746741038324a593104422752c78e26151c3ac8724a58b48cc028486d840a17d240dc86d113a206a3f3c84d0fcd4b0e389837f0e954b062de85f28edb1db43e2483b8caa20ea95fc69d06754af632a872a90df21bc30752bb8dae1d1244dc7050d8a1cba3b3c76711354ae624c867aa4cb1c24204863d24c94ade112862aa56b02c4248527b8796113a41dc709253e20ec93d52b38d521362958c713044a0dfc337833b0d3a1d32955c64d25554abe28184d8a55b087c955c09704ad20ee41d872b0eda1a0444c8716a55322a441d527b8e12147428d860524f51cc63838730a54f151c39252a58cc21cc2951c89b113a1fea950c6c70e5d4a7e38288a711561db43b38899107a147428d85ff0d0a1c5a942c4c325090af638983810e990ae615e8061057113fe43a867a89f313fc34d84f8a53b198c38386c706ee1cb294dc41d083200b294cc7070e2e1f4c94bc7070d86196c39652958b0e19a41f386d90b954a4e2089268a5230dfc3a3528f83fe07e42d1528d8b0e162c0ed528b8eda21ac30748438c1e09bc436889d0f9d1da63b48842a5131c4c39352878c7a14bc8e3c5530e0e4a1c38b88990eda20ec45391c6a50f154c20686610e0e1a04342872b239e146220bc89d1079104e20b84130059473e8e7883c876f01f41db928581e200b2941c64b04a54a0631a88a70eda21d493fc2ab0cf149f692a88aca4f71a2c39552798b12162c01652778d8a1564395481790fa205a93ac497092149ce33c92719136227443b526fa34621d2936c4bf09f949ae4548874a4d31934907526788121c1c932c8ab0ece20f4453876d113214bc38b86850a31498e32a92618e0e1cb292fc2ab0cf549762c286430b45496e1128294a4b31614323920e8fa748e4453476b8ed61f4a92bc39b05fd4956448885ea4a70854137431f863e183a2d9c3d50b65494624b867aa49f0964926c0dd057d492e3078841249321f44375247812e0962922c2c90655490e10a82c906651cae383872aa483125c33b523f82460c9291ec215054a09ba91dc83b247322a444c47d190fa1f4291bc1d90cd6077291ac04103b219ac8f5523390e61dd2918c3ad07d509f602085b704fa076a917c03b03f206440de522d808207ec13c81d8a4571e3c44b87a6a4530b2c19d5227a44e3e9c0fb8fb8a44f07cc0fa8fc8a44b48947ff84011fe9489620183ff1ff113de2de84f68b7f161c2df862aa447064417681b8a44306440dd521f80860ecc20883e8a43b16142c483cca437483c3158711028548660fd81f904a5485e9088fe907f23fe290ac6450be1484e9098ff107e23fa2909c3f707fa3f8223fc47f07660fa2142c285066e065c115521188020ff47f1520f8e26087c315520d8cd2104431551fd843647f2000c00900020ef27c2cf851f4607947c94f8583d607c47c2520b83ce07d47d152098072093c224809889ef010427b520783ea07c47c35205808207f40325203870a19bc1c452018436193420a862a89ef077401583ec89eb13dc27a86aaa3ff11cc25951fd8cd60a4a8fdc04300c947e680591f78cea3fea8faceff0e7e3bea8f9cfb70e7e3eea8f8c5870e1e1b5435551ef85e20c6a3d8c8970f6147ae0fc91eaa3db047c0c351eb808206440ee51e981ba037c7d851e79ff21bd47fd51e581b603846f751e3808207f40ee801500c9203644a880ca3c31c143f487f10eda1da444c88430a36147434285ff0e3d477e349851ea3bb1c1c36383790e65476e8eb871f23b322643b687e911020cac3058694a3af17ec30086950656221444887eca3ab19c424a51d391521fa28e8c70705921b1c19991bd0e59473e3b388aaa36315f435b863b2361473618183a4a3970b2c17851b38e1a46ca2d0c5850b4147263ce88890f11471e3838661081a1cac34585188fff1dac3ff51c58e3a180419551c3878e00b22b0c711098e158420d852aa38306dc8dfc585079616a28dcc6b50c7e0d3c38c47eb8e0e46e43b68899235e1fac3b388ab0e5e1cc434085f90e3146be1968687235d46f645591bb913a1faa8dcc7070fd2229c196868d0e5d46de163832aa36b151c39151b38a8e1c9a8d8c1a10b2d46be19786010e3146b6383883b107a1db43b3889911561c5c2fc872a863f2274436431d863e018c18e51ab8d5a18f438c51a985a207728d3c709065d46963fc91a39152229a8d0c63f069a1c728cfc5390a55467602f80630581) (ReplayFast.packedGroup 6 0x1c1c9bd48958e224d82448c70b236d223e2bf9332911301049974887840e4c02440c707247121f638592ec90f700d497548738e0a4682438c64d248d21be1b4924290d31c1c9504867828a3bba197c70b065d164e2be85928b5f15fc2d741a9806a06a20d2c0350349069e01a81a6834700d40d143bf806e0efa1dec03707790f0601b83c0810b00c404240878062021a040c0310101020e0188082811300c404440f7806603da07dc03301f50f0e01b83c2835700d40d540f9806603e207ac03301e91cbe383872e8b6315fc2d847c7913a1f1a429c89d10a51dde454877690b722a442d482b915220aa007c873001d202643988088f7f21cc3df47b590e61ed23bfc8730efd209e43988668f1721cc3c5481190e6209a403c87310211d8644487609003222440347bd91121ef23cec8890f391e4644487908fc720043f147db90021f6a3e6c8010f99215643e886e909b21f443d484b9122223a3ebc8910fad211e44888548fef1fdc425480b8fee202a41cc7f7107120a63fb8828902b1fdc40a4805909a21a23e0c84d0f811ede42687b68ebf225c3af47c3912e211a3dcc89710091d7644a875c8ef322543dc4695910e1a523bbc8810d29183e438860e84331f0c10c40518ef201423b8c77700a11dbe3b880508ec71dbc028400f8ec6003a3b2c765001d1d863b0800e8ebf1d7c00753a391661cca9d0c55706e60cb43498707065e183434686070e6622ac41ec89d107a1482952c70725490cae385832a86671c2c199432d8e160cb2198c70b06611c5e38287168e3f1c1438f471d8e0a1c728d5c70523551cce38387328a3b1c2428e45218e12148228cc7090a31146e384851a8a3f1c2428f45958afa16522cbc57d0b2d0ece02183b2a71700fc9c552d1807e4b42956c64d25594b0e33792c2a5771c3c95d427d83f609f291ac1f9246948de0209236a54f1c34953528f8b0a4a3a918c04324614a0e10f9282a4ef198493b52298e2648a223fc04308fd48860fc9220850b01ec14244f783fe13da904c0df241147a606d91e883b301040ec41db8082076a0eec04103b9078602081e087db010c1f643eb80860faa1f4c04307d10fbe02183ee8e931c3c3a447478e1e1d1a3a5c70f0e951d1638787448e9b1c3c3a641df8082077a0ddc03b037546a602091a88a571c44295486b8e2221aa392c70d0e4906762c5819c877316241dc40b7807e02da05dc03f0175172e2c385ca817300fc05c40b3807e02ca05ac03f0169026601c80988b4716142d145a78b0a169a2e4c5870b91171e2c385c68b8b161c2e245c38b0e170a0dcc03b0371070601d81c0837b00ec0de41bf807606fa1e6c03d07990cee389833aa3731c148dc45a58b0a16922d4c5850b511c9e38687268e471c34391538f807e4e3a9c3c705270d4dfe382937ea6bf00ec9af528d80824a3290ec03d24394e7e11a82311bd11d763ae800ea5eb03340688fc496270fcc97a40f380a203cc3c78770958b2b1415282ab14e52b16589829d15892c5e58b82a518d14e761f68589076a1aaa9cdc6250452089c35593998992132c0165397a0920bec84153959fb243841d090a2a72705340388098a723196c2d8538f81b211c49c543b388da0ecc1f5538d8d321bea9c5c07901694e2601f804105254e1e384870b17594e162c285a30dfa080c9b453838c76068411d5381985a155c52c537f8e121c1c61a537d808613e29bdc65f0d861cca9bcc06523f600fc2495377a2120e8480453758d861b1460f53738da6143437f53718a1a13e29b7c4bf09b54db6601855318594dae34e93698df64d9e37e936582460c6a9b1c4d30d554d8626086aaa6bf015c00e81bc9ea7390c7a9845f1ea1229e2bf865f0d96071c2d847e98e0a229a3b6c76d0fd14d762be88510faa165417185cd06021bf29adc6b30c6e1c663828718a6b31b3c94847d98fb21f2e43e87caa6af00ec65f8cfb05ba35029aac21525ad1c6e382871aa36f08548db52398972153c28d48a78e3248e4453481f90fa207a9a9c54f0e554d4645287ff07451f260d087c8a69f18a422b534d858e0b8a9a5c2d50d554d2696f9342a68f00ec8e5485785c6215c43e87d8a68b084c19f92d68f931adc2be863b053a08441a485950476215444887c8a6870b1418182fea6831aa426d533f8fa21fba99ec1e51a314c8e028932301114cee8e987f8a673130429d84dc90bf217c448881ca66f151422b533590fa215a999c65b0b5d1dce444877300a11eb641481810fee1eb297ac4a725ea014297cc05125f2068a998c8551122227a3c2c785112a1e940c0532f84f2076a996d30326021bfa995c82f0f3322543cc5301823e4c02441c89d11061a524c6c45f09d626323bac77500a14ca6418878f912e1e3a993c52f17c54c961fd850aa6471dec3b853218a5e25ea98fc0eb02094c7698e8c050a9a306298ec54f0aa62fb298dcc2f26332fcc2ac8c0aa60f314c616854f182d2bae9838bc506ca2baa983c35b260d4c5e36186cb172d1f7e44887dea62b1adc442c891110a1a52419c88910654c4e3d29311912a1e12987c181261b20cc44487a8a6170d6c1b08b6ea4fb1b0c32d84fd09f6152c1e7873324fa16ba984c8610fdd4c1e1ab8b18a60b208c3bdc8970ef54c0e090930181c2019297fc79b02094bf628986fea5f726ec4de8064a5f3)) (q (ReplayFast.packedGroup 6 0x1842f855278b7217caa92c14f0285548e37c8320aa431df4040551f81025476a5880f4aa3703bc355551988ee545e06c84b0aa2b4c7ca89c79b2a231e3c07a550f800a020a3d7c7790f5d54363db8794aa170bec0c581ccaa0301a4a8055098ef61e1aa83c0f729760412a82c2cf0059540e03480a6aa0302943c3877b010553fe03780d301691cb68d191d30e5953f638594fb10aa1fbc457872ca9f71a2434894f9a4c253de8de832aa9eb08040de54f3a4e61c5aa78d29b297153be17682f1040606eaa76c2c506060b8aa75c0e123d953a63c4879d0209539e0c581a7039a16342d585f2a9cb00f40324a8196560cfc54054e386920cf454b54e180de0262a6fc84b0dc550862a79420a9bb4a1426d54db8a9e3092a6cc5f924c1535e36682c923ad535606180c11f61534e06780c51cad53461ff83f921613c1e0198037006a3c1aa67cc510ba230faa66d39909f5532e10a8270a993212c45654c78316068aa62c249037529e61a68341069629e2a61c54509b1530606a8ea8a97f035405c54bd81ee52ee3c7879aa97319a43154bc18a762f02a5bc2dd1b992f065e08c28a96b089491454b383e24b12a58c77f0f2552b6163833d0659529602f82bea8ef4b14a3b547d969a30e40d08ab482830dfc0a05477906a14225e0c547178151be362872e979f18f438e4bc1989651f45e78b8b0a5a51dc5e0946f293d2f3ea52852d0a8a2f3aa3ecb8b28fa0de443492650a8a2f72a52c769294a52b2a3bc35f28ed529645894a4a95f33bc35554ada95a52bc5c551e186820d648f054af98960d7c2969477176552b6a3e8c4aa9570d048d754a9870a1d1aa3bc34128ed529e32591b4a8f31aeca3c54a5a93e2e2aa51c6690db20f9c2e154a183421adc2ca549f86f221a2a4ec60d066552661bd9498a9371a3439954998cc61cc2a4bc6bd110952561b782150665524e10d8256a923086c14a548f843618aaa46c0c70111522e337837f0e99521e0db82f0a8fb3134296947d0e7e15145ee863d290e22649548bcea90f21cc38b8ab50d6a521a5e7cbcf0a3a15aca2e5489828e3bc2a43c21f24522d329cdc2cb273648a28e6c34b2399521610082bea90716341df54818cce172aa3ec52d17161514a3e947f8202304aa3ecb8b0ad61b5c25f945d25221474420883f103e212c5ff8b090142199423583cf09fa140c2868c490d821ab4a3dc30b0dc951e638b87d30e5d51be932946ea8ef0b248f054638d6a18fca3154758c7a2f72a39c6cf0e9151c631f8716a8df15145cd546d8da2172aa35c66123b951a60db82f2a78318f49e05467836e168aa32c6cb038e229c96fd2df05fd518e1a7871ea8c34a7c397545f8b9a17125e7c51d0a36102425c8bcea8bb10342048bc8a8b702843328270a8b31ddc44c54578ee61e22832c1c720c9515617d86e4a8a718a412b545185920cb28f0d1e106591f6e3ed8694a89f10442ba52d583fa077a0a0c66f044a467a09fc141027e0cdc96a544d8c1a1482a25c29d0745512625f84d8a88f48ec28e5445823e0c8aa21c3c509ad510604b814ca87f06dc438543d80be12d2a1dc2cb05d93b660a88ed8a8731e3c3b75437836e50d632385a8a8671054a0854318c961c9aa17c33f04260cbaa16c6710c5550ae42587eca853048428a5427843e0ceaa12c2cb0d55508e3b488b10e5d508635d86ad2359507e45587670e2d507631b86b30e2d506e2a48726a833087c9144229844e08a49425417823e01929fbc6d127ed4ebe20a93aea82b17a497552bf90d6185c95f54138daa199c3a254118c9a025c22a540f8c7e0d3438c51ada35a14642ff86050e2e1f4c395540da3461464302872aa8174cd42c954098b9a1beaa03c6d107ce501625f850d09f9500e2e683cf0b854fde2f493f6a80313ac87b53f78b861724308866b251e4fdc0ec53ff8fa61c629fec66b0b854fee0ca81b8a7f3193c31553f78322168a9fac2c7068a4fba9f9c3ad07d14fc61e584dca59b0b3496684dca7df1c649f6d2db06594fae33386d50b96170c9f4c1ff0bed3fce7fd8ff308be39aa9f3c80f0f720efa9f2c4bf0d554f8e0ff81d8900320041e153e1882e14629efc3bd101601429eec6430e454f6e42d888aa7b301dc05953d78ece22329eac20b0be14f4e35785d10dc54f468ce93cf840e0c6a41ec40d097220f442e513d82ba44f29e6c295052e088c0ee53cb8a5a1462416c4ef105a20fa9e4c22506754f1e9e0851ca2973ffc0a9914aa78b068491c53c380ee02ea9e0d23b0e3d4efe20d84c10a7614aa9dec75f0f0d49ee322927aa77701dc96853b980ee02d29dbc66f276b1b3c3a253b3882a14dc29553b18c8646d29d7c537275b130429553ab8cde1d2a9d4c63d0e2d4bae32292eaa74f1ab49d2c63d0a5e4ccc91d8716a723207c420537b8cda4aea9b0c4f10a294d7632485490e454cce25c852f265f102428c532382a639aa980c2090be14bb62068518a5d70f2c2d052cf841217d2950c6cf24fb19b43a2481d903a20b4277526781ae02e2246c61f091941de83b85ad22f1491e1d683eca487174437052398d6e4d72911c70724f9476e01893228fe71c2c3f9481b880e206a8ebc70523b5471638291c4a3a300ec91145fd8bfa475a8d7c705235d46de36492cea33f1c3c8cf51a18c62499a454c36d23a122762bf9390912f) (q (ReplayFast.packedGroup 6 0x4c360c0930d0a09068e0c587c10f6e068ab62c18b0ede1dc43d887c10347068c14e81c8ad8700d4088840329655b0608b80f52d7f4ca428256bd89024e2ab5dc48507d15ae60f2818b034d5ade24293b8ad6b12fc28684daad67060491580f4ad6312149f956af84f6076c01180b6a90712c42f8842529055ab601b83fb25895aae6a183971aa15aa6b548d2307423502b54c39d073e347a6a1c39d0726350ab51c6252d455a56b4a8d64ad4f00fc0298299057d5a16b428cf71a820b7c65d56a58182329ab51c2592d16095ab50c67519c95a7e32591b2ad3b10c40658088ad370b6c08a80f6ad33042cb4bc0eb02055a561ce8d4aad030e7465d533dacfe35f41fc8d8a9a0f5a0499e8d06ad270b7ca6356918f2603d2b47c0d32d1b01bc059568b8b0a162ca7a568981a2030c653568782da0a62b42d685197e0b6465a568585b60b7467d568385e20c72b40c1f103d633cab3fc40107fa35da97cc18b25f11fd63c887f4acfb031c0678c84acf71dcc3b7877d2a5b1e3ca964c078c36188c2458c07199559e603780b69a17342c69a81e71a31342e0fa81eb1a1559de3cf8104980f161c6668cc7197232dc33a8cc508ba16b4603567580c2017c19255af8c5e56bab39c105265614125aecb570ba22d72b38c0bf258959be1858b1cac9716142c5964aacdb59ac61b85db188159ae2e885d3187159a68e987d4accf11dc1f55665821a0412b31c6990d4a161c2c484fd09f611cc1f556618b0a162c10281bcacbf16142c393d52602591ab2ec5870b1213c41f653498d960d7445381c72691596e22083ccacb3014440583c2acaf16142c380570be159566a583a11a69594e67b85911a89594606f9572ac9f156451b564d8abe2fb2b25c20303794c66394931d2631592666c8cd305ba32cab23ccef1a9a0e8469c56458b0a161c03185f0ac8704d4098802cac83195435d9260ac7f153c5d15233a4661412b1ec6110c320a52b1dc19905a958e691796312c6f191c2d052c183fe4b02b1ac809106958ce0fe81dcac6306440dc422785a2089c19d562f8b964f8c2e1562d8b5208142d0562b8c8a0f1c2d456298c9a0962ae4c6af2b91589e06e80e508a5589637586aaac47036c22a562181aa4f62b0fc4b90a4158763639260ac37161c36c93e48897136c22584d8a7834ccc29793c0ac334ffc39547db83421f6a8dbc57f236d585e91d851eac2b1c5c91d92ecac2719b42b882bcac23503c938927e8eef0b143668776ac1f158c3a6560d9f623f6c1ca8fc4ac17216c44c56099142213433b53538d8a4d4ab03c7670e3158163238256ac07176c370520d8b0e4832a82c21d04425412b00d2e111664982affc36124c157f62e7865324fd57eeae386e0abf30b3c17855f7a4c2181c19555f58dc657ce4258878abe30aac11d534d86224d3293fc63524fd57be216823c8fb753b416287daabdb08140e055eb89860f32af4c65506b653f2af3c4970cfd57961858355268a578e99d83a2abc30aac1d155df84260caaaeec5cd053619e2aedc19103b157661058322ab5f195435d85db2b5e49828e0c64d2381575e1dd8456ab6f56dc45755d58b3a136aae9c1b70c8e094aae8c85310ed537ea6f88acab9f176c2ca95c70dc5573626f84dd2b9712fc28a55c98bb6164aae3c8531119502ea058892ab8b0484ae1c0e3030d57068d19260ab7f0b3c17655bd84b6095c0d68221005956ee260853b09b156e62e78592ab6f213433c543f843e50faadac6b5068a1c62ad9d26f0e5556c62d69198a8cf191ca33539b8e264e6aad7d26f0ced56b625684b501b21252ad5c6ed0d55533601380212999568e026804f062a568c07b55a984da0722ad3c2dd034552e61f683e9243e52e2a47c4110ce2523aa36c6110c3e114a22cc5f128da17da228c4590c2e11423d6c0cf0f5a1292ad2c2cd0635568e3f38794ab430fc41d580f52ac60ef2acfc5ad03955676011802b079a0264acdc1af2b33191c2d15597819e1ea44128181094a053c22d94feab2b031c01881132b2750e407d559185fa16b40e6558f8f321de408181c9029e0974059558d88e218acac5c59908860f32243c5b5090e0faa279c5b909e60fb2ac4c0c7006203ac3ba55878c3218a422a5585823e0354a7255838dea0c92ac0c8150f45124e1d583bc891b1234249557f8cce1d32abec3bd2af7202c3c155798bea55de0318514aaeb017c28a5077a0ee4652ab9c447096955c6aa884b4a94b018ca52400b8206002c0e4556f85560202ab6c2bf040e0824381556b840e0afaa19c53f286555a634d84d8aacf19bc1c1874aaacb184430f8454a91f1934a47556390161e5aab0c6752335557e03084b2a9e718c4a79555d87ee1dcaaadc0e5096555668e692a32aaf18c435a834b0e31555642687fcaaa7185c3148252aaa310f4224862aaa9f07bc01a810f2589553610586f90bed552e08b80eb09d6041aaa4c18b008a011c3e087e70f6e073418a85d1034d551e26886aaaa6f042c075815f01ea54dc052554588ee02daaa1c4452a83037c25a553f859e0c82a70c0d329c154f606f84b2aa77019c053553980e20262a9bc7910f1154d623b84b2aa671bb42f986d90a2954c60ca81bcaa5f16742fb4781809a012402781a30f6e1e543c0952d81ee0014040551f809a0124003800b2a3d54ae07580f4aa53) (ReplayFast.packedGroup 6 0x3c8c08580332baa03a4010801b0026009c01497432906426c40190950b3a5b9c94281bd05ae03dc26c844b0f2611046f892c501964262401c4eb021600ccaea80e90042009c1d5961b01f60b5c0de858d0782200c3dc880d0f3254fc3b7561b89d6575407480210f1a1e4c4068799258a54fe1eb96c9017a116c04e814f2e7d520eba194831e46009ca9f90952ae65d1cb0d81bcaae7006c0098027017a0194091812121064e5c7d482f903b20304ab957478b1a0eac08580332baa014440583c0ae870fd41f8909b2a7e4252a41cf23021600ccaea9743213654fc84a83ab290613b484f974700a2202cba7858d07815d3e013974f03795d1e010801b002602f403281211f52033c06090991d0611ec0b980b4a9070eacaea80e90036004c08397470f361e7c2d587b9100e4b141eb80bd08b601940908fa9019e520c84c574f9e465d0cb0d909aae8f041cac0d58107b5586e16780210036004c0138d231a4a4a14ad582ed2e96586c2f9553f804e16740de82cf2a7e0bb2ba1c10b01d2009caa5879b0f1e5d0c84a859d2e8206f2ba1d54b0f361e3c085974301f6163416b81bcae870eacba3954aae7b048423e55d5804e575484181e92092078c0ee95d5210607dc850801b0026009c010928503d241246918d250b76546ab5fc027043607622dbc5b70be9575679181e32baa5afc18d811f1f52426c02580e901ea5cf43c6909f0f325d3ab5fc1e32baa048cba18320abab078c01395d5214207ac82481dd03e2404c00d801300424a1402580e91a46349416b82cf2e0e586c79185c101ee425c3cb88392d7e4de69bc909aad7f013c0259754abab006c009802700424a140f180291a46349479196bf212e5d4482481e520265d5cb8385b90dde13ccaea85f2aeaf548caea81bcad7f078cb5f82d72a46426c27581e32a46426c027804b01d20c7436e95118a12544441856bf809e012c0f180e901ee1e5c41c96bf212a54fc84d975589d61412a9fcd2502461be4ba595232a7e0bc4b0d97538b3a17cab5fc0e9009603dc3c98809009e078c69283ab2d7e0f0484d858d02461be4ba585f32a7e586ab5fc4eb009e012cb5f80faaa47048ca9157518b7a0772ba7c4e92dd95d360918322ae97048c28a574981ea3c8aba3c79b0f720f02ba2c1b92c6e06f2ba1c6f721455d0616b80f6aae755cc741573f816a3a0ab9ec117005203a407a87971072013c02385052d6613840a88e832d7613ac84b573982425ce2b9dc0eb02161384a8a573981aa5cde0b68186ae6b03ac085879101e95cce0a28df0ae63032c2188082ae5f044c0aa9712ae5b1b5c2b596d4ae57082c0325729ae4a3a0ab93c1212e4b03540c3571f886610c484e84d521295c5e0908186ad2f042ca899696ae2b07f418d5705817e10c42309500a6f312240a281471be23c8c84e812101d6042c07a879310221dfc40497172132032c219808300ce01a4741803f01aa059405980b50ce24de4b5b909707e656843ba909503c653929bcc45b2132048484f84a52e2a5c142009095212e50a4850803d248e17ac9bc57179e46042c075909d2e1e5c7c84a84dd086a130cad090972df60fa4b8b909eae3f042c07580f50f1a1e6498f80e302425c7c84f972382d2061ab90c069017e0292b8fc4ed212e4fccb8bc45b08ee3a0c03480bf2a6d5c3e09080e3029e061aab9c28b212512267918fa92ae6055484f814f2e1e348c6929717029a01c40a8815301d63a0c84980d32d6e53fc05996bd212e122423d828b05124264824862b07e6033c07a879101a6565c3ba842503ca02641279012ae2f3ea4ab98155213e053cb8784d50a7642542ba97172132054423d8e82ae2f05246f8843102a203acad08e83090a425aab9cfa92e1e5c5c79195732e263ea2b8ed43d0a294dae355970726d555ce05e80c7019e37c4ab99098ae2f5c5c8498fa92e1e3c8c0a680392e2602f407580f50f1a1e6408182f905fa420c824971982464812b8bcfa92e32427cb8b80bd018e033c0608df121323a0c0378171148602d42768477212d5c5e7d4970f2e2d5c667d4970f1f525c6484c9717018e03046f88e8308f605cca7f571b8df21bcc9ca57199f52033cb8b571587f25c5422d84a4ae2f3ea4b898f22ae2b0ef41d483ab07d2425ab89c0eb2d655c4610291fa8e9719b43a5570f82263c8ab86c01300360192b85c19505a95c26008801900c95c1e17486aaae0b0fcc22e84a4aa5b1deca965703886a020aae5c05f2b955c060858774adff038c25756fd875e0f32b7dc47309e20fa2b7cc6d30da20fb2b7bc3ab27bd5bd68ce821b29495bce02782332a3e06943d987b50efa1e4c040800501e95bc617481bcaddf082c2f956ed82aa5992b75c3ad248e0fa4b74c6690b8901d603980750c555b9e2ce83ccadcb11840ac80a4adc7033c0628e58adc309b4051563183f258c23bac0330ee95b7e019811707fe1dd2b6ec3ab0b5a0f62b6dc17127b10216034843101095b6625f850088fb00e406d806488e311c423e862aadaf0fc41d583d7077a1ee440756d58cda1d32b46c48d0822122cab286712d195b4e19e835711215b461c181d8ad9f1ab438c56cd8ad6522ab65c35b04261cb29bdc56b26f54696363836106064694930427784ee0a0c31556c989d60412b63c2dd01ed090603185bd0be908e611c86010481)))) (q (q (ReplayFast.packedGroup 6 0x425c242909f02c2424c14591ed272d0f761ee85ab08e241249cb85ad04164282238c06300c2478c14584708997021403095d501d20084014810d01e203bc7918033099642640678489258a1d8c3cf880d263e041cb76814f02a6054484f90931d065b6c14580b52d6e41249cb845b212e082c27983dc89973c8c08680e90996544cb32450787fa4b1227ac18b039113ce2d690a0892700dc1fc92c4891310041f990a1212e348c69283ff213613cc355428dacd63102042c08521420a3484d8403050e3c8caea80e900521dd424484e109d213ac84f8441212d122607a87971072100c2824471a1260be4841444187d211ccb5d9099018a3a0a146c08521420a3484c840109110ef6074877486434b143d58180851b0a3484b80210642036423b812701690c8679183211f520a3484b8287010a428400d80131d060ef40328fa91d0603040a88f230246575407480291a463494077850f0eea5a5c1f683fd272e42542e09546877b037c6f88069018200a4b7d909f01d254dc22d83e909c2544cb76428d80423c8c1908fa909264264143808521425754074801b0026009c6918d2509960ef405e80c72ae603040328df102063a0c09187a10f36420c3e0878f01ee0b5c16e9013241206e412384712cf20974a93828d08810ef61908fa9092642642658f23010a42841fb8287006657541de44cb829e00840aa8151213e3a0c23d80d90169124e04290a107ee12261908fa9050e3c8caea80e9019e1dd2220d0490b5a073a1dec7630f3203a408195d5010a42841fb82871e4600cc962879301d203dc16b830326ca420a190c08521423c8caea801b0026048419090990802019405e80e92e010a1e0858f2284b710c4abe9730810b3c8c00d825b010a044c08b8fa92e7a426a042c25b010a404c79180e90036004c14383bd21365cf47d4844100ca145406984e11d060544a8a444180365cf47d480332baa03a4013812321060b7407b878d0f264c443cc87790f6a53741cb909721261104244957303b24b1412e828b1d06054405483d1263d122607480f70f1a1e6408384e109111106824939729cd0ef6143825b1e465754074801301ea1e343c98779101213d42658425088242541fd96ad09260f0c1de90970b1a00348fd92c10be641242d581cb039a09742838fa90182033c741909908ee59e2283c11f272d132e791825b09ea03a407a87930f6a140caea850721325b7c0678fa904b600840a58099010a132c26f450784b63c8c27a84b4899700a41e6858d0b32132a27ad5d501d202f406f96df2131132e80995d5045a094c0d296bf03164122220c0e901ea1e5c41c95d5088a4264b6f83ff018a3a0c28284e109d213ac84f96b1212d0a1e12d801b050e426cb9e971a850f03a479180f50f2e20e436e825b00520a1c84a850b0a0e0fd41ff84e1212e42641f684450bd20f32143cf2301d203d43cb88390dba4c9212dcf23021637c479180e90036004c01480f5099602f402480c7019602fc7d490991d060c84032909b023e096c84b8477088213d212dc79710721e343cc803301d200840148d231a4a13acb64954b04b614240a7939707561b7405a80b30b6e0a1cac6909489eb008400d8013005211dc1f480b502da5332265cdf101d23c8caea80210036004c01380291a4634943ba84cb2dbe0fd484c9097250a546c6918d250d3a16e41f683eb09ea116c23b909f1d0601a4a9b44cb9e4602148098df1099603a4aea877501ea1e343cc909b10064254b8f84d521320c840a6480381d200a41f883f9212e426419096fb1f52427ca6e96ed0df21384ba544cb81d257543ba80f50f261ed43bf801b002600a46918d250106001c00480691d0603c407786ab0996426cad584f3212e0fcc84c80d900ca048c84182dd034e16342fb44cb81d2575407a803300525b7c12d9099212e11dc220c5b907d5096e1fa961a84a3094430c825a810b3c8c6918d250882425c4019095010a0fec84d80e900520fe484c96fb213e0c847d481550092121e08596b286430484071970c810b34946918441212e200c84a8f23021600ccaea801b004e00a424384f30996017c05e87630ee61e643be832129ba3ea423e80e301aa37c484c8e83010a08b4adf81b88643008400d8013004e348c69286f92e964e64b8383208997042c01995d5002647eca9a879f09964b12a9ac1211f52048ca6ec0e90052537484f84f107da5aec2de8e83272e054408154dd82aa5bb408184e109ee4e5a265c1211f52033c06090992a6a3a0a243cd251a46110484b88031e46042caea80e90042004c01384cb0b3653740dc84872a7e47ec09287752a8a052c26f55459be2095c06580bf04364264aa28e82aa7f042caea80e9017a1dd2243c0270372042caea80e90eea004c0148d231a4a02f48fd811f1f52031c06780c11be24264741824708ee121ca93d55109615376265858d1e4634946918441212e200c84a810b00665754010801305ae0b3c0db80fb05da1e4c40492c5078602f421291fb0132047c6f880c71f51132e22090971e46042c01995d5004e06f416b82cf01f61e4c96282ed002602f48fd8027037a00a46918d25023e0c647d485f3019e03042dc90991d065c1c23b84cb07d1520e010801b0026009ca6e48038042006c00980270b3a4a140de82cf05da1aac37795268883) (q (ReplayFast.packedGroup 6 0x474c930860725ad5e4e9ad889923a6468c359863727de0cbc346860724c15e4631b86b30b295e3e2ed975c949f1964527578dac861336266841f0a555e2e3268456aebb1b04bae5447881214bca23941cad075a0c1755789805a010cbb4578780560ed4bb45783835a067296ec71925b64b72adbd5b70d760e6cbc15785843e094abc1c5db29bf537cb205669841617daadbc6550c5e59042ed95b6a69b0cf40d095df2cd24d32bc0c33d0c5e5de43b695deaeff19541a482ab23495df61a4829d04224e0abbdc341042a4d6c96d92d6aef3068410995f0ac570d0438c889923a60d6c36392d70c0e5dcab14c8990c0e58aa3f9c5570e621cbc30386050d161fcaa4cd1b90fa65262a7ac64d2c5253d412b53c7881214bc9e355f5abea19e2bbbc34f04220a7c8dc93832eeb1f344525773a7fe4982bb8c5cf114d577e16383432bbd55c618386c10dc553c606f9570a447161ca78413f8e2604fa313c57f244501f6313807ca83f18c4a0f575f8c625d7a0d1c1ef03454c3608d930cae270434b895511822e5442b7bc3f12ded5a9e02b96a6907b155441e539d80864e7240dc633103558063639600aeb70cf4bad563587ea58d2abdc3f92af52fe63188bf8949f18c452756cb867e5b2ab1fd63f175156260869588a9f7180ca7d51d183f24742bb5c2c92ed55da63339768ac3b1954b0e55a9822a56a2b72c0c52dc95b761fe96dcad270794b4956af81ae5abab55c3012d555dbe08980f4aa0302fca80558584165612acfc1eb2b3d569e0f795a69783152c5e053d38d7a4f4aba1c0dd2e855d4e1029752ac370814b0d56f184065bc2a97c2052a5d548e1059522aea307fcba856cd8dae5b32a63c1e5298d572631795c8ad47184cb5156b782e65ada8dbc65d236d540e05f9502a98b0804a6254d5818a5352a69c0d129a551ae2af946a913b1b0c44e531f82164c7a447c6c3111d22260fd888890df1c2c437571b81a65c6aaedc1f92bb559e60699678aaff1b54abf541b8c92506a91ac1912469488601d9220aedb19c40588298ac030db4b009244aed7084c1b6832aaed31b54b17407d81e201f40a15767867a0a94bad576582a2055474f576386960a949a89556a83f507cb0e5527859e549abb0c12f08255d7e9ff961caebb0c2c371534d8d624d32badc3572bc65b4abacc18503060192b15d1d3065508860db88712c56088410e95f900595d5e2a9851cae9f17e430094f8a5df081c97757498cd6171aba3c3cd004a0262ba1c20104920b02b9fc2090bed58d608883ab09d60f04b1a8508ae67220c3ee82feae3f11cc1f7557b819610c41e1957b01115c6e03794ff0ce202cab80c67127b15bce0888772ad9316840dd43bf809e011c044957b077d5b1e00480a6ad7f11840af80a8ad67036423d969782e64ee2b35c6170921599e338848eaccb081ca528322ac3716740de55e5806e1dcaaeac0d727b156e631086290929547ea8f8780ab530b7407d5591884a12baac6d3eb0bdd55f6308862104a5013602680492de555ce01e80df088a0194aa5c01f07990a1e06f8286a5c70824971554580fa01ec315553f81c612d2a9ac5b508ea0faaa93c2cd0059546e071814caa2f00ac0dd551388f6545a21bc63d081214bc21b54258e265092a73c66f07061d1aa6ec33f2bc9533616682cf2535483e9079271826604bc93c4c0d880e10da5fcc2ab281e2fc6938867a949f0a9433c4a498d361bfa51fcbf1149228fc2a68a4e97e32fe45f8855518192fe62ad855117f10a5e9888799014a0014081428f852e188414742718cb209c29bcc6430e4d4d964598730a58322ac8dd9450a41306bc0ce51e38c5e56e28dfc0d52771426e26385630a55425e31895b4915308544544d258c221d32401c1690a551e860d090128b8315a43a445b781d65a5a238c10b2a550a1e222809881e7018c0308186810b0a1c07984e1010a4de2220c3e92dd20fb2078c0f12a35021607984e1010a575401484eb09d2425c84f83e909060fb422096bb08e63a0c84c83ff01de3c8c01987730efa11c42db81fd0406082c2e296f92d0511c60a884711f5116e6219848980d212222dbc0f309d2427c2759097005213841f4847321320ffcaea84411e4600cc962879f01de03c41f680e91a46349408193970b821aaa279c5ef099719148df40f381e6420c08784cb1f520214031806101d2061c0a781050f361e3cba44489817e020a079c4cb1f52021403080f321260f760b391ec81e702140fe90490406404c0c5820b214203ccaea802905fa0f743d087c1039a5644ad485ab212e599c74143dd81d20a1c08340f3a1320a1c0798f22848f091c31540f389963ea41ee80f3019603146f88e8302ca53fa079c033010a5754074848909e607f40fc81ff2106404c85082dd080203ca244c79b0f3e1e3c24444f380660214aea80e9020e13cc9cb877d04161dcc20090a0891300ccaea8489258913ce1ee84cb1f5202140308021263e053c05a84f28913021407484010b710f7601980852baa03a424485b707ba4b143cd84010f1e16e685082050416404cb6390828b6f132c7d480cb2e651226074969087bb03c4077931f01d2041c01984cb1f52575401484890ee61d8c3be880d07ba13ce7418471828e42740a28df1086601a404143dd829e116c2658fa9010a018401080b307ba) (ReplayFast.packedGroup 6 0x474c428560fac1e187c84d58f782b23a92c7ac665080e4a2ac1bc40d306d63ce3a387490cda15d2c78c62104ad5366a6c8716b1df19842af872ab1db153c52158eb8bb630dac74c14d00e2050abd6c1b92f595abe0fd96aeb1cf161491082eab1cb2f84601849918956356c6a8b2eb13f1b5ca73989eb1c7065435558e1825a627a3f5c35b0fd5637e1ce8feab1bb426c30f9894b1b744c489d86df21c163665d783411879635e2a09430b1ab2d3424c8b34b1a71b5c355589fb13e480cc4a58d1ad961f12c64c6413191633e8dd9853063d63363ad8748b19700ec17858c98cc2101ca7e58c78e4e185c84d58c586aa2e42a25c66f2c1d4a8e951944ab1871594b6a560f8dae583ac57c365315d63067d581511d0962fe34e874cb17b228c9d448438afe197c0e38842b1771d6439258b981620a3ac5bc55d181562d6c418ab5053a2c22c55d8ab164e0d2c5db58b3b156438229ec53d0e4d182e383860ab1635d3cb15525f8c6a497a440c54f28462202c57c66324c1533ea678c46ac9f1574525564dac9a1574b27564dac9a290aae0d5c1113157de1b38a28a9f7473c976460b8c161a5444292e1115a57da305c60b29f562b61b28ae6b14f629cc56855f0aae2fcac56cc2f0aaa30120bcc17900ee02dac55c341067a2d42c54d8a916a20d2455c58a986960d3453f58a794b6292c2a98a36b14b18fc1a69772b1470cfc55c58a18e1e19bc95b589f8dae158c3a452018e1e19bc900589d8aca49f2c4dc56f0e91626615c90d0b12f04ac2ba58958ac64aeac49d13902be3acac48c3592959623e36b856f057962361ac832eb1170b2cc3b544b869a512ac44ceb902a23f72c43c21b2555621610f920f10e206b4bb0588385560a9453654bd81d6042ca5e5881870661fe2b896d4a85750acc0c587daf8a58baa15d42b28f561ee14e975aa69b0d549a655d780fe575ac3cd7ff08ad61961889864b0ef0dfc9e458758cce170ac39c2a52f994bfe3af810b25fd618636b866f30c161c61888b4cb0df0e0cc36c5712afd61a61529868b0d70c44bb358618ade6182c34c6590cf5619e01e803b0b5161961a4868cacdf0c44b3758638cde61861c1874ca8f71b04a3d585f81260532c2ecfc706be1cfc7df81511d2d525e2bf9496a8970d74a25585b8f222092c2cc12b071947660fa83208bfb0d04382835505921b342fe91d90e31615e8e99852a8ef100ca3b5855aa4e1aaac29c60b0d220caac28c64d012e613ea7683a3033e0a6c12a584d87fe1eb2c25d305010561262008772b08f166c327584586065782c21c6d10b85610604b82b8b07f1a74380583d8c8a168ac1dd2db281d60e62038854b06f199442a583586060b92c19c0410086172ac18c62904a916962d2890e8f7f07243df879e972b194c5ca545b86c6516a982d305094916c632985d30d7a16c2af0d40f254657829ebd3d72aad169632385a4b05f05440c0582d8f0a0292a5ed4bd020560ae9158180b053174c35e86e2b04f19142d2582586c65d8aaf0c34d2bc1216e42d8678b047195c33c580b8afe602a9a5c02900564d2a606c499181960862308e82b03f0d5c10a832eb03b02ac073581b812e561c955581986aa51428e8d1d105e55e9e01583c72f4d605e28f860d065d5f0632b9814ab9f0e6c1d08fd690af0374be0468d8c6a06842ed95cf0b2a1a3442b5815893219dac09d5c93023574433b55e3867e578caef5251a4a21152c07c20f25ad5f468ce97d0b01b0d5c84955f38ca6174caf9580b8d922212c04c7ef28bf1f44426826f0cf2070ca2f5807842a0a94af1832aaf070b34bc158058cce1b542e248458e1620fc422888525c2182c1995803835e094a41ec83d236d6006af192d6af070874bc157ff8c2e18a412c57fd85565372bfdc03b007209423d4c7a903015fe60e185c4afef12442028854884f109c33d4be58c6618bc5f257f588221152bf9c029028528b60788142941728b419f8a0aafe3037404c57ef8c822152bf6c207056d5fae0af8e5cafd3057c73157e79cb6057c7ea57e5873e5d92211c3af08455f8e732815f20055f861ce976582aa05447574fc7aeca3f1c0af8e58afbf070c9a14efb9df65f760af8e38afb7375c0af8d9aa573195c95c57b38616071cbd957af80c2017c1914b958ba619e25b2d7af16ca0c0c5ca57af86165eba747c1511d1d31a60aa908c98c30d24188908298b331a462c85d118c131962ed8c64afb310fc226862aab9f18bcae757d7a1ae42141cf8fbeafab18bc2ed95c92ba219e2be9c6110c3e113abe8c20706455f3e1dd844eaf9b196433c57cb8bd25f2636885c4a38719142d091c30b455f1e1be94b4af7720a42524b15962a5eec56357c580860f9401647a186921e82be1c5cf18cd216e42d8874af8308241604b1585560a7458a57bf807e05e2bdec0e505815eee1528a74af730a449688298af6f009405a57b5ac5a17d42d057b38d7a194c2e985b127b61b8abd8c635047957ce93f95f32eb95ebe1888b24af5b17d42d157ab872e3baabd4c0d70581470e0d891c2af4f16a4b1681b891370d9c2ae889aa56b19c495a57a586c25872bd1c3670aae1cba9f0d3530972153c9f088aaaf431abcbc7942b28a15e7e93f979da51621d2bcdc21505925e660e387e185fe09bc3e887e0af2f173433c5791833e5e42bcac6c72346))) (q (ReplayFast.packedGroup 6 0x4a8e951940eb2ff08142fb597d873619e2b05c6310b62582c38b597b914265e64268a4e98bb174c2e78c5cb2ef19b42455803843a600acbac2a5257114ae20d85650a5565ce3698700945b5514516597181c20b02cb7d4b108e165b603b8142b2d7157c952596982a23b8acb3c3110d621b8acb2c6cf0e9e49f22b3c41b0ace21aacb1c5712541658615592b8b2bf1b1495e595d8a9a4e92cadc19b05a965668d198aeabff1b1caff5957aaca51b626a946cb2ab12fc28684fab2a7122c24780b10aed08e62188238b2a31b3c3a652f983ca4be2005c79d0f7a002aca6c0690145502e01e803f01ae4bba9e9d3d30ba2502aca5c39921cd649e06e82c08fb70d243ed57618c9a087c4388097079606bcbb08456b23f518c1a781a1323e227ac2cd859284d62f62a893a4a85b0894a16583b8ed262f2bd0c4b90a9a4bb2bb9c3fb07fe10daa82c16b052550ae42687ee800759cc0019232a78315349e0534dabd6137a564d4373292521c1e495048d2b2b2434a4c6b81d61dd234ac30b06aa0c9c34a838705ce1b743738b190ea631ac87382a52f5e55ac85652af86826532611d83b26891a5634a8ac986821ab4164835532a20b9c6264abd897217f24fcd25d2c62171234acac90d2a2af49a682e72ffa27e45414ac985ce5a7c62949f986aa0cf4bd04695a55e27e434a8abc958f151c9bc4abd958e151c55e4ac785ce31acbfe8ac8957b0b9c55e97fd18b64de46354abd95924de455e469585ce1a5456385470a76308c25c8c34958f1a5425b942a8d2b1abc2be82e705921c2c36088830d2a2234970978f268a2b1aa15c6af05ce1b04bb9942b067e2b1a4fcd2af05ce0b2438586c104365a7c6118c6b13ee27e4ca48c5f0afa1abcbc7888d110612dc25c994b2ee54abec938341097e1ab41648355329e4abc29693a0b2a318c49f7594f8d5a51ec446994da3761d9c96b86010e3150ae26c85032855649e17399270d621abcca192a716ce317c63589f713f25ff4564821b32911fce1b987f2b2031614c8058e78d4e639abd3c6452f4d5afe06296beb1371b5cc4d4be58c622f92a50c63b2941561601f9584ade30654b7856c5806a5b12ca5c53b1869651e03084b4b24f649cca359498c8e50dc0db8259290e0f240469526b28f0b9c6295927b28e151c25f830b0d82649aca3c2e72d3e2aea9a6c2e716c64d3456345338ba214cc9e9577389b213742819772b24f4d14c9387ecab8f18ec2e894a12b8e4f4aca2c1130ee9650e36e8758a577184495d5249842a49249aa594180f2108ac9fc1e3039564f63258722b0eb1b54c3a5935840a0bcac95c49708a9480e3a292030e916496111838496af174c2e88b56b1b3190cc3358b380ba00ec02d832305e555c63298676aa0f1b5c280549d81d6541a9f6d1bb2797085419552b98c664ae29d0c34127da1c6a424c6d932490b9e42482e6a66321ac30b87269eb7100c9194533ab8e4e82173c53306da0b9cb208c4a91534cc438b42e785ce212639486e78dba18e62a398ba8c170cf417142e785ce14ce1a0992a85cf14cc45682e70c7222ac8dd9345182e153c25c84171096273c4e68ab90dce140c30586af187a0884a438be10d5210249e584d88c17212c1b686c105921c2c193975d110a182c2e6857d28ce636241bc3ad07991ede8dd8417293918e639486dd063a0c2c3aa98b285cf138429988ab2376105c456884b0fbe22bc99a836d0d820b2425f82e706164d1417f8b5115721b9c281811109b2136ca61852d07762f8420488492eba173420181eb28ce141461e8837326a18e43db859690931a143578519187a152ca43869d09f51b9e18586c128f61b9c35785cd28ce30f2173c8ab237622b442587df0fae0db436082c9060e1ac4aef957105fe1b9420181eb0222141441b88310f1e11c417388a90f6d14ce616836d0e521b74193812d0a760e243aa91510a662124b9a8f5aad0f05bcb43593b8caa19dac93c84b324d4d3e9a792aaace70444b3955dda8ce5774ae9549da93a1482c1cc63d307164d62be8639326964e61e684dcb26f187c22b59358e16198c10a8854b2671ac4ab859238e16084c31a8854ac071abcb0154fbb246154ca7d53a18d5e18e42ca47b783161eda3f9d3a1237a1fcac98d2e111661fc43b484b90a9e1cccc97c6050a4164b63148292b2571b0435698b0b253174c8db47b78f821edc0e593d30349649e95786e4b217642c3f7592587ce1402c91c6610aa61ccac58c2c906da62c2c90c21b05255e46121824b0c5522a633188a8878f191420983c70059581610f9604878f0f1c2275773877657eaae0d74f2ee5536614d979104a504fe294813e8c070b145a245fba9b217ec30195c10e2d604e2ed9812aebf1954baf57f98cce1b54bfc561b843a586ac8fc7d705c5647654891b9164d646e3188716b23312ccab254598afa5164a0e59178caa19845ff587d8db261f2c8ac2132c01500e203867728061192c89c06101564f32984c5d310de4c24453541f8caa507ac88c21531e9643e10d95d2b21b602c44f55fb8bb657ecae4590b8e16084cbf7c4072fdd64260ff81dea9b31c1444188851156227ca6c59078ba616bac82c6bb2579640e8e79352b203161c2f78d948a7b192429e54f986e2198c10a94f8b1ff0a7c33c58fd8a961cbac7dc0b10ce24ad43148294b1f3) (q (ReplayFast.packedGroup 6 0x6234a6b50978972425ac46c52f0c7a146c5da86870d6a1acc5a78c3b339a2adc10993ff06564b84452871ca9af14bc31e851b176a0d0438a871f1132474ca6b8693097230542b786d730c2633458583532795535e31e851b176a0d04297871f1132474c84b8c1525b7618458593551719425e28d8bb527fe535c5c64221829e65243b4851b176a27244e3941b0442313c61d86370d6662341a08c2b25b62c2c624875b212e35a438799a9291e3002c46d4330a7e025cadd814d2852143cae152dba836313c4e389c9044230ec28d8bb5042a0d0496d988cb3b704b452b59d9ada650acc3959d78b0e16142f957878a362ed410997870fde4b848e987cb109a22cc3fc854133a231446248359067e0aac31a823b0746067c180941b17be0baccb086a90a563002ce8c51b176a0dccce8855f2c57157460085611829577684b8c48a9ef1accb15524584260d1c1ad87e98fd2491434394f6a48b498434087e8a12f31445c6851b176a0d0428d8bb50caa1b1c1b6926111561d9c84b8b4f2376675c55b8631115e2134922935b041e577461d59d7868e5daace7c36d2c3965263f8851b176a6524a0f8ab6b293652462788a31892146c5da834126b630ec84b8b4f339b27244e38ac8b3875a7c55b59c18c621c62ca4d69f0fe22adcbc3c51b176a507e9a28b8ca7ff146c5da8355171909be1b49355038e4cfc13752cb840a06ea28dc51b32914746ce186d7332d146e8e8851b25963142752cea502a23f32965d9cd283e2adc62482ab2f0e2d3c1a4909325964ffc86b5787a83e2adc62482ab339a622c91482b90c32424c1a69499a366313a8e8c133025e04ac28d8c510e126734a0f8ab71392271c19a837f171a2c2c108829d18920ae431a91d129320d241a68b4f189e506c5ef84091086310c33386d523e25e1c01699b92d05474655b91d106922d3cbf6c2f105da080ca2251d1971a5fb4bd791d0afdb47b48e8d397210647441818b4ea9332adc585829d14ae5264bf693d92baa5ebc9ca873f02aa427abf6d9cf33825ebcbf681511d05673ebf0873f3397054475959c182a23a52a4ccab716160a745c68a571f52575472d97e701420404600856b18294ffe1818b8ca04f4a4415c451b8a36155cce5451bb39a507c55b99c1189e409c296851b339d409ece0941f156e313c0978133204e0cd4a4c8b4f33ae0d349ff59d79392271c3598c3b05e206c4ceb802ca7ff507c55b8c4f0c7e67349ff5499a83e2adc627863f339a0d3c35a93ffa7fe6742813d41f156e6704627863f026604bc4e489c7044e00b4a4c82cb169e409c1a786b52f4e4f1c5ef54999392271c0978133044e00b4a4c99d7a50a674e1e484dca9336704627812b2932295a813cc3b044e6734a0f8ab7169e06fc1a781a1204d52669e48b0b044e507c55b949929de2d3ace0d9c133a56756a768b8cb3a71ca4c5d59c1b39a67043b488b133a321a45c6451ba552468c28e851b0c0a1a2c399592fa3464aa425c854f325e4d4ace7c89910e516ce32e85b2b39b2e341af99cb8256295ab0cc6c32c31672625c97578a9e1b148d654d9881a5d5aa0fd4d9283e2d3c5c6831d06065a7c627875506964382ce1c54b0aaa5b5460054d9a9b25dc6b4f875aa9b353649538c4ea9b305045858b8d0256295c1af941f169e0c0cbb18c48a87f0d74bb1541fa83e2f7ca1f8c3b2836670c09b8c2b189e507c5ef864d1892087c38986b3283a228444c9771266a4aa428f8605081a30049068c430b9e5364a7959c39392271c29699c8a83f507cca4c13718555dc644c91a311422184624941906a60b2c25b868b24c63144c3b91f1171a2c2cbb88c42a83f3124a0c835308126524309864b0c8e313c61d852f0d66507444c92a90a3e12dc25c9425182a1b5c5c6941f18a165264e489c733865a7cca499c982660b2ca1d82f1035a06cc94299c7ae9a1362ca4cc4f189250641a982cb043e27244e3943b3292052461d82570d662e34b32941f30ee3142ce2c0710059670e296852f0e4e313aa11d4230a396706296851d0812150c5ef59bf867e0caab14c6930d161a141a095c186b65d3cae096290e3166f61b58b8cb37700ec17759b9836266de91099b5b2fe17124fdc2ab13f55556aaa83a6b36715bccd8c75b282566ae18599aab35f3a8c0a88fcab35718bc2ed99aaa92b1c2ca4a594f8682653acd6c75b26f561e63269878b3530d0420683590aaa66a49f7487d868e21f496dd2db26b552562aa9494b02b15f4c8888753029525620699990fde2104cd49494b3570a9432c95f4b3531a4c29059a79fba6696802873f2005605632b9814b2231c2cc88422b832608aacd1d0b50b22407a8dfc165237d490692092b4b343195435d88a1113e2264426884b234619e437183952c816566cac8898b02b176cc0a597d86c21cbab01c84d32f92e761a08b9ca81b4aa4a0654c98d766414a6496028fa70d8443447318fa61cc2ccfc211063d667614d8294b33715a4c315999842a60daccbc551182921164228520b32b1f9c18a59938aa64a92be7c52d2f9d526e3838661080e21543f788af29360caacc8c7b50fc9663e2e78a62af270d6cbc9598d8caa1cc2cc5d89d18554b76109834725b966262e791b6b30f5294935598581ca12c2cc1c551266555c62e79570ac2b18dcb0a598187c658bac58c6c73161) (ReplayFast.packedGroup 6 0x5e6e17d8d109a131b2c32f83692f35311e6848c470b0a1624a67d41b07993606ce88d80a71b67346714c47a71a66a4cc886990d4e1a7c2c387571b2a533c286939d188d4e36cc887571b2a4e34a6759d58d4a1362b2dc5850b12596ace8cd8b0b5a345ace6ccd50b5a33b2ce1c1750531667eccf8d94988f365468d8d890b5a311acded4c3079966e609186f7064566a62c3858b2c65483e49f834d0682483accfcd1b0b5a3622684c58b0b0a342410181bb2d3e6644ccf87571b294ca6994850ab33f162c2c28d09040606ecb4f858723d600ec34c86a50d4e1a7c3ab84db02460c8cb5a939d189a161cccf8d691a3636241a085ad13da66869388bb0b33f16142c38c5e9a1334243ab85472f85665e37b831c9a1366442c28d951afe34242c88c3eb32316142c393d4b31705ac8f658f98f9a08faa50d4a131f2577aa67c5850b0e533ab01c5850b16580aca4c54908ad64f619e8bc4b2630d2c1a08b2cb24716142c396eeb19b112c1e6520f8c36188c3098b2d1282483c541588d8d4a136ac37c52d029922a64548c52b0af31cc66b823319a5615612b81bab05b1034c37580b888a0f32be1c6a509b933ce67985911a255b1628184da98bf5f0c62f532781925b12454d327185d164e4548592af0f034c03242e3858e0d1417157339a1234e41198c8aae2334246a682dd199d5b1e0ff928cad4316142c39528acd70c54cc894c6ac8319d469c562bad52337466c839b19ad580e10081baabeb33b4b508cd68fb30b1c35b821303424e0c3ec82e2abcf0014bb755558b0a161c0ff85f0a737632c9cd55078c62471aa35c63f2d9d50861b282a52159507e8629045046638aa9ffc6112cd54ef614e82ab12294e9628686faa7230d0438e5343897250828bdd1891dbe117c8bd52dd9dae118c8bb52dba31a45fc22f8ee2a4af1b5c263899a8a37106c28d52538cda104424a52438dae12fc4cd51dd8d7a490a8d6c6670daa60ca6f6c6ad0c62195435d8ded235a0e3c1c895f4a35b37b435686310caa1aecb2094df2c0622ba6f6c6310d5a6684b674c51854a5554c344c4f8c7e667a624c03b2e21310e6f68e0703fa076261dc6c706c24d0a4cdc0430a0126664cd8999005917ee16285fa98574ef40524c1587022eca600c1371765103e207852090cb01a4c1647e3873e0e6488b476b8cca0b241aa86cd038e09cc42e886523761dac3f1935524ae494a5efc2c530152ed62a2814c971b01443b988150f125b1c1ec4b0b835a66e255bc3032e6509be32f826e94af1b14c98486f8a9e46b2435c31d21cd206e29793a88f6f1034bd0939108d51c4635a93a48b67130429d852a8a3719b424a44218a9e12e4c9887b7066622ac303873284e71b242d9422184421d6c139423d8e22188c210985484430884615823d169e635c55b978733b508f69ff99c310d6206c5ef851b176a577c1a187ef0f962134624823d2ef230ea11ec51b176a084c1108c2b082a19242a082ab2be208f40cf807f24ba11542e695e690d70884615854126f230ec3178c4890374ffcce182211856150428d8bb52bbe1fbc970884d1166206c6288c4932c2300420d856510d5206e1108c2b33a2676a139c221185609cc20e8c4e84e70884615853b25ba2c2c40d8a57171a146c5da821525b60884615886f0fde4b843e888b323ba3144a0f8c010142199413981c71886504c2b18c14a3bb0884615866328d658ac8ee54998d36149c3a2541f8a561a6ccc552dd9036295c1108c2b0a365774c4f92dc982b040460a52dd982a04045c652db8a3666f45da51d18c7e4b7240dc221025a30aa20ec5410e4902be20e80af092908861108c4f3386312428d8bb50426206c6288221189e18d43ac833f30ae57a240dc221189e146c5da92db0c96190c3248ab7187631245ef857d0812206ca4c8a5723a22e34c9187ef2689206e40d8c012e5a0d4c28d8bb50442313c96d8643187631243258ab7067e15ac10991a70fde12fc42695fd2a0e0f9c621481b8442313c96d864917be10243218c3b0afa146c5da864b156e084c624862d0e16195c18f887710363054c46941f14ad6236c308b0b053e4ae240dd2db0442313c3218c3b0afa19245ef851b176a1c2c3258ab7042631242a6881b079e0f549f58c42b0df155428e585788124d745ef54d78a5a64f2a4ccc15097265243b499970a41507e28d8bb5067e084c1108c4f06b2469c3f7884d0f96146c5da833f0426312431a99232be249fc2be819f0b9a497461d52db844252628e8c6570cb2194c6008b0b30de310a4e4c21310fb18d4bcf43318eda0cc2110c9c9138e57748e88bdf10fa14b411086b50d662d3c61d86450796132c26e81b1098a4a14209808f08ad08861108b8ca12f1c2c38c88a11132615cccc422190fa14b41108a572bba47445ef851b176a2af460a9861097e2c2cbbd93f1187521f61108a572bba47445ef851b176a0d0443e871b212e226460a91d325b521f628d8bb50d6a1acc5a78c3b23822adc439889923a6507a110c51b176a0d64aee91d117be0d0443e8ab704422d3c16386b5295a4fbc3f686370fae30ec265819f33a921f628d8bb506b257748e88bdf0682084c31f942f10fa1fbc61d87cb0996067caf88c48a3a3146c5da83410a5e18f420499490ed2146c5da94d714ae147428f91d10d0a1a4c1a993eea9af))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c2c3858b18d622246c083dd1a922d8c68082ef05ba2cda1eec0e107b931ae04d8d2d2d12362c401c1f50b1d0ade35285850b12596c07183cd084a0adca80814f26ad163e0858c6a856f026c6bc965b079e1a6430d86230d4a0adc401816902ce1254643874d0b1d0adeb2d80e32a0903e607c80bf018632146bc933d18f103e62c28589079a109407c877d0f121224642965b01c635e499e8c79056e02a40a795058d4a4d5e0c393198242136215bc25d04ca5b1c63b40f98b0a16241e6842501f2053ca80931881f31e442c286a50c4a184c2c5933d056e00140348c852cb635e426c8c7104ae2d8407c92cb2d090ade15b85850b120f3421280a70f0e1dec0419319990a35e43c885850b0e17c49ea820518f631d4ad48c70990b051464242b78b0a16241e6825d2d8e4c6468b82651a5a082490786230c26115406d9411056d4cf62c2858726014c660719645030d4a362c2858919ca35e41e691ef98e6109403480bf01061df43c88ce988e232ca4c6d1ef02ee2634674920f8b0a16242a283cca3df05dc24b8b9d828a051c5ce498d879e125c1f981770a5a26340a28b9c9a4f07c43ba4b9d8c461614309858908aa0f324c6c98d018a31cc03484333095263629686230c36026c24b848f007a184c2c585890e4e26344ce8d272c86049c51e815f02ba33ac66f8d7d19dd263665986230c36026c24b848f018a162c2c48cef131a590c5ce852f08e2616c252498d8c46186c04d848f0b0a161c02b8041131a265c9c686f30be52e7666e898f24e22e726bec73f0af135ee6ca96411b1d35e62c285893015163e2c786990d4a161c91885012631164e35986370b2535de37985ee9aeb1a942c28589319926366728ce70136186c31180431aea123c4c68ce299875424040417782ee330a6bac6990d4a010c27e4d6d9a8a08825edcc2717b614bc6224d558dfa1452531c2fd120128ee5318a4507aa28ea6a2c5850b0e59b26a1c10d0301349e2c5858900726712691c1fb1a2709ec9464d118e02338636f822082ef05dc6408ce082ef05dc6a2839d1aa91e060198233010254b400387810edd05de0bb8cfd8f1e11c2650c06901013206352869e978b0b7c07b4177b35205da34fc14709b905de3cd80331a26042c691869f0ede05dc6bb80cb19fa32020bbc17704ba344c0858d2300661e6c34f876f017a2f1464080c92ad6349a0bbcd130216348c019879b0d3e1dbc0bb8c8119fa32846bb4cfd8d4e16142c580d1019e349c6708207298a047c8f74ca182ee2f14640400dab3e16b400683da978b1a94b2884dc8d3f161c2c48bc50d3e2d846be83f71aea0fac1f6847308ee13846bd8ca102be4c7a5b0c20b0df2675a34fc6990d4e1a7c2c38b611af105de689810b1a4600cc34c86a70d3e161c67e81770246047c6bc8ce1018e1dbc5e28b6187ea598c5b04cfd8f0e02f43b78bc501b2038c6508ce118c70544ca64bc58b0a161c99e8d7682ef344c0858d2301d61e6c019861b0c4a318c6938cfd194205dc6b6829105fa5a640a793d882ef33f465080c90ede1e6c34c86a70d3e161c5e2810509c2483c9ce8d7b1aea05dc1f983d307a235dc23d8a38978b053c5e28d7b02aa4d5a67ec0c90f0e65340af8bc51af5318e3c38c63194202fc6a1994c98c7318c6a88d6c98c7344c0858d230f761e6c01982fd03925a640c5816119fa35ec01d8d112d66318c3b75357830e338299ec3ff267a35e437c96eea433033c0c04d2383d6348c6be4bc5829e2f140c38ca102a233825e2c14f030e3384066876f2d6635dcb5b8bc4a41f13842c3858909da0fb46ba4d7f81ae354613f96da9a87053c0a894eb19c135060f5876e9a4716142c38d7f0dea17ba688c5850406161c68893d51af93446b3f83f701ca47ec6ba4cf794f22c92631c0cb1aed311e0038080978b0fcc6ba4bbf8b0a161c2f7431585f60c525b1c6a705da5a2a5b0d39d1ae92d6e11b94c6965b07a417d81c8958704a493c4a199a865aac6a049ed8d32555437e458f988e161c2c589ed0b1e07744a0806100c6061cb15458f8b1e27b45618b91188e0d7c50c830305fa3432541c03f00820a624f6c58f172204ac56189ed188e0d545968bc50696318a4f6d69f13da2e442c78353188e189435385850b160cec5df8a9906ba2bb454181bf19ee2cb2541c61b0c4a1a9cc7382eb2c060a424f6d8c50b1f163c5c849eb8d3216142c393010df925062c3858b03f6077249fc6b31845163e4f589411aa2163c49f8d232d3e311c30d86250d4e16141c4838713da0bacc7396032a0a58aa4f6cb2d15062d6c9a287ef16c62134afe493f9282311c6a08b6113da0c0c49f458f988e35045b0858f1a224d5c9384d11988e27b46a08b61127f24fc938458f9a46311c6a086250d4e161430985870b160bec68881dd23d607fc90c82eb19f635945418b5b16ce2cb42c78c229a47311c631c3031a812d86020979a9283311c2c28ac316c24d7cb42894096c32b0c5b0969f18c624fc541833f24e22cb2631c349067a23f49388a9896c32d844fb8b67067a49c45e24b618696483a561cc4713db1a9c17649eb8b0e27b44f58ac318ce2d841a099a096c3161c62386a71a820c0c1768b609587161cb4f8ac3188e1a9ccc88d4106062d841758c632c060aac69159918b0e27ac4f6833f334133de18181a119ed) (q (ReplayFast.packedGroup 6 0x31c406380310c26135490e862308aa4cf466680e5084a00f4a0592ef191e010c2448cc50efa0434aae42b782ee2e7430984d5243a188c0b58455267a021c3538587056e031c0608c8918de112c691940b190631dc5b182ef18f616b463a82dd16950adecb78177173a05ac2c38c91056e324c6418c95a48e14346b64c9399220adc0438177173a184c26a921d0c4605ac22a842509125cbc5ce81771926328cb2e8caa9927161c22596b31b0532460bb8b9d0c26135490e862302d6115499e8425010e32242448cad2d660ef6b978d92856f0fdc2c7861302ee2e7426a921d0c4605ac22a80e5007a07dc0f881eb056e31ecb8c8c76856f05dc90e933d084a021c244948d045a580c6838d23192505ae06e858b0b0a53140bb8d79173a021c01e82b702d6502c97783bd0082021c0bb8b9d09aa487421280eb08e2121c3c9879702a21ed43fb8ca91926325464e9693069a14d2642c3f3258931ae1fb92c482d705dc0438d7902d6033c17b416b82ee0adc04381130b161614a62968501f61e3c6bc858705ee4c040b542f79a920e746ad416b810e5a540b5840105ed0ade0438cbf2d02021c0868177173a35e466380dd243a109401e940b25de323c0218151198a0fcc15b4bc58b0a162c68594c51a0d2efe31285850c26162cc2a8cf495e74724b4c49edabce020a4c6c20b29c922261ff84a525ee1412412c3a118f51eb606680c718f11e0627592328be71abc9e943bd819e5a9217bc5870b161dbc6838a1911125aa215bcc8f198a331c22f87ac82d700cc01a8cb481f334b41d08d48810f05ac04380f902ee051c1de82f7007a0adc021898c877b1a9498c42b7856e0bdc01e898c85ef16142c48af282d705dc07c816b010e0ef43c0933d192e068c64c85890b0a0f3430d86250d4e161c26a81210de6323c4f685f32ea607fc64982ef05260b740c38167192a326464f826305ee2b2a1dec08701aa2e7409080f782ca061a043c16b01f205dc3528c91010e4cf40d180f72cb631ac26c41a38dea648a07bc17701f232442c280870b0e17c466c8cd719ca32cc08a85890b0a0f3401f803d0c46184c2c581ff040a33546699649077a339c26a845500de00b407480f70f2a0bec0d143bd99ae034465980330a060ffc6ba8bbf25f1021e1de8825010e348c2c3844b271a596c35286a709b2502cb2482ef1695021e6bc965b077a334c3529857010e1362412cce5104a31cc0658cb319da10041de8cd303e2163a412ccb30b0a16245e28115022e3364673940b079a335cafa8824978b00fc2c4858b007a01bc0168ce519da0ef466981f1190a034466b8caf04fe337c6698d2319aa062c074806f01a632cc17e958f19ba1e345e24caf807e00f403780d307ba02ca642cced077a334c0f88ce5080200fc2c4858b007a01bc01680e90eea32ca1decced007e00f431186130b1616246428ce5080232bc66c81f7199632cc5b1921d022a335c22a80d100de0ef40164ccb99da32bc66c869909aa34446734caf99da321467285850b16080cb2581bb05ae32cc6578ce7022e332c0a48033045a1004312861318e6095c065952d1a82344c66a4ccb8c46504490e4caf807e00f431185850c26162426a8123079a5e1c22a4c85807e00f4352965b01b23214101806502461362642c5870896338c1fb8d7918e600c42c2858b19b232141169603037e488466b82d719aa0324659811501f61e3c6a04c8599b207dc2c3844b19c60fdc2c28589079a10946bc8c7319662d8c08a8cd70192476a0b5c0f902d633ba043ccb30b0a16241e6842518e633a43c9877f0f6a022404380c9000e335cad3940b19b131ae6bc933d177e31cc66b80c90b0a16241e6842516c232cc66c811501121df43c880fb05ae5984b244bbf8b0a162c11692cb30ad20962128ce519da100406884a92e6a2092579c9ed079929f6b208d9493db188c30980e32c4505ae0bb803d0b0e2e74090816b15e6038c4f6850d248e0adc4c649ed95e6038c0909429030e32bc34c86a50b0e05b4280844b88ee48c20b5c4d5243a048430d86230c26161c2258bbf02d6115428680db248e123cb9b848a889716142c385ef16c24cf46bc85850b0e1b7428692470be227b40f1820508965ce468d8d4d0c4a184c12a86a705de31ac6c497332e2213b453e4c6b85f6043c6658c871a66341416e80eb2b464c9a5cec1770f031a942c285893379112e6478c6f1932325c64981152b520b7406494b10f010ade2c3803f0082328c6568c950b5a27020b5c61309aa487431184550c3618942c285872602555465794ff2cf205ac14840f982ee03e422582b695ef18bcc09444b82ee112c5ce4af38c461614309858909aa0f340a284549587042ca4e498d87ba061a225c0e308b612ca15bc58708b648c4671845f251903e60bb85850b0e162407c82b719c648c41e68425089635e42398c7319d6057ca80444b8b0a16241e685872462026c30d86230d4a1244b2e844b23dd0ade0bb85850b120adc6bc83cd084a263464184890efa1e442388cc4931b038cb2d803d008654141eec12715850ade5ce817681f305dc4c6928d01f20adc6c583f70c460f3c30d809b091e18942c383dd1ae22bcc4a08d811a2e0a641368af495e735c46c5809b0c3618942c285871a5a0a541338af315ea173c57b43dd998e188c30d809b091e) (ReplayFast.packedGroup 6 0xec01e86bb137625e4c6c85a90ea2273464386170c8e270c25a86ad0a5a23bc32a94f328e20a6c15482ad113e2264a0f884b2346126425086e10dc664144c9811d2466152c2ae92b5118d31d601d803d18df17342d389ba978b176c4e149c78a8a321a468c4c1007a324a45ec53b00b600f426f85610a29150e02c8039007a150c3248451178a115a388c71113a122e62be93148e231c4445c8c75117a620446348bd80b600f463748b998ea271c468869b0e2222e42a59863118d22e664789cd0d5a00f402d8c7511a212fc28a84df0a5a22e401d899f135622f49d384cb12f1234663a871100b600f426d851530c2231a45ec99f1356264c4dd84b92c2922e664789cd18ea1c4401e88b90a76137a45cc05b0a061454c30944b11a20dfc45c994f1179324e29c84dc991f1c444638c7500b600f4c3085150a8e137a63ac6cf18e2323ca73988130c61d3c4e689ab0a9600f4b5a8c7502562592648c62d0c6e18c4c3389d498eb01642598039007a324463a8978992318f4297939111324aa4999899e991f1c444634c898c621c725b0c63d278d1c466488711191214b40a78b61044225944e68c8f129532462a38c88991f0b241af86ad2741255e7c482df1f79247e48f89390606255a644c711190f016c01e95cc923f0c2c188891e990700f4cdd8c818d52137263dc4bf09b931e601e8c778d3613725b0c05b007a2d84a458c6f8d361b5c28a84da96c30dfc01e93c926821a74948837f044a19bc02d801100ba14542b584f12f7246a4c3a875b31b217da388c14f007a5ad43678c6f2522522c38884c109b61bcc5b0471180b601640a7818700720534637988b18ee1b3ca45854b25221d3c2a289ab139a24b4388897898ef00f4b5a899e98eb15142284c71807a4ce25b0c66f00b2004400a801700ba1cfc5b0856507d2170c0ee93cd131e5ee2637c03d2672053c0098011028530de0f88c0787fa56225e2c411096525c605895b92ed9256e4b498d912e1253e4a798d912b52e7631b863f11e52d8602c80110aca666c05a4aed80d202fc661994c8f8b15f494587c5270527b64f689aa94fb506c3ab49ed8aa6264a4c7c21b05812096020803f0c52187c14c48239046155c2af898e9047230c2a988c48f87122422f93048f7f00c4b3847ada46e52440ec45d986ce0d6457643bd85ba3d320d1c1a322c2117c8ac41a388c611848ab416b877a112c0d185d9019605ac6728121017e329c05e80f68bb302f42ec45e1810e0eec67982fb2ca5176604383bb0c46184c99b84b48897021c1dd988c834705ac6398087077632020b5c3bd018e0124b3e80c118de05ac6918c77267a32240d18c830b5a021c0d18c8307565acc6388c8702aa13b4ac0931e834711dc0d143bd829203e215bc6c7059210820d1c5870b120faa0bbc7bf020505ae06687ad02d60524698416b8a5a03e604383bb2f85021e0d18cfd010e068c0898177173a03e46bc816b0f5a112c15b85cd006616142c383bd3352342c3b783f71b121bdc11085e10bb230da225c2b702ee2e742c38c94877b021c0d1811302ee2e7407c8d7902d61eb415b80330b0e0ef4225850d248e1f0c0fb83a10ede0fdc69447c3834605ac0438d1f1a8e07d41fb9588889735b415b43bd82d6021c4128c78856f021c5ce816b02f616142c382b7077a35dcb2343bd856e021c0b59654856f021c0bb8b9d01f235e40b587ad0346044c90e84250d321a940918b6119120ef41e782b70f4e06040a88d95195a1bdcb5985010a290ade3bd878f13d903e60b582b708961f0c07c8d8b1a6a208c0f98d4a81f31f0c0b580f914fa07dc0fa8d1e81f31f0c20080f890470ef41f988228f87301c3e183f3173a048c309844b056e05dc26a921d0c4611540d1803d012a48145e2858e8f871f0c22582b71ada0ef60d18b9d010e3614b2e83bc980f1f0c2258d6d1b1529f615b88238b1e068a3e1cb9d0dee363c2c38177173a1434923861309aa1bdc091816b089648743118455007a29f46208095240a667a225cb9d010e05ec2c285870bde1bccb2f40f9810e05ac07c42b782d6021c06780cd1a59068e0b58177173a021c2c38cb90346491c28682b73246112a15bc177173a161c0d192470a1a08846a28ccc834705dc5ce84d5243a10940438cc9198a0adc663816b197203341f98c750952208c3e185350e2a184c3118455007a0e841cc8cbb1982333c09181a30dee1d4c04a873f240a301a63ac16b173a32e42c285870cea333c6bb8ccc856f021c0b58b9d19720adc6668b6108970e8465d42b782d632e430d86250b0e112c65d99a9056e32dc06c85ad0526323c1328b06889705ac65c83a1010d0ade1fb816b02ee2e7465c81f51af231c404380cd243a109401e8123056e323c01f92f1040632d4119810d23b50ade0bb8b9d024600f49028cb70b5a31c40b58cb9243a109430d86250b0e026c244826505261df448987bd00ca567c101818b196905ae0bb8b9d09aa487401e86230c2605ac22a80e5267a0adc666844b198a31d40fb81eb19765c6465b444b82d605dc5ce82b718e2184c26a921d0c46115421280870b0e48c4225845b191e0544a804c75810e0adc0bb8b9d18ea32ec08c816b18e2031c018861309aa48743118455267a333407284252aba1df41cb8489198235446474c75810e05ac0bb8b9d056e))) (q (ReplayFast.packedGroup 6 0x5402e88a11132207c426867b0cee17341308467194a0f3cc7a987504be076c73d4261893218cc017801500ba098413298f503b23452483c6b5323523f680f8f3505be428a463c8c7027b04f44f9888f13ee00bc48e892d2aae22844268a4f0b9a016402e82bf007600f447e85a713bd23f609e802f123a223c4fb955711421f2c01c803b2efa094447e48c7805e241c46382a51215241e463829b005e00e401d93bd04a223d2463c8c711f3223c4e648c7925a0d2c4e19557114a1ffc46383a30606252a463c8f90d9e0d4cc3f802f12160d8c46348f980ba016c192802f00b20afc447891f0eb64242479c1d93009236eaef81a123a648e2468d0a31bfe08dc80f488fa54e10b4c6c8715005e016c02c8039007601743a798b30bee0afc1928251111e23e446888d711b623d418882a50bb6423a447d8d9085a1d3cc59803b005e016402e82bf277a223c4ec87a11271223e02e842d0e9e63642fb802f00b20afcc5993bd11e6016c1928c61111d23ce01c803b203a37f411b90a091cb00bc9de82a511ad2276317981484df085413748518cb260223fec02f042a084c46b43bd877a437c16f8f3e885b04f44e841a383463afc761845d1d7910ae2c89010827b00bc02c805d057e5fec2158327178a23941528365005e016402e82bf0ffa6364331813d0e5200ec01e8387202a4294216887510a223cc44e894e90a318bc2c89872885b10ac5e2866323465b2c216442b978a23941528365005e016402e82bf0cc604f4394803b007a10ac9a3885112b623841c38943202a429494e8591250110ae017805900ba0afcbfd88ef08560d24496442b91ca18d45e28211054a00bc02c805d057e1ff43318707007200ec01e90131be24254690890703421644bcf8405085624943249948920f1ff447298d9027a24c4bbf894e91cb00bc02c805d057e1ff4c6c803b13aa23944b69347250624d447a834903424ef480948e5978a198c42888f512a6227619f99148ffb1ff401780590076017447282bf113a407a472c13d13de0a945e247fd827a27bc5e282a5113a04f44f78bc5005e016401d803d00ba0afc1b28f35120e24ec47282df05ba23ec1d182ad0ffa276c426862f33461caa483c02f00b2017415f8bc5027a27bca108729268e0e1a472c89d027a27bc5e286630e0e00bc02c8039007a017411682110c6a068415d89db216a37fc69b88df110621dc4c4842b063d237e01d803d30ce169c3169796917b10cc857489d8e521d5a42cc2c729f12146017805900ba0afcbfd43bd85b20ef23e6c03b007a609a216c02f11be235a09ec02f0f9a04f444c91a3085a241c94e8944885b1514216413d8f9a10b429689c30c621954c8d941d0d6a04f4457884d0a8a00bc01d803d120e25f449285a7286e1734c7f88e4827b00f43e689c3085a14b4a0e991b0d5a2144b5a8681257a04f444e48518076261426589d88f9b270c32a8729007a1f34aee96b5133e174463889aa827b267c362802f1216270c95e9263117a0dc409e47cd805e242c216852d13861aec3569959323510b6643842d007a270cb5a84dd098222743e69265135510b64bc803d085a152c9d7889d2d6a321a216c03d0072114424b89c30c62321cb5a8851327617342164851938621d48d187cdb2be267a216c03d00b2270c017805d00721144259841108ae193415d86110076132c63c842d137617742e785df137e170c8ff8de520363c34307c0c90b1d10b64e187150e5201644dd85cf0b2226fc2e191ff007a1d5c8b64429869e18f42be81a1085a46c4214946311421f2c6378854885310a421a98f90c1d10b61a7863d10a22164423928b0f9a227c11f842d28c5237e94e88de98df10ac11f4bc5805e242a4f6c3470fd1271e16288b89347118ca8048d191f663644794883807600f432285a88e57195433c47118caa49fa156c03b007a50d2017c2ad129600bcc6c89ba805f0ab4441872b13de26ec38886c7005e00f4b5a803b0b0a169c26585a90bd2268c4c1861513c20d841a6865b314a64542e886b512da26cc49a82cb098256ac26d488391a2220c4dd48d18e2200ec01e8c6f0a85220e01e803b0b52191c477472b807600f44ea85a90c8e23d22a1c65524fe49bcbd242ad8e56252c01e802f2d6a1c444cf82ad0a5a50744e6854311a225e444e89ab081212e428c876911621f4a156c03d005e5ad438886c709ba130444e888311560ab2441c03d09ba1aa425b87110d8e15f438389c7139a1acc44182c5319624b24e3c417007a00bc26e84c113561c44b5a889d096e150c4bc896588121482395c71112961b1c017803d2d6a22648d189c30caa1cac99c889c917b1574463489d913a267a09ec13d12c922762a789aa911f24c42ed89348ba3102429793e0805f271c4bc85d1135600bc11088bd13262f1438888d1139a1aec44798ef025a231a447c6af007a22b4455884b0ece1b84a0e85030a5a137a2e8c02f04421c4428b8c750a0617444f694c91385174602d802f044231d428a85030d5e1c4435d858d00ba17443708893111621848d1888f137e17dca51488f8e224b4c94b888f113a152c2ab8353079e070c4b888c68ba317342e894a3137d31d6388803d09be14b420486bb09b612dc25f899f0a9e14643b488b1055b1cbc1b0894a805f088463a89c70e221ca402c8039005e) (q (ReplayFast.packedGroup 6 0x1b7e7068e370dbe38ba3c5c78b100e029400483d691af0eac1f883c091a70fe401b80cf02321dba466c1590301231e01880bf0ec5223e23b80b49107031c0678e2a90bf01842fa47fd8d7e195c1ea85d30b5e217c23247cd80221a6c37d8a490416505a3e4c011233a4b8a057c0110ce21b641f385cb015e075c9cc85008ab315642af8a408f8f3d447ab8e431e323d4c7ac815f0b5a28e23e2c3f90802456a38fc033006236ba38bc657109a207c24c94028ccb212c3ef86c1060e64cc17f85cd2ff11696203865708c912c636993a4885b004435192e7256d0b861708fdf072a3f2a170c3a132950ab652d8a2306da28a20d1c035296504f6088810480bb12645cf405b8fe24b843b488a50a3e17fc38e405984a2095c0c981bc807b4aa48e991de8077004403292ef04121bf201cc11709d2057c282932b263d00be17c9698802f00442a282ed2b7e1aa49664015806e10c41fc93de8027184431082588023005c008802f007600f400a890311fe016448785a7286e00e400988d7123224549a285e90fde2444426865311bd016600b802f002a240c47f88f900b2017435982bf18465fec46b403991f200e400b802f002a240c1a08011007600f42d494370c5a004c3fe813d2d9d00e600b802f002a240c1aa88fe802b23e4008803d002a00e4152801312a650dcbbd89d480730d5c47c8341042a0044648813d0e3a1c6429686872796474c3fc83a30602320a00ac02f00b2017415f8015002e5fec4704015802e00541ab835d1285005601c802f11f210b400b801500ba016c4b486b303b225b432c96110b9a60140d1405b8072084414e88f9069a016c09e935b13a904f60088899114a474c3ff832b07460b0c18099ba80b7084447c834d0c7e004402d95e10e320c0444c99bb23a60b0c195405b91f20d3431f80110d0e4f2cc0392e106022294641852d0e3900e602d83570071016e01d803d0b4e17344418211053a23e41a6863f002e1c144b6895f0cb2237cb0888770d061d9c3e38c4f2bde1c7201cc8f9069a00e402d8c2312a5016e01d803d0b4e173447c86870d5a4f2c11087ef0bd221844a988a713c100e601d803d0b4e173414e88f9069a196446f961110ee1a1c9f64017a68e0042009c02f277a239447a4011911e00bc00a805d027a016c15685cd002227bc4c487cd13b6173c47989e68023016c4bc803911de00bc485870500720ab42e687cd173a24b41a780112eee26ea008c211055a17343e6802f00b2017415f8011118e02dc4968013002a005c01d899913aa19949de81a10f8a39b420680a1136604b446642ad80b624b401d8bc5055a260c01c88f50f92132c4ea42ad978a016c496888f007609ac4c4803911f61f2426589da807300bc02c805d057e231c01c803b007a193412a86290966114a135d97b2aad098674890ab04da413a12fcee522aa09b484041a392d6173c4b4405b918e264c12f802f122a195c496888f12361ad424c805b17f2235a02dc02f04be245424c8657111e246c31e840700b2231c21284b1027a24b400a803b00ba068c2a5805b04d6228440f884d08ca19dc1e785cd04c261d40ed89110b5a403202dc13d125a00ec01e805d20663d7416e90eb05c2169402d92e5055a17c202dc05b00ba560a2d2c13d005e00f4463801500ba458c479802f002a005c01e805d03b60fac48890670b5a455a170c03d0e7e45920d1c02f04be245424c8059118e1094258892d00b600ec01e805d034640cc7ae82dd063643aa0d1c13d034600bc12f89150932195c447891b0c7a01644638425096224b400a805d04d6228442686770b9a23ca135c63d0d6a1c6438b843512390986017803b007a17342c885a4834700bc12f89150932195c447891b0c7a24b435a8059118e10942588011016e00e400a8017007600f402e81db07d624440d1826b04c2118c7138f73208241bc21a82e084c300bc12f89150932195c447891b0c7a24b435a8059118e10942588011016e00ec7388e4904c239ec170c2df0e3e16b4b04426b911e00bc48d863d0d6a00e401d8e1f1eca40e421a82df0e3e228442682ad0cee1644487425f84be24c402c802f00ba234c15d88c7084a12c400880b7125a00e4170829f04d608cc48f8da485c319041088059005e017446982bb0cca101c4638425096224b4447803b1a5e3cac80b8d2b05c20b7c18f97ef10ee228433d871913dd097e469888f11ea097c47d49318932270a48fc02f0072005401d8dbd1bc237dc16e82651885234e46989c284d7223c4f7863d125a1ad4382866500b2231c21284b1027a004401780b7007200ec01e8cff206639c46f080a1086a23349d488a1113260e4c88826b12da0e0481848d380b2231c21284b1027a004401780b7111e005401d805d0932097c48f8cff1a0639c405088d3124a40c4b68900d057e099480b49258c66099c13592b931ea21d248fc91f005e016402e82bf054a3caa48fc92d005e016402e82dd123e0afc1529088923f247c447802f00b6016402e82bf064a0a9415690c513b61bd42c890c2923f00bc02c803d00ba0afc15290ae84bf12643198059118e1094258892d007600f438286b504be1c6438b891d086a40cc16f8f5c923b00e401d8dbd05be3782130c039007a3afc21a8da484bf12643198665080e01644638425096204f4008802f016e) (ReplayFast.packedGroup 6 0x22648d198af113621bc5c1489b913626643e9854f2c7e2c04be38a4a9a0730945ec8b8729b64994cbe4543897e2a3c34d94370eae1bec2e685e90a862e245c18b7113b7196c2e8454386c2276c6148543155d276e2a7872f24ca276c5ee4d0199ea088445884cf09a612fc34d85450a8e14ec5e68c0b16f634046079437155a1d5c60994090a85340625b86b310352a3e36386c516f5276e25b940d10ea195464f8711151e239c4ed49e5b0662792458c5470a8a14ec25f84b70d5222c267fc7570df522c62968c17185a2f843628d03081234043b488b127c21cbc3318353161a4f249854cf58a76151c67a8545096e1aa425f8c171a0614b467f88ab082e3402681c54f18593406616932f17c133fe35d8c2d0a9e4d4c397866306a62c349e48bb705ce2e3a67ac53b097e33d460586bb0d52151429d852d1a0262bc5808cff27920d4c1be964f0e5d340635688ab0ece4ea45e94cff8a762ea41738b8299eb1ab425f84b70a8a14b49a1881b1799323e647985f00c933ce286822099d708749044ce9840e080c1284ce781d65a6a671c03101924b1266ac0d52d6d332e08883f52ea918061a2860082ef1614355400b83ce002c3c480a3000a001c0bb4cc982de49aa3c2c0bf0f0a25f2313c6d30a1a12fc25885cd0c4d331e36885e90df91a4e349832c998b084c32a82ab31a25ec265bc357196d330e06384869037102440d852f2c2d330610a83410cb20a94318945f0fde22849e58687338132de1a09096996b01d404c4891874e4cec4484cb38596521a2ddc5bb23d532be318871d1132474cc0f4cada48e123a655c29f2f9932a604b97ff2821329e01381b8994b14bc5e745978c6e165a651c2030635327e1a0835b24c222ac8dd87670e361a1c8e24c9d806200d401b90372e86387264cd92d2ccd165e3598596992f00ac0c997d907993256a2b80a4903b0beca5e4465ad260b7c3da879313090f7636483d50cba153420684b9103a1192008c01107b9324e00892f099230044938423d802208f2647c0112eb1321e00891fa990b0044bb04ac980222b2209fc011027d320e008988498f30044be24c758022470a638c0112f1931be008978898c30044a664c4f8022549a621c01125dd308e0089642981b00449714bf9802256f2114c01104512f160089222973b00449cc4a4f80224b32520c01127250ede00883b6947300449964a0b80224c0a443c011110d2826008929a882700442094a0580224a12501c01124f127de0089204805b00440164065802201923c0c1110f0127ce4f988bd217e10c485948bd886a22f24f9cdfb1bee10bc6f949ef907a2a7a4f3ce15046640ba4f0c01124e250924efc70f31a51c0e0ef92d503fe1c0a4edc01104521aa419d835328c12766008927105961c4c488943b2396136435586f104065d324eac7313381076e337866703b527460ae9322939b043c0814889822213ac22f888880730ffc01c44298e0a10a24e1c0c71a8526fe165939a8f6f15343db44218d8a10824ddc03525f126ce384999893571ad4c8f496b8d6625aa4b4c63b12d102be2b680ae8b4b12642d2499f8e2650b24ccc63729ed1f661a187d885c71ad4171499381aa662a4c4c6ad2c15261608580fa911f0364447498385960baa27ac34d28d512ee0f284f4881f12ec207451b8aca146a4bec0bf329925e60b2962092db158c92b496b8e0a5162346c6b10d1925a619e97788c170b1c305495f8d5e57ea4adc709306d254e3589864929f18d4af8494b8d5e56da4a2c6bb29bd250e357978e92770d84bca407d8c4601f249cc0372ded24d602096a6926318cc606492d80220824981491fadca4c4c4664015886257943be8083001200521e3c0110492531403897f102920f1a48ec0cf1909246e0af810b01d613b43c596769233282c1a0834d13fd24567ec839721c118063b391bb058e56d4300832a9223004409991cb035a4a1244bc6d327c9024632383cb099606bc26e80110796131494284130122115a411c6c52b810dee1bd88c913421cce080894c89373b840a8900486f7244441189d3119225ec4e28561135a00fc0218903091a152c32a837b0ce2599c4128353112e27043618733234212fc4e7849b0eb21c8a44bc6d930650dee0088561135a006c00c801d121a0dec4e0866930f90dee1bd86330caa1024383857f112e22bc8d08855139e0844a1888f09223208c021803f0822123c3348903089e0eecb3389d3091a152c46489c5121a27041bd8897115e4cd402a805300ae12fc93d849b25f65724110490f897e143426c490b80861b4ca0249038c22185c24748239046274a47cc0eb02165682411c823132a23e42bd84c7093608844a682e711f704dc4b3449b8086143436984fc813b101c24d809d08d123e6464855f11f2240c47f88fa9207157c0298019007e054476993af12f610cc6d48099026e5a7c75789670682273a411c57913a6208c46489ad132a103447f88fb02a64a9445688ab1096105c0a889ad0086010401f8e7d0a421a1434584b9134213e49b88503044251544a648ff80aa014c0c348fb808600fc7fb8e6708be3fba47cc043007e45ea47aca0914060f5450248f381aa47b2477c8ef1c4a0fd470f48ef87e60ffc710487f904221fa472c0d909652386008972a91bf035c9ec80b5082209da403c3f70345)))) (q (q (ReplayFast.packedGroup 6 0x1decab75237a46e063c33a899b24730e6c7a34d55a8365a7c9bc974693370bb435484d902421a740718187096a12cc0b381690252506cc3f80170eae266c6aa52378742063c33a92231ded476e15591daa393037c25a84b325d6023c33691c90326281402b81baa4470bb4354905ea1bf0a2caed4e4382a6390a82fc14d2a861372758c1510f09063e0c78eb11f92415e1cf90de9d63063cae74e138e8a05d40a1838500ee01ec1494d258eb61d6469291b2965b010c0a686a9029201c426e83ad189d063e0c78e131e7e010417682f321be1a74354923503f247ac59685c31c1608d4064915900ce01a46278ea107c646fa709c18f00820bb4adf82f30d3a1aa4166923503f247acaed85c3165a415c145922308e21e4c3bf82ab05620e6c7098ca11d61415e14d9056965b052c5965057828e39f426e83ad00592cb6b9e84d883934de4910418fa8760a6c823818f1e7e415c0e490e502ce0e141c4825d1e7e11c43c6931105da1a74354910b0e7e441c59680e301aa43f4b5f8ea0965b061c09084d90e020f4e2a3875a8393072486f418f8536411ca1d810f244611c4075878d0f321de415282b1072a0e6c2c7905f05f62cb408381cf031a063c36483d30ca616bc42e91bb06560bec5b5522387363d320e4c4710f1a1de417e82630392001c0a28e0b046a03248ac521d8b1e3bf26a1cd4316a54826b9d8514a40b4c7ca5d8470a3f71c3c3868756a3df0e6c777504f84925fc2823d04f208e07d40f39056a08f413c82381eb211d413e0f481f703e6413a82cd05903ce42428efc1eb03ee3e628ebcfa303d23f2212dc3f900d2096a8e4d5510131141e0fb8506a38b18ac2948a2ca387558c46b4b8d88be0fcc5c651a783ee61228d0d08d21f619d488350978db213f2187c30f02221b92132c5db2941002e132800a9f433ba47d08f9d212e3e6a8bdc3f51e1945ae11b8e6ca2b70fcc22e891aa2b365bc04051579e7a3d1c1cd8f2aa12f0fc4786c4631e1938ce84b91571c6610bc70e5157886210cc8b5515580c20c6a852c19d1409425e8b28e2b086a462a837d2db08c2117476650678e9e051c3924e239b5a117c711503187f20052468c8d113cf4e7c4f3494f8e16085432c979d30d11db6109833f268a1db44a7501b878a00b280ac5ef24625ed27fbc3c90b4d3fbe1dc802c905b12e441697a09eb34aa48e9944d234d3d5ea0992e502ea0e127a9c41324d1238608f80e311c13d4610d8f198b0a191c315442d8d4e10b24f6c21313d9324e01f8c929e1b02fc48d4ee18de25bc4aa34c478de2551a0d4c9850f261dfc3da81ab0352011c6234ed3832606e2761c6a909ad3af6311861b091d39f603b807b052939ee201811b2465399e2ce95172dcd391e06a816d2d761214bdb4de5808206640ec82b500c900363bc880d001909f60c8827d00821674910979108265bf26cac0eb2dd9364e1f493f30986136a6c7c4eb01d65442411c2c7067a1ad44114a69aaea50a452047cd8f9a1362448c357067a2242010c02300410dde53483769b1706640ee4d89951204045564a5394a62ff42aa8c269b07644c25a4d499a922aba5bec6c70d861b145be437786ee2a626c0c3ff0a1535e606b80649aef35dc6de80c91e5535de06580d11b6534d669a8a5b183215446174d75923a391a010c02105a935c68de998c9ab701040ff80649aa319ec93792629a9b06540df48db858e0d0c46d4af58cb2195c3298af49a93153c5564d478c2e184401f804309293516b5a883726e1350e5a2854f167534d669a98b7149534d62ab98ec9a672c2424c8af09a631264555436b855a0dcc1b54d2d846e1644559485b90b616ba694c6d332a9348e5d9805d80ba2e62542c0b12c790dae5c8836b17712a0e11b8aec94eb3b5c4be8e2a94d718643088a8286ef29ac1bb8a8494d329a453a4d1b8c764f1268bd31d263534567ac82dd21c92a36144938f0c5529d6546836914e929a61b8836d14d1344e35a83453161344617682f30d3a0b3496586fc9a170b340dd4d05949e0bc2197c21506e20cba20fc2c7067a0caa11ec41f0479340e38a875a9a03051c7dd4cff8776021a67ad2c1339d2f7e367999a951f017c18d44e38d7e495442594970b5e138c37049db82a23672371c6af108e212c2ca86e3033e0c041754999860e1b04372496bac5e171441b954d09b524ee0ec81fd03fe1bf2213c65504260aac1ad833f2d963314a7e8875084d22c61b086c706820b2449d974f113722649c8486f8d9e4b942f886fc8c07081410582ee8a87151c2a18c530a5a151c2a284b709a614ec9bf85430c06226c4588be3177230fc31e83410afa1acc437889f110a0b245c848b197c62ee431e834110de22648e988b116a650dc55d9345172122c61a086b5058e63148eb489b8a8614ec617854517c610242a38c530c7a12dc296889b2c2e21ba44dc9d306960d345a98911157521be38e8c528e370fec1e046038a8612fc60c86cd0a862e422fdcf4f0dea3cda2a1c543116233d429d8547099e12fc34d84b70a8a0884296860316762dec35a86c706c217ea301d37f0d8a1c6c4378d030d6625acbab8603170521be2f48cfe8e3721bc35a834b0e365d5c44f8b8317be309a437cb451696276c59745439a02151c25f84cf19ea088454788b109a612dc2a2853b0a5a150c68186b3283a) (q (ReplayFast.packedGroup 6 0x3541018064905305140a3829b1aee370c7bf8f4d1eea08d421980890efa1e0c41988290fee45e46ea87150a6945e626c84df1ef612fc08883ff0a0a1294275845b27e63daa307c3770c1e4b8c8fc4e639b1647ac178460f8c1e005c73185471ba9398e731814ca23f080c1784e6380e2183c00b86f70eb6506cb4f97af0131183e1bb860f1cc53da620195889cc747e48fb867503ea3ddc8c38403256d183e00b92e70a8e1d5c88f8377246e4894731867503ea374c3078ef69cc70b5c8bc8efd1cc648747b4803f00ee482c17491eb032228148f8523785ae48dc33a81f5253a4b0295bc0cd0b1d48de95b9236a5cf447c0a652e3a3ee19d4966c39f22554ade4c281130eb61b743cb8839073e44a46c0912ea23f052403884d909861314919911f0cea136425f956909be5bac1bb92b72599447e1bb917909b212fcab484df2dd60b5c88f52b7a56e07d494ec0cd073e4a7489152cd9dee4b061cf8f46a56f3fb49128ff5256b03ac94dc4eb2d8146560b9996ca23f465491b8033130a044c3c982af073e44a448e911ea46f0e7c7a652338082488a8bcc0cd01a23fe289ed87f0ae2264c92942338466022282fc7570eb61bac38793629ed337640648f68820f03ac0834f699f2637640f682332a3e163a3c0ce9500621e0491984e91ed13a566d88dbb006a1e02717c3f70b1d383e9f983e91c030ed426e4c9583ea0aac55985dd0b1d02dec3180b686ef0ddc0a38c949a0b0aac5594c9586ee15142a3801705ae341464a84d5096a02f406c8dd51d2a380473181f524e23faa700c033022647dc07d81f50f264b141fe911b1c3a4a6c7634dd58dee1d6a64acd0506ee151416b8c951c1e12d405e80d91c021c7c77f8dd51ffd38060668e010066044c07d879323ee07d496284031c5e44c494d8edc9c1f325468283770a8a12b416b847b08e6383c38f8eff1cc6417c6ea4e639fae39a46ec80c32535397e0a88ee49c1f03347008033022603ec3c9877f1c1e38dc89d8ee5046a3282707c1f518d64b142019178992b34141bb8545095a116c2a382d71c1e1d5c89e9239246e1c7c64a8fff03ea37540248e5e9bab07d46ea8e63253b100c2c74dd583ea397c2018dd51fa24a6e11a91f580d245627ffd0071ffe39a4274815f1585325638f8daf1dfa47d477c8e39019201a40fa97dd0222100c64a523785ae033415582a5073e5f9491b928d822660ac07d52379c822bb46db5223989e00b40c882f0a27b0ddc2a284ad1c1e151c91187569cbf042c07d8793258a338c0618d9a9c1f005c1bb8d050a8a12b4239847908f6116c29d854705ae12d402980bd251a07d415587570e1e15c439f8737253627840338e0f0e3e397ca4483911ddd383e1cf83991e8645647074e5f821603ec89e879318d6397a89ec0fb0f1a1e4c3c7931118d6029491b913c9ecf100c1fb8f6693c327840a1529b805203c4a418585079927861138a0513c14a3605e806105361d5cc3a873f279a4b548ca839f073244528cad20b1ffe3fc41fa921ca0bf030c7354d05aca20dda4f3d783011a28121bbc017053603e482f811f01c629f49419195096a4bac8f68129024e0ddc25f890f0646015c1018d0486ef038c259829b096a47b40b381690e96047c4fb98b9025a0594095841128520c5c0328c871a8e56e424a8457255618747708b1513ce35241bb9152a32b4a0c071811f2b761364ab484df0d52131425f84b505e227dc25992eb0886080cb75970900ca00fc00e81bb255a095c0a181692b71236615582a511b145ee7c191812336465471b917b1dc94a0e071811f250612d4aa192eb012e137435482f129de080c00e973ca507136426f86a90986111417883cd0406519c143d709050d29f607191ed096a12cca0d8a7d02ce05a4911c75b0cda654282fc017029a037c0c7812320be12d435492eb012e0bc4a778203003a01928fbd00b073e44ea74aceff1c030e7c7a7418f829a01c426c84df0d52130c2228287290e0f3200bc017028e47dc0c786751c023f141cf90da9c0347dc7008fcb073e4382700c0172ca215148fb85470eae12d406c92230e7e3f1c15582a51c020e7c6e68aed1cb138067008aed1d29488e14d97d707320e447de4017831e19d48fb922325024a0c09082f3251a02f406180c91d3a381c01f807708fa005c0d98098a51b488c8fb818f0cea436c940928302423cf40a28e07046a0e448718167030e0354942d15900d23a72941c18f0cea47dc9118f3d006607d416b8fc525ea044c07d879318d643c459682eca447266c911523788061dba908d2711f8147de8fb814723ee48dc08a82d701f61e4c3bf818f0cea4844940812105560ac41ca839b028a443c70881670102061c03494c0a423266c8fb4af785562acc2e78af7158147de91b83a1031e07d49418547250a47dc3ad87570d9e1c0426a82b12422163a942d2832ca215142a392370742063c176869d250a0e6c7ec5285895a116c08a82d701f61e3498881f50eb61c0426a84b5054a0ac41cd927901b2540c72d52838742063c91186751f9d4a0626c927f8d520bb293ccdcf24e30ff42c7523981b212d20d5c5dd03553f3e1cd8fcea46f0e840c78675246e151c2a292712a7e48e2938c1f50cea3bdc77f875b0eae1b3c38084d5096a594477980bd01b236bc38f83fd1c7201a4087876f24af) (ReplayFast.packedGroup 6 0x1aa426184c50c3a0a1c269896b286e0bc40d685fb0d3e04cc63793d48d3f12fc8bc869f140a04a42ba92028bf708b426286f90dde0c0414d93590cde086c3a39389140a019c0468e132ea227dc05e86dd15820e7c89885fb223644841fd8d8e9583376c8ac8efe92d7620c045861d015e0ddc26286a9000e1be4add86ef009a0a6c337874726b20bc45608e12850f022c35480af000e0ddc37c84df161602bc00383770df2137c04586a50d521a8418c820b050e25ac46c898c8c3b022c35480af000e0ddc37c854309be1874585d487029a025caf5461d8c3a620a4b5c14d05e20254733461d815e0ddc00386f90116150c26f859b8d4a1aa435082868a1f15cc68b859a850f0534178859d27aa53bc3358c968157037c143408b815e001c1bb86f90dde0134a6184db0156022c9bd84fd07d70eb441b85e907d5022e00380af06ee1bbc37c84d909b6483ca6180ab0e1e4d8c16694250632082c026829b0c3a45e42568d932ed217c41e4869f00ca2b24627808b0a1d1a7e152890c81172364045461d8dde1be426c84db241e530c38793632e0e5094add8319254e539c33793b70aea18741288c951459187690796510c3a086c04993891319187664a94e11bda0eb41d7848e811702bc1bb8319000e082c37c84db00ca136429683bb2986013495385cd0126022c7338ac505e2164c62783c91a0902ae02680af06ee001c37786f909b6136490794c3053602acc41869f04a21674b8381ad2bb64f5430e896a8d3f052426c459ba2fe3e048c9918d07e6363a055c6ef0df2136426d920f284a530cadd831904160a6c2cd990f27aa0f345388029005602ac032459ba41e509429683bb254e173414d8e6705e205244688ab90b262acc2f483c91b1623c4627812900ee0e241474377a4461a7c00380af041617d41bb80070a86199c35482f1161648dc2cd997ea46f1a9435095448d3f183c003450f80ee039a1bbc0070d3e0ddc00380af0416013495385cd09b654bc2fa966905e20b2c191805515923d5c287437786ee488e003869f815e048caec4377800e02bc10584db09b2483c2fa96690cd616641bb86a32a8a1a7a1bbc4db06ee001a057d27f015d47de30e8458a02b4054280450f8a1e2b128bcc66d32c652a27b8cef702a23922716cd31154137b665a80751a67014c627469f8d3e17bc71685f48d3f19ac69940af800e3dc4026829b05da0bcc34e8205015e144c6f6869f045a51a42f88d1100ca5cf405e91789a23007cc1986110c42095c955814b32711a7e6f6804d015e001c1798d110b3a1a7a8f8d0db1c0e08d48c3517981aa45e28c3cf3d250a381a8bcd16d07363d3c70a91f51d6545b67a08e0d23ea3a8a891ceed02a238fa6f6c04d162b0a6c89140ab8126086c12b861725562c5407380770156050a58ac66b01b252448fe83892ea205d4ad6425ba2da45fc771918d1c6a0eac12d4a718cd660ca057c00705e60814a1d804d0bea02bc7ab800705e608142fb9469009a4a9c0578ac50b9a143e58a82ab054a37b453840af85e6001ca9784dd0a7608142fb859b0bea0bb4353869d0d4650ec026866b015e539c51640af809a001c179952f09ba45e4026829b1ee2001c179820505da1a742fa866b3066151429d85f70b361a9c351943b028e28b4aa28c4f230e143c0578065095a60728c3c515287a461c68b857326ed461e34e866b30660f8c6309952a2f30a6c0a59123a72a41ee1cf839b1f953dfea9784dc9ee301347b886ff0d3a0bb27b8d27f1ee12c2e34d91ad161628127b8c00709b654bc1794e2d80ae0f246274d338d3a60cc62783ad07924fa42e5404d800e013471680071a6601327aed545189d38b6aa68ac71ba934ce37a83d30c1d33feaa28a04992b16643274ac1a44217a48f54aa7855623c2026c00705da0bcc354804d0a8e0aa400382f305da1aa402685450a76151c10282cd2b7e50ec14d84db0b3a399cb7388370be2007c0128aa70eae5da43338459028602ac1c187ac954f01940a3812491e734cc577487b835a2812414c0c31cc1183e26c84df0d520ddea9782f0811f0b3c354808f149d0aa6379875a809b136426e86f32a5d005e26d8cff0d55001e00b860f023e0ddc0a38145000e0aa433a81f51eee38ac89580c9046a163c8ac83f70bba01a48bb804d1dae010c7bf904485530b5c71b8f830192463c8cc913b086608d4044877d0f222612003c60f028a051c00b8377000e19d415488291baa5a7c43d80bd018603248f681651b4921ee9bc8c9490530aa400386750c1e05140a3837709b255a426f84c3098a12fc15881f5105211c42c7879308060fdc3bf8e2522e2020402196eb00ce488a414c1f50b1e100c89182351c490aa600381f50cea183c00b8145028e0ddc14d8f471ee236f411a82a90dee37543ac941b2d3e4de455985db0b9e2a9c560843530ea20dc7ae42a9828a36f40188d771ede100cb79877d010201a4724816511e5001e307801706ee20a400380d105523754a0d969f05560abc2c784a115410aa600b83770c1e001c0688829028a051c16b84d9130a130c26287930efe03ac154887b1c5a0abcb6f487b81a24564044806708661284919858f03ce41ea154c0d105525b7c7168235225d001e4148145023e0b5c7149129019208d423891590f26001c03487b510f63b54821803f1eff))) (q (ReplayFast.packedGroup 6 0x3a2474883ff022e163c2f28d808b3f014c00384710f261dfc3c6931109b212fc26186a12ad2137c02680f9091210941e693790362167c3ad8757140a447c36e95452dd61cec48d90c3217a384c85b41c99b6637f46fb8df9258211c420081170bca4ca2017c007011e293ccb8804d253a07240908c23029e06140b48167190e268c01799b923f54b8e05f80cb1d1100be23892e30f1a3a047428799005d4b8e23892f725f2430c0fb90889847001c026808f253a293ccb881c918464b8a977c00725c73cd48fdd2ef08e1308e0478121030e02f40298007009a4a745279971039247eccdc8c2321733cac79793131c79308e0478a4f32e24a74026800718463a247488fb71d0137760fb858e984700c40479971009a03e4003943b05e60bb423893030d3a0b343c6879313e606ec988877f26f20f242cf875b0eae308c516890f223e1cecb75904725c6246e2dc8499094242e448d90cc839337f46ff92c103ee07ac0f88def1bd637740e48dd4a62710cc981530b83ee0052981c03109121df43c884711e563ccc790810f234d447e0ec81dd04ba61d488f9502a3cb04840c38dfd1bfe37548f281f72581293e047805700c2018c98186030d520b3c0c384b50252293a981d29d011e013400386030d52136498184dca60b080410382f2a6071aa434e81e300c6018402b82d7030e053c0b48129189e0eb42808515062e0bcc10081f925824c0c4d1cf2b1e5e10cc4d1530388e24be473c92fb903a3a0297cc793006202fc97192f78f1a1e4c988877f2e424bc624c8488a5df1e4c3bf92caa5cf0c5c38052c1a58236ca971c10b24454b2e74990c50b724342960cd9d1bfa37dc06291e6971b16b45c6449f8946127c5e35283a506266a94ec145011f023c0a65237a46e031c0678df6a46f372c0658fb0a45728248ea4a399472395c05f8dca9b4b369491b922aa50b464c7305237819603146cd522b9ba602fc7304da5818e033c0608da4831f42241cb90a8811f023c0c7400d87ee0032047c06100ae180c0478a40831f063c0a65223a18631ac85b52039d2637fc06080690912054421280a508b612b28fbcfb11f72479e200858ea32705747ed4b0ba32602f458592271f4e3eac075858f05f2568a855d08f072e42aa8c9d709096661fc0a14b0b9616054474083971d09447e22d8e0e9a4f03ac2008d269f033e048058ffb1f963ede08580eb03ee10043ba4f818066044c94680fb335e397c3c981f7258a10047bfc1511dad0a1e0198e591cc239a408a898503ee1004a1c418f831e3dfc14381231d1d3dfe0c78007009a3dfcc9382d7015d0a1e02682869eff66e41434f69aaea2902794cc6f251934467978f2b1e623c9c7948d11085e3c9627696d69d1f00fc0698064850f01c41434e6d81823b5a6f6d4d529a63a22699c5d331d50a1e17982ed0d520b3426e81bb25d60f246998a40831f0134ab4818f0e020c5c18c82869aef37b4585814f02865c2405e8d769bdb3ccc7968db31e0204342018031018e37b2721d1e72d863e42712cecf12fa3892709c4031b1d35de0898d7702a203ec0278e911cda068c3c94ded83e24bca6c4c1511c85063e26c86a90c06063a444cf2f1e5636cc21988889aef2c2c0a88e911d163da46ce4603a23e0bb20c7c04d031e0a1a2cdc66f29ce1d143a38a2d0aea09e4b758902850f136435484df029a0bc430180710b35063e143818f0299355694680772a49063e084805f09b21aa4026800705ae063c1788a412e8610947dd90cb1e6a435486280af080626143c89596850f01341434d119e6238f42318f289617044c07d922b1615201e07d88070f25325e72b815f1f6d31be0aa8e8e91133cb47958d771c7a22247944b0b830228e606380c11b39268e7988db31c7a268c79446ed9e425eac792428789b21aa426f814d05e201c4143859b0c07007402994ef25d629022cdc4c300ca281404a81b107990a1e0a684df00be35543ad404d800e01342cd822d1616053414386f90de6144c376946905e60bb410286a90be2180c4968065017a0354307cf351bfe45640348e928c07014c6888a71057d0a1e585814d09b2137cab4860f0d520f2c30182ed27aa0a1c37a8a3901c229c4ab64b0b812e024c30786f90a2651a417982ed040a1aa430ec0652a961372307c4d909be1aa4261861c8b370134003860f0dea082c37c84df0b365614cb884d909be1aa416b8e931e6a26143c9877f028a0bc46ff8e67131b1094244459b809a183c18c86f909be1bd436e800705ae263415c804d0c1e1be426f859b09b126368658fbb1e6a046c4c280af0f2e00fc41c898d1b020364862496b86b663123e6d20322f215d233fc79505f6665233ed4e70cde28b2307c2f305da1aa416684dd0b3a4b2a1bbc67f0bf219f2026c377097e0134ba5860e86ef013410599c6815f3a4c7dd8f350182022e0a8928c809b0bb417986a91efd001e14d8007015e082c1bb86ef0df2022c0268147050d1a7e26d8017106e47da143c4d909be1aa426184c505e2521cb7385f1012e4aac326862130662fe2026c08b028e620c0578377000e1be426c83190116137cac284c30d521bbc105804d05360a1c30ed6e705e117ee6c48a06850f137c26c86a9079617c43358a710f9a11f4071958705264884178408b815e001c1bb86f92b761bbc18c804d0116) (q (ReplayFast.packedGroup 6 0x3e0c49f8f629b47044c07d87930efe3a9cb4e90ef31be446a143cddb1dfe032c72740058eb6144c4448d79000a461c1438db5149f046407d87930efe293c04080691daa3afc0fb8c06949f38a47098e18850f3bdc6e991f5050d001652780051b4604346d38f3f1e761004abd85df0029369e64783f9002a07dc1ce8f4c991f0e747a24005822603ec3c9877f191e0204044969d000a01a42508ec50eea07dc74c4d79807e35e2527d21708fe11c452787930efe5a747f48ddd1f81222605e8da5007e0192249c8890246124c10586f90645124e01785471112375424984d5000e0b5c0a48001a18a3cd47dd811301f61e4c404877f1bfe435485a840108620004b984889892600bc4448547055237d26aad7090131266e0f48f96911350ec249802f09aa14ec2a380070c2a48dc4cd8da7022656fc4698dff21aa431484888892169234e91b899b1b4e0b5c6aa88d29b57050c0a7928c91a748dc07388d29b4f3cac7998db31e4224fc79348d38eb6144c4698d1d83c6411c53ac04100c9234e16b811301f61e4c3bf878f11a6167c24487bf0942430c1fe90ae91a737bc6fb88d31be5266e91b8fb11f5a485c7d38eeb244e36ac6e54615829200ba249d3050582266c24986f92f5d124e017854713363754982992705825ea453a84931b8a369c01785471baa334426a84cf1c3a0ba42d38f4f1f063d8c6968f10892700bc2a38dd5017a135416b8033022603ec3c9878f092618546d3802f09aa133c2a38f2e8c2b185435185a105e248846cb8d911a3a42de2008d409e5f38743c693111baa0ae412e82e90b4e3cbc7f5c15112f93cbe7638eb31dca34b473b4493817a369c01785471baa323426a84cf0926387617896030d55124e1748e1d1c6e38ac6f481f1092529d601785471336375498299270582376c53a8da78de25eba53ac02f0a8e375467884d5099e52bc17485a720163f647f58d2d1f29266e9829927058202f4bd482b904ba00bc26a853b0a8e0b5ca1d95bf13360aa453a8f4f1dfe0e747a04a759b4e044c07d878d262229d4753ce15073a38326d3cfcb1bb63fec7358115165b29f407d499b84ba2cb44cd8e4f022603ec3c6878f26223a9c53acda71efe29d2753ce0d1c56387471b81f711a5393e90b900b1f96376c7f58ffb03ee36ae08a8014965b09743ab8b2d08fe04346d18dab1b12448c39f97e09b5736ac79e8db5873a3d1a6d5c7851c7e39144448e4e9b4736d41ce8db6965b09745968da31b4e36ac0a88ed51d3a3afc709c1f724e136ae08980fb0f1a4c444be8e9d073a3aa26d3c11301f61e4c3bf8a7d251a053c0a180672e623a641ce8ea69b47323c703839d1c21323e94681511b563edc6cf4b2da42e0a1c527847114fa3fe46ee8fc494fb1e343c993110efe4bc4a814a4f9bb237340fb927893373bfc7a08f831ec63ddc6e2893f823222260fb83fd0029201e6d881f11b8511fe77b92171dda36bc77e8ef3021e4c2a121c47f30e9072617e85b6809b281c52c8a2914a224fc511402f809a00bc003880704864a0c4cd8ce914fa0724ab48a4e8393047c0718c871926061c25989f7039205a40b395b92eda0afa121c807009a00bca33888909b2137c59686a90986180c17882ed023e090a527c6fb288924966d38d8f1b45090e121981b0799090e935824302ce323c49a9565079922264038121000e22244928a4f1bfe384c403818701aa4bba709c007111224945278dff1e6a201c0b291fa949f05144034925924a22244038121009a00bca3380e1057e49ac643821b149e05940b48167025a1234ab38c8f003e24d4ab283cd09ba38cc12d84bf263a25d2527c0970492293a492c807005e06cc982814504a122264038121009a00bca33969f000e1d6c3ab8dd5124a1ba417682f30d5206cc26e8e13303620dc1e69875003e362c0329047017a035444492c09c27048407082bf141649ac121866f00825a1cc314807809a00bca33814d012e024c59684b5100d2cb604b89a3a69a1362403c9a3005e05340498097009a519c4928807149e092474781231be9201e017804d000e0b5c0d98603260a2cb47dd90c5203e42ec79a90d50226033c40349a3805e05340498097009a519c00382d7124a268c5278249015d37d60038d2f9f76428c611c39d2121293e17882f30d52048c30e49a385ae4c1405749258126025cb4f875b1baa144c17682f30d5206cc30e40f78eae1d6c367987e811f36cc6fc8d8f1be900be07b808f005e0354940816523d903de0478121005e035407b491b9236463c1fb9176923710041f99180911342e43c1d2e3006211c43c9859f2606109441b87832112045491147838942163a2cfce8923ce3a42017d29d011e293ccb8802f000e07243c180e3000e12d425984250b3e3a4c79a996f09111e0e0718007096a12cc6ff859fa83655a49408757023e47b4643913c8393038c16b8121096a12cc0c38065084a506c22d814f00820724a808e3d1d2639e46ea92fa839336cc6ff8deb1baa20746f7402f811e293ccb8929d009a001c01784d90d5212fc17682f103921e0c00384710f261dfc2cf92ca8f074b8c7968f2b1e5e38f444483ff086616e46c9878308b65eea2cfc00725c6047c02684710f1a1e4c3cb93110efe20e448d84890b3e061c0a7816725ee5c844be8d2f1a562494854491b9d16) (ReplayFast.packedGroup 6 0x50c0a789bb15063dd478488351e352a0e9878d8093773dec78e8f0b106b3d9c4dd471f8002047401785470eb61bd417485450d52136c96c82070eae09f41d785091b4a097438f8dbd0f0b3d1c7248f7115063c2238fc25d000204340178545023a081c2a387570eb61bd435484db04fa0ba436e871f106e1e041ff8d811d2a20d401887bf1ae91e060868dbf1d62392a38fc25d000204340178545023a081c2a387570eb61bd435484db04fa0ba416682cb0dd6519c1e485a3058218640298c4f02521c7c9168d89123239043c28db68e3f19bc08682991c261cfc36f83ff0f011b7e7a48f7902aa2462284cda50e3e48947738daf1dde38e477c8efd046e01a40f896f32a410ebe0178545023a081c2a387570eb61bd400086a909b609f496c8da505d20b3416582cf0a760b5c28482b903b2519c1e683af004a36aa284c02f0a8a047410385470eae1d6c37a80010d52136c13e92d91b4a0ba436e82d704ba142441b98751cc60ebc08980fb0f1a4c4436f8b8d1bea3b546318e28971b1e5c41c8d81171a378c0f290748dbf044c07d878d262200cc36f88270b1e17744778feb1da9209e3cb88390f26360448e8ecb14fa3882284c02f0a8e1d5c337825d0a8a0474103875b0dea000435484db04fa4b646d282e9059a0b2c16186eb0dba14ec29682d70b1a519c1e485a3058218640298c4f00ce04a46f48e13245a398c3a685ab0a96209c08980fb0f1a1e5c98888391c32013c7128e1d0a1213849f9845b014e3b540f88e709c4b1e5c41c8d811bc607c48a58919225d378e6f18a7d1ce5386608980fb0f1a4c4470c858f1c3a100c8948393228d38768a18ecf02ae389270cc58f09422e645e9928d23c22f82413cda50dba489408580fb0f26209c70c8e1d1c863fd270ece1d03e2376453e8e689c3b371c53e8e529c33179c90e4e138cde0a64b75873f32a937a612e8da505ae61d473183af0dbe013c6f48df5230a363c8ba4df583e207ac8064de9822603ec3cb8839251a36045c681511db52e360f881eb201d1b7e08980fb0f2e20e43c693110f2600cc36f858f11de3fac76a8c6b1d911b7e3da8d81123a41a4b5c903a875f48947c2810b19c109f6353870f324e4934a338245049a19bcb7e862a823b0ebc017854505da1aa4a9f800109b61a9c34e86a305e656fc98280e1029614ec2a382d732e20afca34824b04ba20dc13e86ff2a5e4ff448d8e631c2637c436f8de91b8a3df47bb8e511e823db47c18f1f006204745c64df18d4e1a8c01f827718c265026f4cde90dbe33826f4c115022e440a36fcda70dbe08826d3c0cb017e3b5a13ec75b0eae1c04337827d08b133860199592875f00bc2a292d9000237c498282ed05e61a7435486ff09b654bc67083af1bd2369c7a043af8d4e1a8c01f80d72f5201dc15f824b189e0ebc13b4de99be200046f482ed0d3a1bfc35484db05e654bc6fa8ce09c27398c2eb908103d2442a6fac2d711061a7437f952f1f0133868008fcb19c2402a6f8c001005e15142a3875b0eae1c3c367870105da56fc17986a70d52136c2ce827d260220dca404de9ae860bca5dfd5f901e2067c5df4ddd99ae3bac7dc9707240e47da6edceeb1f2e3ee40f591f69b6b01dc0b88142999f34cc1104c8b84da2bb2585c24b308d183e0678e6c8a0f477c8eb4001805e1514000943d096a01842838323005e151c2838dd50002151425a80d9017a4b642679651000e1bc430749db82a238f249fc9db1b95183e69e8d390c1e5c1c4684507805e151400084b5000e54fc96c80d90a0e594449f84711e6924fe3c6879326221dfc9018fba8a0f50ec2a284b501b202f403084ad08b64b64a9f943d2ca2135429d854705ae1d6c3ab82a90dba1ba4adf8c8b0a0e24fc7754507806211c4585878d0f264c446678e57021a3a4474085071d0d333eb909503029e09741c24c8b9b9637bc1ce8df0800300bc0a3800089270fe41e040059e56430c8578e132111000601784d50a8e001c16b8493286e00146ea954d19160004003802f09aa124ca1b80052a9a151c6ea8c8b1e6a0b5c7dd811301f61e3c0198093199e36d486a90c5216e41426dac12313ed333e7dd80cf2189175e2f285df0bae3152645c4930c2a4c1401784d5286e0014aa685471baa048c11684cf06461bc46bc88891582322c6e28cd11b6a333cb834db59eee3e0c7b18f110b2255ea645d305024635e41918dd5045a0b5c08980fb0f261dfc6da8ca105ae044c07d87930efe1bc46ea822d193a323464597069b6b0b5c08980fb0f261dfc98281231af250dcaa68dd5045a36d4650ce2b19423b5a6dac11301f61e4c3bf878f006637541168db51c6e5a748b74db588021dbc0d185df1bd255ec81b4da39dfe3e547d284651fb1001601784d5092650dc1168547000e0b5c17682f30d3a06cc00282a90bee4bf46d181491e6a11c43c9877f218a37fcb4e909531be421a6d1c22d049235e4444916d1582369c7538da323ea3b5a6d3c39d1e9d368e08c80fb0f261dfc7538c9dad3a02040348ec6958339ac6ed80691581234e33e8f56800b001c0028d2f000a56fca1d802f09aa14ec2a380070292234a49fcf21050f0e74791400589260bcc0d9802f09aa08b42a382d70492001464e828722ca43fc7fd918f1eee38ac08c888303ee0ff4b3d4287850e220c6d18f411b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43408e427b9dd609ec238459b9bda376c2cd94d10bae36cc7938f13021a3ccc0f580148baf11c408987930f2e20e46c08e8b219241346fc81eb0f7d166e85e8f2b2186412c20181eb0b1d143e000827d050749fc26d427d800e005c16b80af002e185407383bb010e00bc26980010a8e1d6c3ab86cf0e1e1aac13e82830dea04946ad42838d9e60fc9738319190e61d4731427d8776021c01784d30a8e1d5c387875b0d9e1aac1668615002e00042a2853b000e0a0c147827d0dea0bccb7382050b3a0eb4284d7690be109f600b8007005e151c29d800109a618541dd80870eae1c3c13e875a875f5c240a142838eae1d6c39e82830dea0bcc102859d03ad0a0e1dd80870e1e09f636786ab059e509436e8ded05ae60fc97383192e0e35dc6ee427b9b9629f472b411d9506431c48f8e8a8117274475d81511fbd005e0178147002d00a66468aed1961005e08e8207000200bc2a2853b002e00a401f80d72f520afc564827b04fe5e0ca5a808b00ee281426d92d9040e035c15f828304f6075c41b97490776021cbd49783007e01dc502827f05ae09f417483af0d2e5bf4bc843af8df61aac6788cd11b2e246c44181130a1109f6bc1803f00ee281417895f92ffe1a748ca874709fa122c68b850f1a66466a045c27b007e151429d83af049a279c6f884da805300bc2a292d9002e04741038001005e151429d8547011600a413e82b9057e521c02996a105e24f542fb8b0b035a1b4449d869f0d42150c48888d284fb00a40458615002e0474000802f0a8a14ec2a382d704ba166c13e84db0d361a942a1929105e22c2c33e427d89a6483c35586ef04f9166e6788c8d19a2044c6588b2d1b2100a630a8017023a081c000802f0a76166c01484db0d421a6c35284c3097e150c37d85d705720afc0db81ad00a6281441a812903b6199c33684410aea333c8bd45d7a522539c337807d2f225f42284c5d719c100a6284802f0a8a166c15c81b7079a00a4012822d294a185408e808b1b4a005c10380010a760b5c19186dd0df62b0436798590286053c2ef8f7d1eee1a8e0868a828bbf3694946450984ba0eec043802f09a6185408e859b0116005c10380010a8a14ec16b85df0a121aac16b825d0a120eec04397d1045a06dc1e696fd004a00a4bc882810cde19aca5a86db028613840a78ac31b8a2bb472845df8dba12c437d86cf0da2398c923850f2cce19c42468629338615da2cdc08b05e114266688c8d1962364453e8984814f168cb7e408b8c2a005c08e8207000200bc2a2853b0a8e1a8c34e86a70d520b3c16582cd05d2136c045827d014e0ae415f81d90026014c56481d684fb081cbe883230bee015456440a785d21a8c1038319014e004cbff8de504363c640eb40a78dba1a8c34e86a7059e0b2c05382c1192a014c13e83eb075a19c47ae427d8d521a7427e850f18c2599a0ebc83708b1029ea73867d0286166401283cc8117369410386fb2fa20c8c11680132ffe519c08496f5294a2b043158837079a13f448180250b36345c0a185731dc6053c71a92db10c9005e08e8207000200bc2a285470eb61d5c375870f04fa005c28492d9011600fcbd4807710f5022e017827d075e047428485470eae1c3c3ad86eb0002005c25f84d309861bd4103853b0116029c0eb82b9057e576c0d68053300a1104502883502521cf4336873b1b121f1c1c98f451e9639046db97051e8d075e25f84c509861a943ab870f0eb61b74c45866f0f02075c14c89350e9a36249198835025215d448c845b1e8a39046db8f47086254020ebc66f021a3694387873f070601f40a1979100ce1b7c0eb8f471ee224620ebcd81150620c40a8877b1c8a5cc46cc40a79b4a48946d78ef71c723be477e8ef300d204442189731002a1df42ef8800811700bc13e83af1b4a047428485470eae1c3c3ad86eb0002005c25f84d309861bd436e820705ae029c15c82bf2bb608b40d680530882281441a80670e76075c08980fb0f261dfc04088ef011624920ebcda5244a1c7c2c740a7805e09f41d78da5023a14242a387570e1e1d6c3758001002e131425f84d309861a9437a86dd040e151429d82d704ba622c3378785022603ec3c68797262220e44038043106a4e742208d9303ae48b4919845b01ee019c05389bb1b023aa44138eb493773adc755882782a62462403c2d7022603ec3c693110f0219bc12e870f30ea398c14c873f070601f40a18a2d2f22019c327858d100e209c75f8ecf2c6a3b22413cfeb014e387c2318e26900f044c07d879710721e4c3bf8033104e3604946804f02a22494b988ec08f0b1e0412e8da5097e131426182d7244a042c07d878d0f264c443bf87850882364c403923308b654ec73048358d4a092c0d68cfe900f11046c9923308b6019c0538d9b2e6239723c2c10b0cde0b5cc3a8e630532338439f871e8f031864111821b2d911c7e7ff81eb1b923e8472a450984fa0bc21d7d74305e109f608e802f0a8e1d6c37a86eb0eae081c00085450a761aa416782cb05d2136c13e83af2f5235fc8ca80130e990ebe0178547023a00042a282070eae1d6c37a86a909b609f496c82e9059a0b2c16786dd0a7636941d78509021a20d412e871f100e1e1408687811b022a0c418814f0ef6050c03381510102390411b8e3a906b0b5c15c81d9045a519c1e68837004a) (q (ReplayFast.packedGroup 6 0x144c06e811d0de61bdc01786e90a1a1b7402284dd0b4e1aa49ce804b1f8a3bb47e08fc325b209ee08580eb0629012e087804b04f63b9c7c88f8f01d64b6418ac4252b4109ee13d8efd1dd23bd42c882fb0b5a2e4a13dc10f05ba11c43c9879510121f9c18a8fa31f3a164446b404b9de63fa47c68f9b1fc20b7417d85ad16410116b7595431fda3bdc7e28ff91f223e7c1fb84710b1e0b7417d95490f29005e3a785130dd21bdc28686f30dba1c3c0038017099e13542848045029211fc0f183171af2012c238827b03e239bc2c98dde84f73a842c98e0a8097012c0f781f704f6379c73a80fb0b27054497b447f819e3c1c23f85d707f2033c086859288ff033c783811908fe0fe42c9c0150b1e1dc40288dc31b62201440585910bce0f0446b85ab07520fb46dd447f8b4e1514296847f094210045f0859317b1175e79d91e721d911fe067858f191d01162d38545029201142eb8fc903e23e22022c497242e11fc02286a30d4911fe24b92170b1e11fa36fc15502a605446d0873f1b511a966e38f8d01960052351c0cb094637646e7859117b11a5e2518b2e8c2b18542e7834b188918561a58c3c8baf07bc0fb8f928a135a2c10098e32e89047602081fb00c9005e3a785130dd21bdc28686f30dba005c6bc81e3040207ec08e86150bae35fc28445d787f210041f98f612dd63daa284c5d70d2e142416c83971e85175e08680cf0bae1a5e79b83931e7118567768eef1afe0e3c778411d9af207ec10081e3000e042c30a80cf023a35fc34b83f908020fcc35190352dd640f2351cd1502a65c4a34bc0cf0b1d0476067803301ae03ec08e87928c2b1a7c30a86970d4652dc6e34697821603ec3ca87e70d2e1a8e065858e8d2f373418a8dc88c2b601434b86148d3f125c90b840107e65bac7f8469792ae187616d82dd1f1518562c78305800e128c5a58b2f25d6025c5a498a90b9e3f5a00bc5130dd21bdc3798017060a053218bc3171e7e07c4781431783de07dc78743058dba5d0c28381e303f60c5c30e830508020ef47874305821a0c1430a850905b2553c72087ab305d18764338eed05b23b9a18bc3170c3a10047a6839d1e7d187618b810d060a175c30ad1231e7e3c0c0c081a30f55175e284954f0fca0c541ce8f168a130e747824317860a3bb477e8ee71dd2043c20081a30fca0c52182c0c5019e38e200bc5130dd21bdc3798017062e053213dc1ef03ee0c1413d8e74862f5d0c18b850703c6163c20083bd204a0b6c8164507ae86037407c870f324e49340328245049a025cacc866f126a18ac30e838306fe130403e4317818a5b8c06782db1cb5005e37b874f0a26143437980170299023e0a98e96802f042c07d87930066001c06e8017011e047614d892f16a22cec032863103c607ec962891d300a10045a586530d92216a047c007005e163c2508401165e3f5c04b98a8805f078c53a8506802f001c06280cf0946396cc548097165d001e08e802f062e051c047811d002e0004017853b000e0b5c30a923721963eec79a90c507fe03acb60928d09c213a4275814f21a642ec2428574811f00bc08e859b011e0c5e2a29238811f00bc0a3802f0a8e1d6c36786dd0e1e047401f8017000214ec00385d7246e1a5c0a780770a120c5c37a8bbf1406050c4f082cb2396622c9e194250e7e225c82f95db08b6130c6ed980507da023c34f81551e611a7e23881130f1a1e4c3cb8799102220e434f90bd218213a46ca469fa9a23604252843121611a5e00b8007005e000408e870f0d9e175c91b86dd0a760b5c34b8509062e1bd45df86a302e605c4abf8e630d3d1a8e03b82d70dba1a5c0a191cb3116576c34fd28d1bb5142603b86cf007e50ec17695bf05e61c0435482cd189e46540a1820509b60eb41e498630a111a5e7968f2b0d463baa2ebc03f0a8a034ca7085d70bbf0c6418b80648baf0bb417981250d5206cca7284da8b37151c3ab411d805e051c08e408f91de023a287c8010ef9134e02392e325810a0e7dd81511d2509ee0a885b6823b09ec0178545023a12b422d8017000e0b5cb288fbb1e6a3a4c6ff898502a21e34988972084f700bc00084d309b6150c26194830a8a0474256845b002e14ec2a380070eb61b7414186f5029228e413d850f02a231bc0a9873f1d09143e2878f2d1b663c9c71e810d2e421e2441993248a1f00cc23881130f1a1e4c3c793110b3648cc09981290a1d166e2cd8e8b1d0e3a4473c83fb1a81166eb908df91be637ac6fe81eb2d59143e3c9877f0f1a4c442cd8143045a019c05280811b390a0e000828309a700bc08e8545096a02f4029965b2a86134c256845b002e000429d8547000e1d5c3ad870f0d9e1aaca1282cf059a318413d827d0a1e5c1c37a82510bae050c033859b127e177c23889da8bbf1e4c3bf808102a245ac741459b9232166c79197350f11175e3ab875b0d9e12b433684b500c203dc2b896d12dd656b22cdc1431232019c0528e828a1f12d402984ad18c20b34336806105e660fc2ce8e67106e075c3d6873f2b5909f6367856b32a909ee6e58eeb1cae11c403495370f1a47cc9888fab02ba5c8208ec007002e0b5c057802f000209f426d854309861aa4a418007002e37b42a382d70eb61b7428786f505e205242cd92332bb648d40338e7d04ba1cfc08e8f2b1e523ec208ec27b18de) (ReplayFast.packedGroup 6 0xaac1528aec802b0ac401b810d0b1e005425a84ad01b2116c0548081074238fa054c10d0ee61e2436f83a1054a02a46cf40158b1e043423f801507423cf223fc3a11c0e19d470542b18562043421584b5095a036422d808107423a62215c3a121d619d487642b18742380a14fc02f043a068c14380170dee1bcc913829f0562485c90983fd095a54642398dd91cd2116c80380692a6e3bf2158c6f30dee00bc10e81a3050e005c913829f0562489c2c7842b087f043c776442b8b1e005477b84b5095a036422d80811c710c5e01b87730efa10d4b81800927bd0ac66ec92791b5d0a7e6e78fe91f82043c33a8fe3096a12b406c845b1cba01a4040921308e63f9cbf580a524ae1e1a040c06900621dcc23f877d053e0202143c0bd019a034406180c91b36373c6e984b50966109422d847b08ee375c7928dd0834700bc5da821d005e005c37b86f3000e0ac41438f21210e423c085847107fa1e4c2c781a302f24042143c017005e0ac410e86f70de6001c0228317050e163c1ce843f07fa425218bceeb1f5a49c47dc404582f2011210ec02f04390c5690e83f31fe10ac605e84b5246d06fe6a681bf0b161aaa0d5d4e11bd905e60f19639208d01160f781f7203900be00b85130dee1bcc3878179005e01140d5810d05623cf47908f3f19763cecb2880df019a07d426e84b5084a025c22691c91e050ac600383a10e1e3cac7998f271972594406f84dd096a4bac04b91c91e0216445a482d91e4506ae08581ab05620334182965101be12d404b84250e1e137407c91c9062a0c5c0fa81ed20490c5e0668939062e43d4b9791ff220d0c5e0669270862b0e7c86c4305a1d643f41fe880285631c3c8439089211e347c23883fd2ca2037c3c984dd096a202421280970786472421541ab874206acb28820c8357042c38784dd01f2083406f84b50966109404b8449239206ac68e843f073a404c2269094835719b406f870f01820e5c1ce90931d0605c40c4ca8d2db501160bc80170dee1bcc91380451f4e3bb47e482b1242101160178179002e1bdc37981ab008a47bc7754045831201120d5d6510b250626913870f09ba03e415881ab062a037c0c441ab800e06ac06f84b5012e18741558a7e831312d404b91c8808b1c3c7d88fb923d2335c7d684b52ca211c41fe8425012e13743c991c910123e1c2c883c2805f05e400b85130dd21bdc28686f3000e00bc28485e7019e042c022867521da03ac1fc877503c607b482396392049011624b86a2805f141c24b8007244e485c0228189005e03442a28304808b3bac33a8efc805f13742618497242e489c0858045005e0644220818901a2128c7d68faf01d656820c4c497243a19d48fb4045821613749138497008a01c4020861d140a03ec0c487930f6a0c5c7c38fb91f5a16440d34179802e1d3c28986e90dee1434379870f0776550c043954702f21a7c8448fc51e7a4bd408684712e5e1e3c8d087a70e7e06040a990e28d3f14242f3869f0d47033c075972f090e46840a9873f21091a5e2f3810b0a12033c34b869f8cea415a34bd0111a4e423a2f3cf210cea3cfa284cfa70cea3f220bcd54302f2142410685939f9e3ec2284c1952a8600bc283c507087e19d41434507887e033c7db402f800e489c0178097062e3bac182cfa923ee0b6c34b402fac6206fc34f92eb29c200ba0bcd54302f206ac106c39d074242620d5cfb1244e3bdc7fc8f9105ba56a43c982b105561ed40d5954e82f30eec043870f00e203c40bc80cf060a083421f4305860a10feae7839d21410c16067867508020a1c0f7858e82f3550c0228041033200b41d6987502f2489c18283178cea573a182ceeb05ba0c148fb420d8cea10040fb858f1e0105e67c386751f250116913820d0d3e3a3c017d4d31bb619d490e40178dd21bcc0038017005e0c5c02281790de61ba418b86f7043a10fc5da92d8887f3cf487e90eb204630dc70341798de61ba4289874f062e1bdc28680dd023a10fc2d381792ca23cf486d90fd21d6408c16f859282f3037408e84dd0d5201c4283805702f110fec0295432dd63cf486d90fd21e2414c81182df0b5a11941a68b5e862f1c3cba183170a12133c0a64317ae86087626a814c808b00bc00b85130de61b74022854509aa4b640a4843f062e07ec6bc88890bce3dd48948e29046e087218bc119062e179e0f7839d1e8e38446039118887f046421f45d78042050a18bd1291c5208dc0f7912920e20b6418b444d806a16441fe9658808b01140a6443f9e123784819904301d6031c1fe81f70ee9087616e8a4e808b144c37486f301ba0474038850700ae011426e86a902f328140ce821d04460ae2022c6f301ba001c2eb86e90a26141c02b80f90e1e03c408e9805005e005c28684d12a865bac02297472b3a5bf4122824d056618ac39e866d0e76179c0bc8c712086410481c900d0b5a294a022c097087e113415c866f0089179e06e870f2e8e5bf4122824d056618ac336873b2cf20e747a3905b2eca0b7440e45d7a5d65664520402f802e1ba437b86f30e1e001c0178545099e135496c85090b4e3bdc7e28ff91f223f8c16e85938b222d2223fc8c72622540a18bc2fb2cd500be0038017005e053218ad2170b1d012e41b83ad297100be28986f30e1e0374ba1811d300a00ba022c70f0d566284cad862a805f))) (q (ReplayFast.packedGroup 6 0xf763df863118a22b5c5698acf07ba2b42269c4d318a2209c31887a889a71ee435a8af116022bec9e08aee830b00240b4818488530d3453b43b5b1aa23cc32c83b5054a21ea0dfc1bf2e1605da1e1c5b71e8d0ed639e8b87171e10a45b8424fa60638f2123c24f048d0616004885b0dd206140b396d4857b185cc18418590b61ba428686f30e1e001c0c2866730ea0af41f483b507850616004885b10ca1ba4833850d0de6220c0a28167030900162698004830b04ac3a686210c22618c1f7818509661c3c2818007112e14ec2a284cf09aa16840df88031061225e3a698630a06001cab28165025a200c4448a79158a1efc79582db2111220e42d800910ca1ba444148899e8e447489491271d5238441fb8f0c9107059c3a686110c42051412b487b86060d748424867854a23ca432c85b0dd2618c004818505720afc100816710c91bb626886ec90cb1d340a2801290b71d6c42b84bf0dae5b642a39379283620dc26e4857a8520022054ce11225240a488c9125213203240544835a03a428416c908e90672d5c2ed8b54877b19d41de483184a61e143df8a7921b6443c1ca90989053635469188f3104f0a94448419d833a201e0168a05077120160c78803b1aa348c47982a5067a60323f3c6f30a2909861478ccf11e6620c1304795b1061e520c7d60d031e0e841cc90e28f0b1f9c3c28f4705ba40a2400d0fd20860b747ba47e78f0a0b6c16c8f08877b0ef481647e59e56422416e90168f8f18c4b0487ac8f8b31746328c568f2b635402e88f30f2a2242227c54508ae113c04a84b28f7f2ce45af8b4707ba2d0a3dccaf915fe2c441ee8b028f2b0174479849f17ca1e54cec47ad8d6a67023d4cbb1174e2e841ee8bac8f2b0174479975b0232469c3d44785a0463cf416f90da8a1f008c2874031806600dc0188db88f0301741ab88f28d4b07f46c546a38d4a1a8a2eac5d50bba45d41f891628ee7054c0a88eb4802b01dc8ca8481044e3fba004c01500120f4c0a6443f821610fa3b8d63b0b311cf66988a868e6b42ac1cc83a121c91c7e2fb958d00c64d82376c3c3079902a621a80a88dbf0eec04396fd27f102e663b948a80f3035c6bc82b3016602e4012807907da65da022c08100891a9606692368d4748dc06880c91ba51a7e01297f28d2f0e8415591868c3b151c0a645e7866a1aaa280c5010b123fe22f1d66f044116262c48a5f0ba629722eec3f30f8917562ee85e30baa31522cfc5a10b4e0ac448145998b32438c17d90628b330be417e90528a1328bc2848a4a8b275a3c2b896788b13176ccc74535afe2413ca1a450f804e050a284c52f14b1141e26284c131d1140602e88f314a20884517889d146d128e0f981e71e2911fe0f981e71f310f0e2c4934a802b0054004875b2d3e151c26e941b0785021606680cf21120e7404240b7a33a1452037c0d300de02dca7f442b8d2e0c1479e420d841a436c1cf908888330a944fd43c3ab96290218acfb11f9e3f12154c66d0922123420c83ec853f118c8784287819a37b2119d57f035719bc9e6404794f22a0200ac0150012011a00bc0171bd9068e1108a430d7e08844af8a50808f506c3ad402f94f22b1200ac0092ee20eec04384d10012011caba89df00c2068c00a84d5000e1d6cb3a802f035508761558a0683571d6c00393fb0dae550c92e88370a021cfc14d83a107321a5c871404789aa002402341a389a2135400481ab034601842fb93790551068e1dd80870e1e5d1c2cc81a3196906aea709543002a134426a800903560374aba821d001255d436b80bd00be018426a80070eb659d469291b326f213c4b1e93eb03be411c376859f02a2482210ec6d70e7e140441b93790eb506ae26a8047808e1d6a0d1c7350cce19b439d90152af1005600480150eb65a7c26a953900c200be9bc85f6802b00243ad969f29c2550c00a829b09a2135400380472cea489c0174047ad3e2902017c3bb010e0184aba89df005e20dc9fd925c805f55d436b805f002e140439f802f1dee39848c99208805f19d418a401781a220a200ac009000e005caa181e30776021c387875b002a5a7c017952f0bee17d47c385990cce07bc65a96751f4d00be0238fb91bb658c49034017802e135400495430eb61c5400a8eeb1f6a3ec4238858f09421e5c3fb8534802b1d6cb4f80dd10ae005200bc009002e02f425a875b2d3e538442b8dec802f02f425a8009017a1d6c00a969f035500563ad97432d3e4974ba34009800e1bcc28686f70dd2005c017821d03460a1c0408015084a151400483a104660a7c1fe8e0b05560e6404490e50ef61cfc3d39107075305544e1429fa5d6109414f810d23b50a7e01b8e0b021a11349ef89391bbe0ea41e18e0484674bac2a290ed04660fdc2ee829f21d108ce2c78f3a80130a1c0048fc924223bb2054c3fd0b22143c1194009a5d6109414380a900120ff4ae743c3a45e1102004c037021e24e49ef95e50ede0ea4004877d0f72020c1e18dd91ba21644220922f1b8d02a62128fe90152484c2ee829fa43e115c3268d048153043c8ed8dce802b001c37986f7002e08740d18081005e0a1c00a829e810307d40f681f302f2409200ac6f70de6005405483f907fa10ac25a80d90742382c0408ea088570e8487e42b1ae8a00ac0c88440815310ac25a80d90742380c74c808182a2) (q (ReplayFast.packedGroup 6 0x48b43dc8f56906b05dc51c86cf000a63cc2d1c523029905de0bb80050d9e05cca73814f1472168c04b82b9002e2004c418803ae263cd22d1c177000a05d436785a282ef05dc00286cf02ea1d1c308862129ce15c428986fd007604ac0008803112e328c129417782e628e4367800502ea1d1c30d857129ce1c3c37e8a53099e13540bb86ab2de204ac0008013060236943ec82b911a220d2529ca39029920d676b8e2b00d220d2527d8f30e8e148cab24a39800a1b3c00084cd00c24da2501c0dd012e0b024fdcfcb05f63e92279c5f5040a13ca0d5d2e50355279e0cb81d8882b1054a2749e18822599a4efc70f13d60b04a4792010ae90b861708c2327291dc62ce886e85b31dc479082d91e010026326800909aa114a4edd7d318ee1d1a4e8c64d04ad0a1e3089936802f0a1c00b45a3b2ae1d1a061d0bf0b46030c76849c38186002a4ddd13b1f06442c16d814a92bf0c0cbad48f5873a4412118c5dd225643148bb9045046223d24abc97b139e14bc4d6403b81ba493402b803a927f09fc9334939962a34ba2d1c5a3217d05de0bb96370b4e0ba410193fa924b37fc71b86751c551cd6667873491df015428a48d391a63cd2132c22114a2281c50b82651451234e7c186751eed22768c590d10cea466244bd88321892226cd190d49107161c2c285f11af51f66479805d31aa0ed415287d91c5921ee0df8205194d219606b803a90b73ddc42bc91b0b1d20d67bb91591c551ee607387b913ee1bf215ec66d0d9e086c1499369063613dcb3382bd245e331c8f5483180ca5c342f8801d05aa05da413c5eb00c920068fc8fba8fcf057473247e5898214aa2d1d0f920da3b4408785a284470b546c5822305251efe09b9896849f093c15847b99ab60a2c07347a9a13e05547d447a1872a3ea23c1c78305d91e16209901b100d02a607c80a88f07342c179477185620b7c16d90108e7b091412685be8ce70bb417986a7048d17de0d6802c8bbb28bc24c8a368b470bec005459f8a46134e0a684cd82425c8a0edc02b03b102060c881da808b0114040901103e2423a22ad24718ed0c56b2e8ebc859f1044bc5420d841a0c520c9d55f096612b4a9e80530c9a0944182825708ae064caa383c5037a0b3c5fc443f8e1e0e0437641fb83f6362a214c02303790966309862504b10ef626084cd275e64e21dacbfb09322f621d7c6130c4a095a182c61728a5070630898f0814f2814053419b821a10fa0c2c6b5169d02a6aa384508043529428a40098c9a1152002c007332e001428683d3000a14340c2800902420082053d9d3005901eeb8683ae804303e436b84bf000e061c935875b00c2038c06a969f26f2506c8d998c713be13742fb81c12dfa20dc1e6861107765b64c3a848f0d3e1cfc8d4963d04c22bd42698599169e19ccbea8b1e800b00240a3807b000e002409087e7000a6014b1898750cce161c0c28857030e036c071805320ce1ba43878e0f0b66008422885a70c9e28b4054837f0242061c07180db08a249ac053819b017302e453d834d1665029ec418121030e036c071926b13e6029a010c005001204843f3987510ae383c1f186e90b0e1c3c0c2818701e2001cc0280532a8e066401681330041093e53c833d177a1e8454b40a78242061c06d80d501c602f493591e526063a0a002c009028e0024090818510ae061c06d80d501c6014c03090670dd201ec3f3870f000e029c22880050cda16cc154859f0e7e193c054419bb10627ca05cc34b06922aa2054c4dd01f232045168229067500161f78121030e038c06d80d5017a0184935800709ba13142608575000a02e40ef9047100204840c380e301b6114406a80bd24d617743dc88f2800b11440a1802303720ef48ab800501520e6c18240a7801204840c28857030e035407180610dd201ec3f3870f000e0eec2689247010e1aac9fd819b0cda123c4818411014d066e0c280090242215c93587e70e1e1ba426883bb010e1aac0c38061000e01ec06d80f11b164fec92380d501c6014c833850303360cd40998227026e0a3c01685751fee0f1412787850b32222421487be849f23ccc6a83b53106084443d873c83370484935870f0dd213441dd80870d56061c0308d8b208e4fec07880db01aa038c83382d50336168c21292eb2aca0a4c12743c387861e1467b45a389a20eec04386ab05aa066c37683bd0b461e143088293070a1dc467b83c28c2b2824247424f8242061c06d80d501c602f493586150ce647943c1824e8c2b620c41a861505610f0e754910f02ba0f0a1ded8d500ba0cf41de82b1a026420c16e8f2280f7002409081852e4a01ea0a5cb510fca2cba03dc00902421f9c0c2870f000e01ec26784d5029658dcb5197710dd2061c93586ab00c254c4128407b801204843f381850e1e001c07c87a92ee21ba40c3926b00c2014c07180db04a203c403d82b12e8a240c0c982568fcb08845a293a716751ea607c800902421f9c0c2870f000e5dc43748e0f030e49ac974806100a602f406d82510f5203c403d8c812e8a05e444a80230aea050c05c87e5100300148f8839b11111f962ba92e902421f9c47985dd0242061c05e926b0f730a942c78d1080f70944aa39531032a191c1e4802d00f6095a339c2ab054a299a269c8010fca19cc57b43dd89a60f723d4d2eb2822114415e95312a8d) (ReplayFast.packedGroup 6 0x64ea8d84d28153002c08a80050d9e0024026804b015e1d0c38783370326051c054419388de03e4315864f0956134a08ac009022a149c2b2852327e212b208ac009001601343678005009602bc2ba846f276217b4bde870f0e861be428996b3022a01ec07180ee822b161419b862b0c8a12d407180a8815f4b94c7987470aca148c25684b3050e0f2ca94404b809a1be400486cf000a15c40ba84ad2abe4b943a3886f242a012a049d0ad20a2072479a404d800a00240268093015e12ac2668bb4815f15d497485a281271b3c25a806100024da2026c009000a1b3c37e85130e1e15c40ba84ad0966557c972874700a65c7c30d80f1009a56940948784809b186c62386ab099e0a1a005c00b0df20024002804d01264b64072820913be0afa049c0090d9e1c3c04985270aca148c26e84ad01f20f2c0c94093800a002400586f9009a1b3c38785750cda11cc2378251075e0814049935924b2576c22c409381e228b40a180010c8e10a2026c6cf0ae205d4256955f0e8e21bc326804b8c3e0f2c227400b800a1b3c37e85130012002c02580e52ab6081c15f97092e1a15949ac814280970ebc00286cf00121bf4005870f04a233a402584d1099e149c2ba82cf2a3612d2025d36b0df9002e367857102ea556c0e08746801300240a4870f0d9e012c004800b009a1d0c049814500e21be400280f90e4a03c408a81430002141c2b2889509ba53fc05797f101dd0456367804b000a00240498513028a1be49ac803b310634ba026c0930012002c289814500961be4367800531e61d1c2b285230a521844337971b0e4600ec3df8001100a49ec026409380120524002804b0012002c08a87430a261b3c38780f9012600ec126824526b24712049c6cf00961c3c07c80f1000a002400581150e86051437c80930aca14a444a94ff0ce60cd4b1d80973242093c10640938d9e012c38780f901e20014004800b022a1d0c289814500e21be42ba814301264d6419a93d903fe4e742f58c8683ff123caa9820500ca088c46441158a261be436798f30e8e149c291866f00761374abe82050ee1002e002804b0df200240ba81690d9e1d1c30d94e70ae21c3c289803b057a094c02586f9001215c40ba81690d9e0014a7385130076002c15e81490d9e1d1c30891b50e1e186c078861f29ce01c436e8c8124f60f14437805703fe08143ca8c4f02290af609580011009094eaa395ab099e5f4a005c5130d9e00140ba804b0df205a40cd817329ce053c004803b002e1b3c3a3957d040a0204170800a849f177447982a5050503be9ca80ef1231088e9ca80efa0f60a0a05cc0ef049d0026387804b0786002405486f90d9e001405c8523044635fc6da964701e1088e38786cf0096094c1e18009015202e429184cf0aea000418a80f10bae56aa05cc009029902a619a814d099e56acb2b8c9080130f0c12986cf0e1e051c05c8415015249ec00495870445093e00085d684470cd4367804b0e1e051c07c80f10a26332483387430df21b74b9384cd00c20004b1d953105260456c418047849e011c79190830562412480981ef2b52045433f40b98786051c07c85131992419c129804b0d9e001438780b9235a17a42f5806501aa088c00093590dda320444a85750cfa0af43274223809602e42f585e90d9e1c3c1e1814701f203c43a180010446149c44a813709ba58ec0eb42238786051c833817b04a61b3c002857522f2000407c86cf0e1e0cd4aa383531c662cbc5b8955917c102e6367870f0786051c07c80f10a2633243a18253000a02e49ac9727099a0184000844104462252220c5990ae902e6367804b0e1e0f0c0a380f901e2144c66490670e86094c37c800512f211042ba8599099a018402980b92a51166634f8a2d07da240a05cc00101f21c3c19a81332a8e077c0538ceb1c6602e4c41939716e1110636780f9112a0cd41c243c38a26094c02586f90d9e0014c798747149e148c30886210cde1c8c00285230a4e1374972814d0aca4f0c266926b00c254a4000813703be167412b84410b320f0a220c8f30f0262a4152909284a71b3c00281750e8e094ca36844080173eec73589fb00163e923cac13b05a200b2220c2530d9e012c387800502ea1d1c30d80f125ca539c26784d52b5604ac2209301057250d4a1b970a8883001402586cf02ea1d1c30882530e1e133c09584d50062144c310857125ca05cca738169029e1be407380010a8e20c412b85ed0f2a063a129c169029905dec549394809711040a480050d9e20d4220807102ee28e438780f901e2012c3a18a530286141c000889509ba02be16a99252fb1012e367870f01f203c400286fd0a2620d4975935d088201c40bb8a3931e61d1c4ed88950c221884337971b00963b8401d8253015e1e14168804d81160132057c8d911fa02ba44bc24d243520d62208149000a1b3c0bb844100e228e438780f901e220d452981430002141c44a9369112e1372529c6cf0e1e1bf419a83370d5600049b48057040607f485248358d9e1c3c07c80f1000a05dc22098f30a4e159444a84dd0f7e000441a889780c2567416a4835800200143679366888328e42d184408f733dfc7fd4441800a20d40bb8a390aea05342678441062a35fc6bd44418d9e1c3c07886ab066a1b3c28987430aea36d403e869f0286123c011844107da)))) (q (q (ReplayFast.packedGroup 6 0x200446993b927b201dc3a5866d25860a2cba6904701d20fb429d869e81d3122c30b85250b4203a42ea994481df00140058009282655e4abb957500ba024c9dc93d924fa1d2c1458c772e9a411c92380ee80bb00140049413001655e400280850012504c15483ef012602a42ee805c81d303a40a140ef924a234c48d858f0192032c86240938016001400495670042002c0738005028e000404940e7829a0216005942880bb246c7158f7722ee46347868ed6805f31bc64b4027a67e532a005c009000a4ed4950800b0a8a2ed4ab280e33231002e000800b001200149da9473005e4edc95093c30d9e186c38780f128260fbc0a684cf09aa14ec35583350286019c2568da504b6009c76b8f7722ee118ca9b40278bba0174c6a833d0029002e0048005276a187c0178147275a18448da93b725424f0c25685130c42504c1f7971724d6018412b800b0a1e06e411898a93125002e0048005276a188430882570c3e4eb49db92a1278651cc289861b0d9e504c387833526d2077c18d95470b9a12b47198027010a002c1a69892805f1b3c0048005276a186c38780f128e64a8425685130c421844a0983ef06a64edc36e8503070205c40b38da5236a04b407784cf09aa1aacb85963b05aa16a4009801d0572039c017806503c605dc18086f90fb2216a0bbc2b9095a369402388670d2d03be004800528e6059c0a6402f84ae12b441480ef005e4312077c82907b902be84e90191a5a42ca042cbcb17a22f5c41e8be6804f12b42ee8a2320e60bec87f4015b3963f62004c005001200540139577015e05242c9817329fe121424085652d661c3c93d80f90e3e0514a47992730ea00044008141247e63a428781dd010a411c42b88d2815f002400a802702e653fc0028593090a12042b280d32e36152c38781492a721c94000821b1e321c7cc3a80ae804f00540a4802680fb0b641584027800a002401380ef002a03e403e8097000213cc333870f2aee1c7c20a86450996029e769862a80fb03e40028009004e03bc00a80710e1e029cbf892cf048a5cfc97286670daa3c64294807d0a6a0cd4aa340a780120014a14801500e2029c04c814baf5e24e2053c009004e005403880f90e1e23bc38f95790c8e1b540789803014d03be0ba92e52af1009e00a8149004d02e662782f081270c7449c40278172005400480050e1e55d4abb80f9004e4d7420a8093285254f4aa184490a2a19b463b862b0246025c3a38337058203ba049c0b9004e002497580052aee55d400a809306a6052c2b287bf012e051416080010391052e04987430172009c20a800925d600149ae95772aea00542ba848f26c250a4091809705821e0c0bb40938012009c97580050172140c4ed83bb2852022c0d14027801203e4477957501720054038870f2e3a54e40a280270e821d0c049814b0aca14a409882470356005c0028801032602a4c3a85dd0a2a4fcc862912b02460e7421541ab80e2091444b41938326333c72f85dd231d052e00a80092aea051400292a72a725c7405c870f0296090cc3a98050e7a06aa0a5c009004e1c3c00a807111de55d4a9c87410126000400292a70a9602beba580ae822b20dcb7e848e812703e40788092804f005400495752a7208b40008145000a5c7447780b925ca04540a58565026e0fbc0d78c770e8e19bc013808b0c1e14020d7c00525ca0fbcabb95752b3a07740de8da30c1e009a0a5d8f30d3a31dca13869f079904560a292a700e25664049824902622274045850881730054004800502d202e49ae85150246025c00080b702ed02e6004800502ea4b9447795772aea15a400a80710a9654e495381270002024c91f80af999e26ea049d599035e029a00ac0150a8a045200ac09300125c74002870f2aea00040a580152d3e151c266974b016e03e49ee871f015e0d4c3a080f1017215946da81c98152099205cc70f0e8215d429381c8815f4f7438f880125ca1cd200ac0150e820024abb80932e3a001438780af0aca02e46bf8db5110603c205cc0af0aca002400a87410296024cb8e870f062a045426780b90d5502be004814b2aea167c2ba4027811617748bb918f10b6179451d4015815e002400292e52af2052c00088ef2aee024cb8e854b2e96053429184cf09aa15d434f89bb07da07fc00a80272e8a169c66741ff8116240c2d08588835722740548508815f0024057414b801255dcb8e80050ae205d40b4817325ca55e40a5969f0a8e5d2c05b93dd0356077c130818e829705a4004971d02e6369400281750ad215c400095770126152cba5814b045a02dc0d58804829745b411083110295072637684dc8327333c805413f82a642b2049c137001204ac2ba80af0cda23bcabb9575000a1c3c08a84cf192205049ec82bf01261d042f3409382824b94113919f0116077410f841901250456004814d015f55d426640a99002397c14186750f71002e5008aa3153627bc54e400980160014004953d32c61594367866d0e8e5504223870f01f2550422494f1066e28b2026c0c1018e36b2025cb0d160214bc577400b809a002c00486cf000a1c3c02580af0e86045405485270aca148c26e84ad0966557c07c8e0f0886014c22c813f050a4712054c0a920ce1872054c04b0aea045400286cf00120134057874300161c3c05481930a8a12d432796a11459) (q (ReplayFast.packedGroup 6 0x11eadd80468413082462642978d6a4fba0d7c6b504c903be31f924481cf07d496240af89821362038c07107220e3c7d34071afae0e6c7d5404781ce01c43ab9005226a011c07791970aee44d4c54839f2f8e6262023c757226a011c0578577035e0e4c1cf839d22a24344882837d023752949e740afa26a465c69a8d17015e0e4c1cf839d22a24344882837d294a081c9e792d91af24934659848d106e38ca023d1910236109402391970aee15cc0a7845b252611e4c26918a808f193410f91350e26345c1cf839d291e48348689105294a59941038d792ada4934255804681df03bc1a6930680e3039c0388757025634d42bb913880e30a5c15b944111521374038834b0caa2cbc59d85d116890ade1a698a90563001c55a4297982e30b46298c4b0972153c32a93531156105c14b896517c10a5ea208007315106be0ba9418824f1da4290407189b21aa426284c3029a0bc403885f681cf049c14b80e7182e0adc5db40e7835e0c6407382b100f10c6645482b189b20534354809505da180c18c806481cf14043f58d3509b204a43548243140a0bc40d880e6824f049c14bc5010eae44d2093c7570a02049c5d18bb9176e2c9c5d4807905621ad489c8573052e0d941328bb2852f35ac573948f08b264bc44c4127824e305c5a88c2d18a60b1c1ad8420824f3f6489882970a1e350c68b86b508b6049c55e98b118310a5e14b8b448a1f1fac60c8c2f16a612e435a85fd1721140628085250eae40148cb83930aee05d48a845018a02143c5db45018682305c15bcc2d18a60d6c15b8b8e835f1d5428081af2262149c294c0071765149e3aa82210a4e44e42bb8695029e16dc7a7452785621a5468b845b024e3f620d7c221035e1ab41a0850f17462ee4ce48ba88a4b0ac41a093068a1f0d341a08a91288201e2280c7553156140489c8577029e3f640b98eb30182141eb898f4e8a0362ac11087551a860c4418e90e0852f302c4118c2e824f0ac469a8127052d0ac6b1f8bb8852f34d408d82971d6636d488b84e906b6306214bc14f01820ac414b87a4835f06bc5db44f3989a2ecc1738b8a89bb312c614852f17b9134e3ad902680f301e45cc44d1a2fe466c2d6907e88b364745db445582a6054475c444f810e0ff41f88d84888b4b849b24441807e010c246443fa2fa56c483e44358702626a217c357279510ae31d88da8853198432082132bbe526c97086892745109e95d872288334e2c13b43dd891254244be43c3807e21921d7c12124d50dce337822503f60a62196c63124e6322218ac631107509d613a82810c550baebf1815502a23b7a170c63117e2322216cd31112f90b563d287a70f321deca878104857b35b4c80405d80ba0554cb442b181822332143c0cb20610a16067891e84cb19544ea422387e6088a130c5451909096ebb297e681d30a6c0744093a5aa024a129c6351955093e3198426849b154c2ac424583ca542a121c3412f2505e618a8178820f042c08340858bda0212040c1f90101000e0888002846315b4424422381961f0a106c64d19050826602849917c507fe7d281511cfd0786c60815d02a6395a0dac3730369077e64590ac83bb0d741ab8a1a83930d8c2ec41b59ae20cb20d7c695171d06ae47c90b482f3188c30d8490808b05e402241a3819e121a0ced18d2ac2434a0c9d6f9075a31da0bbd8110b2903be6a48aba815302a48c48e31086245a2074c61f0c524e2446c40e7981e536c61f40dda4c649bc39540af97c62f4c2a78bcc815302a470d842f1c4d02a6219843522c1024eaed81e1059a0baa042c1b52b3101e65d4852f176d01bead9867a808f1044ab28cad08a100ee06c93d88017433c0578dfa8013372c7c38fad1f5234b47dc400180160524005806f01ba000400280092826021493e8079010a0024002803b00de0004b8e8046810b00ec042800b00de55dc5014085800a0024000806f01de00ec00580dd0126504ccc2957900e254e48279599032500ee002800900161b3c9db806f294a00ea037c00500de024cabb808480f301e42228c7680f31154b46406f80de001400492a12a7a002a037c009000a4a8400586cf00de024c03c80a90df2088a03cc00500124a8400586cf00de504c1f780012542008451b4047a82601e43a54021a0de4b7496d40178736442a000c00b000a0024ab38021000261040234001802e000418e4047800a024c49c401780420014004956700166104004800500164a84a9e800b0292002400293b50d9e559c005870f002e187c308947307020084be98723012a025cc4186f90dba49ec28984d10002356c43d8046802f0014469809310020024ab3800b254259e400b814f2e2502de06280d11d250216ba689388043021400280090126000418e9567004224e2049c145001502160058149001200149da861b0d9e1c3c950800b010a03c403885132ace51cc01d861f0c421844a0983ef0002024c37c893881271b3c9c286fd26d210fc96a820300ae32040ce4085800a00240b394728017002c2a280e680bb40240af8e6a8017017404980050012504c005874b25b201e6154827f0572529403c400b800a0024049805d01de0214005941301ce5c7426a957901d202da077c93f2756499a074d63703250176005971d0126021402e80ef0d46002c0028009282655d4abb957909aa) (ReplayFast.packedGroup 6 0x4413a418980220622123c011048d20b60088f528fd7004477047e78022237a3ecc0112fb11f36008899e8e630044bc846bd802228b2355c01125251a9e00898a08d330044a4746818022509213bc01104ed03c600880f08cd70044b83466380224f9231dc0112a8d18ae00895508c4b004444a462380224d8a309c01124d11796008921a8bc3004431545df80221aaa01ec3410079021e87f91031e820ffc04345a186f2587209dc2270275162e5f5855d1469161e9ec808a8b0b155c15e444f8fce113a17ac6ad3236227c42587050ca6174c17a89888a3319543988c88889f1af4227403d807a226a229c5a11df51066933801101ae1062227c653320d113622681552fd1113676c8ffc8897004416596252875111e31d88648723153c1c843d38cc61f621b8c66306e1016e1a0805a871f130ca21430f86821faa07cc65901f10bde19f8cc483ab19ac0ea42bd8a5e499495e868108121a2cc1d851880170944005400984a2002212cc6c1061d081e1a08cae8393153441641798c7e27b20b5c3f51b1d03e61ab923c8023004407c408781d65b02008c08700220f4a043c011057900de0728c42802303e40a389d50022112c0e486f302f201041038043089e021c01b816b12e21dbc3c780410d4e16145b182ef2d0a248449985e11a9635946738ccc840f081c0fb81eb1a19081e6a581e91a3105e622581c90de600444ea86250d4e184c5b182ef02f24b6421282070e4e3244438816b12e2250468389cd010e33ec2268d64840f27540bc92d90a9200444ea8b6308960724379817925b2111c4dd8c9116c60964b4286a705de021c4e68cbf1aca234c63f83fd2b2905e607c8179010e0eec31186130292114a0bcc01113aa2d8cb4286a705de112c1c7969f0572081c13f817931aa0bdc4ed438f8896072404383bb00222754b5a8b632d0a1a9c177875700022d32103ca1919be33641c78cdc839327544f5801193aa1a9c2c2858b13be0bc4a62814d0896277c4ea85e50d321bdc10382b500a6021c1dd96b50a76324400883850f9a0722103c44b0df21bdc2c3858b2c6627541038123190e177c003999f13c5277e4ea844b02464f3a4eac44b13aa1bdcb1549d593aa33ba4edc6a705de3394b2498d49377096404385851375275669c839f1ad107260e48d72939b29e4a718a80938f08142f849bb99a633746398d2d19d926ce3388c989337014c25a4075848e01d24ccc1f3133525c6086810f19b125a621884a492cb100c1fd90ec8c3b187482c41bd83820944182925903792496511835d1429247e07191fe9237105424745dd8bba295212bc2512c36095a09dc13b005916462c88c3892335ad41f5937091fb07ac63546758cea44ea477c9b30fdd234e0fb81f120412276691835b0411217e469889d230a0ff48af4241848216f442f48db91b63fd41fd8fe291b70ffc1fc8fe491a70ffc1fc840122cd209e41397c8919b3c840f48f12915322a486481e720e922a60f581f5209922761fd840322c5225e0fa94768a231444032488386b662b243dd6b524624dc2437cd290eb5219658d830b1681216e5ae822090af018454740598c9a0162053d5ed040a191405348498ad2559c5ef875a8fc315c43a5c0f70e9518ee181831116fd08fe0d0863b047d1116365865f0fc109ce162830304e50dc61b884452795208e2e68822907b1ac44cc41778c5e05da1c8c4b9072120ee2e9830b06ba5ecc3439464906b0c2c1ae83a28fc3071c1ae82c506061f82418c6ad254520a636689c690474bac3db46ef8a964cca32ec54d0e12197437748058a42473c95248018426085453747e7a7b660a23f1d5e90cf601fc202992a8fb308541b894fc8f8b529460647b78f8a31623b8d31726ea319a0e9c6d10bd6074cb7446e18d36136a0eac1d50bd65f222d8c6ad0dc116be32985d30b6216bc0e183cf12e1139635684e48ddf0f542bf84b925da1edc3b888410136083c43086ef0531016eb14835b00b646bc91d84e28f8f1fbc21744e589ca653a376c5e90dda4fda272c4e50bf91f0e1ab8cc08f7f1ac4af947a7b2164d123d0c71710811996162866489c71a4cc0b42f5b0520bd427142738d9a071c1ae92df04e51e56181943e8f0319a4be4477b8ed2228c5e74771881a492cbd047438d6a2d8239ec5cd01b91cd689884e922711c5e31987168e3f067c26546ef838609ca376d3f32c6d1a5e35a86b316911a5632a87c68cff15345ff467d8a724cc2339c69d0df90a361108ccf05190fb61f692471c0118760f481f320a109061208d5a83bb07745088355141d0b662db847106ba0b643c6461b86c60d641af8ada8bef50f4ae145f393fe0d544fe45ed875a5b9a2f3d43d22aa12d22f2c6a72c060bc226ec05f09650ab6b1884dc8393072415645d989165c0424645d78c6251d22eac6ef0d5501c60388fcd0f423ef22e8c7e321460e4c85645a7a2720e7c86945a385f227322d0c1511c99167e50294430059166607596728b13593460c8a5b0ab6301222ac4550fce62222accaa11a622ad21b5c36b2bee2ee229ac5f31761149e8c884eb22f91496075994489af1a6c26b450f8ce23d42280c5d317611376769829284570fdc8b840758c5601d411544598d5a51e2023d9d5008e4de4a0d89a286630cc44b443918caa640c2904319906e56b215bc4e92a21))) (q (ReplayFast.packedGroup 6 0xd3c1a38a17287628a2041c497007201ac7dd8083145e10cc6ff80db23d9020e8518039119214b40358fbb024234f40a284512b0e4d744e88a591e6a281c1a3920911a20d3c51486f90fd6285c097813318e901ae0418f3500d65acc11190d280d73cd403590c5016f033cb8940839e6a03ac74980c10505018e2da848307dd01263d187991072012201cc063007206a47dd4063816e3a4c0318165218a324c09180832121059679a80eb00723eec067814f090d044e273930c816f00e47dd80b702ea434c06081da816f00e42e88fba807300e40b490d280733cd40b28e930226431423080b702ce42b401c90cb0242018c0a7810b01d6456c85d8043190e5cf46ff97210f121e443ce85a321225d0442b411382ce42b40b28e930072432c090806301c629d40329051051e09b453140398306059c85681651d2613a4281854b00c63cd401c90c501c6019453a937d20a20a3c136890880c7018c041c0831bfe051418089388107053c041816502ce3a4c85682d91e69020e0a78fbb018e200a031d09103be3eec03190c5019e082c041829f0406407c01a81e3029e044c96287ab2431018e041953d2122080c10580832a86222485a829f21aa018403189f720a2116c25a8425082a42ec1d593e72db91056848820b0106080c0a781df1f760a7c80f803503c611dc74980c102260c8214fd0d508020ff486295432169020e84881df1f7637fc063808283bf018403189f720a2080c0a78165028a059c7498dff11a2077a144c0eb1e690a0e035848684c3051c868424d88661294c2d80f4848f54742dc422f828a37fa111c077021a01aca95878d0f324c7c27685d1217605c444741dbae5e3cd20d5c47327e506a6865806b1e6a06a474980c12e2506a60b990d3027f13a449940839e6a020cb9790d2810705d42e8406b829e05ec141815521a65acc862824d00ee088c79a80eb328a3cd407581ab1bfe05ec141815521a65acc862824d029e01dc111813f1a7634dc12390d12146098486a976f0f261e5c0358839084a10c485a80830bda135485d8ccb2195020e85181e31bfe407c46882df03ca06a4828858d0516076c1e6406b8efe204404484a50952020c117865700d621f2130c1f103d6407c86f9050848f06ac0bd986e83570554869817b050604fc0a78d3d01a65c6cb4796bd2d6e0a2c1448f352176414413081e5203e091ca9c84250fb206aa130c17b029e0a0c79a80eb02aa434cb5990c5049a01dc1119944849b0ffc1f983f9219642ec85a848509e24fca111c0bd019e02d423d90c48227044c79a42019b4e32846d38c9c832b065474f90fb08be43ca0cac1951d36117474e419588c20a7a072d301307d021e2a280e5043e21c49568201012e1c4c04384431406137a043c54502564ab404b808729d60532043c0970a8a114450582610046087c095812f0c9a03942f286ab255a1c4c3f3822710e2065409b82230af210543a084e10cc618ec2f180868447025c2a28451084a05341d795692892093437f93f30bc6088a505c5452d3e09849568227043e21c4100809714160afc070814c844743ec7048e9f044643ca505c37f0ead09362a58545176a0ebca2495690e8a0932501ca0b1769039630f8261044e03942a2941094030a0415f40e5a55a0a0410f88710402039415f4261843e025c13094f493ff115419b807a93fb1434cb949fb8cde1d1a024c7a50a0a01240c049ef82ba0bf457996e093db0194105993493d70bec73f452b8cda5264295425989ca09624b8c63f12e25dd411d44e3ae5a0d4c3368631311e2b9c9c8834111324aa48e984e285eb2bec99999830972152c50a8adf05ea340c367961315ce17f435a800715a90bd656f99632826088417a8b0692b71b3c3128335025a0e12013c357004e10ba349d1d306b21a4c7ac47c78682085465b86830d0e256c3e349df8da617a49fb84f10df5276e0038a7e93ab001c59a49bb8d6667024cfc547121d26263859248917318ccbe04835867a0b961ad8cf485472dc4b4f8bcd17ba0a8c56382e50972001c597977f026e2a7a172cbcd0d8a2f741509263115a0b942fcc007165d0b96162870711725dfc55942a397320a845e686c5054620d4c6b85f905ca1cba2fccaa5115646ec2fc483585422f343628bd50a9e1cbc45591bb0a8e50c455285f9a68a2dca172c55d025a28c2151cb99000e0a8c5e682a116621b1493188ab237650bcb4f8a7a85470a84b4f8bdd179a1b1493188ab2376577c55042a186c20d6c1b38b69025628720d2c3790d8e1ad4162834b06060a84151940f26b61c642fc9261115a22cc07f87d70fbe1ffca7682e5187647340f6818b034a5434bb742a386f2226445291a30ffe527c0aa91cc85430c0c1a586b5234a0e8c2fc96070ff509661a0821525ae474c3fc87ed109620d4356994f2eba096415182a11eb5198e3698662924306b4490484f8afa176c42749718c7e1c624a0c6572515110e221843b0bc11e2e062845f0f1524ce08880eb2a29162e88481551f95156e2a8855b17e907261ea81c8849b28fc2c58a3f049a153c2ab8a3288530c2c1a582c505ca03fcb604343868610a2490c6d3173a1a0246fcb03054a30ca469d3d900b9162e126858a913703649dc48958aae029e2a98a3c8023004405345d580221752432c0112c4901d6008807484eb) (q (ReplayFast.packedGroup 6 0x4e42008c411000e098400843918ae20e441d586cf30c62c321d5c3910ae21d6cab38b0c8723097417b8b8f161a001c152895f16a10df635886af000e2d621a7c03f00861104929899a80234bac00884ca8127024c82443458d9e528c000870085ef001c1798bb705e615c41a282f733622ec217bc2f316d60d1417b8220868b15c43678b6b164e618c3ca8ae685ef174c59393d73265083e2d7925510f202c417b8b95041e667217bc57f0ca6174c2d7885d24aa0c7c43c840524810bce1c087e085db65d443f82df8cae101c24c8468859f64c4c9e429fb2622d9a144c93d0682248a141cfdd028a385a13dc56d10dd098604b854507960b3a11bcb2b15b22c945a18b390ed62d7a11ad4a7315508becc1852f0ef5049e20681268447195431a82ab04265b2c19f82f710ea1f8a093c3410d260d6444c94ab33821fc43428126843b1dcc942420ba8362b1c1e642018a8e109c002944883f307cc0fb867883cb3f6c39f8ffa83770c44ae3418386be0d54515413b921e62ea09cc0b10ada0df409c822702760f8491540898ab6304a041c50d000101fe0c18a5b0112295432a8083145206ec503821d04260cfc12782f70c6a5b2caf48a2f00fe21d420285490c9249420ddd69f0111060e04481db0112020c51482212d3e281c52a97fd1445022652a8007142e020c5148a592aae22648e983453032288a041c8c9026e292c0448a1701065a7c0438a59145e2954511834b0f2a555c3a18a151132152c95891a32f4a296a041c089142e060c1108a0714aa254c5288ac70105060e5038a230112285c09b8a4b0306290c52a977f14b61b3c0dd8a5903b71d3c95341bb94465dfc52d86cd09720c0c16287090d6a5784aab8925113e2264a4588852552152c304961e83071b740448133025e1c4c464866319e60cd4168813f142e281c1a48a230606295410e977f14b65cb42ee84ad21b64f4484c413f8a8a167a087c54b1a5234d2041ca551446022450b8221060e04cc09788c914b2020c1a787ad044e1a3444f8a05005a294442583c92d8a20f2055c409072102260038a54810729640418007142e0d4c1a5808914b60dfc511879514290226baf8a2281071ad40038a16809b053c47f40359d6600d47358145009901ae5628038809b36b40ed8ea3008239fc02a8e5100d639dc0268ca3008239fc728806b1cee014c00e801f00ae32c416b89850f261dfc04181bb079a08b4a538007084a02246d380c9087600e439882bf13e20d04140941912dd020e72882d7130a1e4c0208e7f00d639dc0ed8ea305d2042c01a8e6b00863b3402b94870b3a3b940f583f719c665c401c404d9b5a00d4735805300ae013416b8083045a08d41608038809b010473f806b1cee01349af40839d8e36b44c2878d0f2620343bf820100863b341d583f1021603ac0ed8ea3008239fc02a95a1084a5bfc22d83d72dba060c772406b846e1192026cec7021603ac0218ecd0b1a470c07a403580863b340208e7f003a015c08780351cee06e49af822d0b1a02ac6d6804d1ca2020c76383ab027e079c1df8039084a10c4035413f80863b3476383f12b11020e0208e7f0b3a3b940f580828157043c01a8e7700ae00740dc8249073e00e2041c0431d9a16747178ee4806b04340218ecd008239fc02a8057006a079409f8ec703f239442328083045a1e4c055891d1dad07e602081f91cfd04fe0208e7f027e07e66d6823708ca394209fce51008239fc0218ecd00aa014c02b8465045a09ec6aa410f80863b340208e7f00aa014c02b8e51021e0134066860f007207e473b8465045a02ac09f8d5483f3010c76680550032015c124904f015604fe21288f91d8d043e16b8e51130a1e4c404878f006604340bd81db1d46010c76680411cfe007400f88fd1dca07e473b82e904161dbc0f3803904463b1c08780411cfe079c01c81db1d46010c766813f2e7e1be476e42238b3a5b9ca628bb48417010c766805500ae32c41f883f51d8e3b742ce95330c7507e616b8e51130a1e4c3da8033021a010c76680411cfe015402b81e503162d6c0d3891d258a36b42c68ed707e255cc76341df80a612d41bd41db808227ac4a641cf82de23fa0d4c2bf0071060e27084eb1dba059637c8514827f0fd495a41118d320afa087c58d11ad020e16f898480d74b6476b403980d63eec130806b1f76020c01c90d302be3a4c79a80eb02c242b44c9909112f20a2c82882fb021e187412e81451bfe46fc07a878d0f2e1e643bc87f7020e073c27084ed0aa216ac85d8531248e11dc45e403983064344144806b1f7600e40a28f351bfe042c07a87930efe044474982470912431421285f6822301ac7dd80391e6a0a2408890bb2e4e432c1fa929a8223060c144806b1f7608bc868806b1f7633547498f3500d63eec08580f5048e1e4c862877f01c611ccac88488810701ac7dd8083219604441448f35027e434c0ed84eb2176060c868814519aa37fc0d4816483b73cd40418933219504fe79a8083027e432a0d4c06b1f76038c27591ff2175020e04190d1030701ac6804165a18a091c749408380d63eec09080390106570c8624083807223240358fbb0242020c84890a302ca036c79a82db103a285c82882f313da0bb48f581f9246a1a7464385c282cb428c24b852d007237fc2198a2f2b0e4d744e88a59140e) (ReplayFast.packedGroup 6 0x25421a2c353007e1b3c3a3866d068a0dd44a380a100690d161a986cf0e8e04ac33691ad1196230c45d81c7041d0cb61a982f5121a0c8e4128a6b0d4d0bd617a890d06ae259a188c99500fe15c4220425f8ba6097a17bc905033225ba17ac3530e1e014c020803f00ae0a3c4128a6b0cde263c2f042ed8a362652154c35b12cd09ee8a4845f228107fe0c381fe841f00fc01a8043008241ac22f9072837700fc0218ff302a200d20dcc9b5130e4994969872f0d72279200fc323003d0656b5c87af0975007e87f845f21ed007600f8715003a1d5a074c53f025a0dea03ec6c30cb64b4c64f896324ca258200ec19500a6010c01f8057235a1cfc00e85690a36158c4e2899500fe26844e0827b07aa126409b897b12ce50cc1ac82c111e20aac853401d832a1cec39f801f0376083c4e2805500a6061c38a8043007e242c00385750552123c4ab8629126a01fc22a80550036006400e803f00ae050c0a481bd01d206e418d81e100fa22da154c043007e246c2ba420f832a007c2b7894d235a27044d689a109721c144e28007125e555c35a82c5321906ee681801f8552273c36e819500a6010400c801f007e015c0dd941b328646b439f85472d3e082c10782c101320f3414788d913e6239c493895312fd06eeca191ad13c61b74b4f820b041e23dc49b81bb13ad0aa64e789c5032a0aa44e982f5132a0bb424c897b0a921924944943112ce088c47842f5808600fc48191b285db274c2a5899528365a7c4bd80530032015c47882c101320bb2179c90b0aed0bb6020803f32c20aac43a8e89209637dc8d180bf00d266344f78f2a85531d3c110427b80aa014c01f814f030e0872138d6cb10ea1c420cac03f008612344ca819504e226b44b689a1025a1ccc03f4271832a010c138854d04f62682138c195235a010c4e0924313420f54138917312f612644e2427b8dae5b62138d1ad13821034b0f884110c246dc2e6827125d626f2138d1ad138266244e24195832a1d5a119c6d114e1083e321801d00ae5a7c10597ac832b082c1078195125d082eb4f8547003a007c9bc820b190253ba118c8dd055624da0cac94d05ae0154021803f00ae0c0c18d8194841f00fc021848d132906a62bc92950aed0666029805704ba0a940d440ef8cc203ba0b8c5631a5103de95f85410982001426c409381061b3c3a786fe808b157c2aa8c34801702841764009841e002c022800902562ecc19f8ab4801705c4c4086d500164b6413d4045801206640228c1530d9011615c8199008a002407b812b17622ba45498211038e11140498b28833303dc1aa857100ea6594022800904422004185980082e315c403a9965008a002407b9861044205c409680092e5a0d4c336988f30c2011407b8ae917562a4c5cd82110e12102432084bf108608c45d84171861653745378d09157e12fc1184045853662d4005c571070602c4119994731f500262b8800926f612fc36b800509f5002603a85470012002c2b8807527fe1c9a005c27102e261b2004c571041e09c403a84b501c6659400485cd2f5e02f424b986d07060ae41a980f7029e62d41108377000e21e42f186651e424a347d340098ae201d4cb2820f04e2504c25a97af01be038c05e806130da0e0c15c86d5000219b438785c530ea576c4f381d908da16fc92e81990e420c64b418045316a178c00580092116421c6f7810d12ca0c5a138c20f0cda09c41c1827b25b2360a13dc0b10ae20aa2138c0070ae201d4cb2831d000204ac15c80f7316a08842f1908d211613a46088afb26122e8a107d41b00e907f61aa95e281ef03dc5c580750ae2620436786d50d720e0c336812b16d608845c4870b2d3e083c31a8a8881ef15c403a996503fa03dc571822116460c440958b6d30f65a7c54540f783fa01d42b8996502562b7c5b580f7044107f60038b8a81ef61ac58e40758ae203dc04d8c4b05e6026c5d9809b05e607f40968b8b18525dec1a0935525c2229403a8873179e30e45ee8261156901d6bbd852d0a5e2f74336870f082201d461c41fd81362c2203ac6450796132c03a8456813715c433682f7072207f404d82f504e24a841d58adf160a2c043598abd04f62bea138c32d0ae209c2196c2f50cda15c417b839101360cb217ac57101ef559c1c180f681370a9404d41fd83fa0a6c2b882f5070602c45428233251e62e217ac1fd054a0bdc1c88341068a15c4336870f0756004417a43ab8cda256cca842f595de2c0402584e3191248ec17a434583fa0a941c882f70fc20d4c196cadf04420b241a086310d5a4fba0fec57103fa09c61a9874a83fb0bdc1c8834103fa09c445287ff074619b42b8809b04420c2c188832d000e2b2a196c5710eb6559a138c63106825b3c110409b868218c43858659042a0d5c04d41fd87220bdc1a086310e1615c4336995106a607f432c8215013709c438c86830d0e009c217809b0fde213442a9869080a49d2138c2150cb21c2c45088990fa221348e9827130d2614c04d84972fed07f617b839103fa15c4336995106a61b3cc3183450756020c38085cd065a14b43f2804a865b0d04644832d1132181c32991d325ae2b821d5c66d0e1e00421a2c34106020e8c3fd91bb0ece52aa0fec5710cda65441a986cf30c60d0431887c32f9617a41a292eb060207f41d196d10ff606643b386250096))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca400e80530086006c00c803f00ae12cc3ab8411006a0afc160821b0ce2475401081750bc900d62088039006a025c956949305ed00d601a87cd12de0aac4714041809a015400f820b00b60044394801d008200fc02b86110c3219343ab97bd00720a4c01a401f925e01544b3801f009a14b400e80532512192425a405b91f6255a00fc01100aa1ca400e80530086010401f8057096a12cc3ab8411003e5ef401c8035051e19c48ea93890a960cdc4b981af12dd00d646c88f7053a245a00fc0110e521d5c00e8053096612d402a805700b6007c33882bf255a00d401c401f8822010c01f8613092a25cc4b7801f1762152c35a86550c62586202dc4110022007424b8043008219a430985c712e625bc00f85cd0d290156008801d00a6010c020803f06b6015449794ad25c222cc94b89c1096a12cc20886690b96125435c98fc80ab007402a805b2836266a02dc01106b60134021803f139e0c3c2a588f101de05e44ca8651277e1254208895680ab016c0268011061e090c2a5852d286201544ab91c11379016e026852d2862001c4f84055803a014c9d793bf095d013602a812b025a004402689ad12ce016c4e7404d80aa04ac0968011009a26b44b389a106b60262026c04d00aa0074029856d283612ba02ac055009a152c0088729008201ec46281a911964b4c455929f082e235428e84092836230203dc54b002204dc45f835b061e235403d92e111666634467407ba85e635c45a405580aa014c0a78187029e01340088729007e01ec29181370712115203dc14f009a0154029805700f601f4052805700a6053c02a803f13fe1c4c0088729003a15e423c846f093617840ef86490ead02960a7854b00221ca402081a9135a270436194612846273c204854912f501f61b38010809b01f4026803f00ba0bac00887290b350136026807d80aa014c03e817b028e03a40528167030d0296021803f05063d548a7913f1d7201a405f80eb021613b423194e9014903a600880e902560aa2074c361117501f603f812b12ce5efc09680e90a8e004403e89b911622522074d7bf06a603a400889ad25c222cc3f887690082295ca6c89a1132a4a5494b89c081d35efc1a98011003a014c020803f00ae03a403e870d031a050c83c8edf200604344e190cd096a12cc08882c08287050c008418d80221b1c16483330c1a508c0a1c553132a351c393407d86a6016c4ae82e7013227d4485807c81d3004402094ad285e24a4475943113720d0412188b1065e41744d78195036e40aa04cc6c5110101f602d89a68023274c008801d00a6010c00d8019007e12cc1a7851b0ae2050a008c01100ae01f4029801d096a12cc33686ab05760d3c2b8873f007e01540c398b503c201fa03ec37f0645007e144801f067a25ca01ac96f054a2412010c041007e015c147829904365ef200fc34b051100464e9801f235a1c3c00e805300ae008403e866d26f612d49ae89e913e2269c0008011006a277203ec05309660072010c01d00a600849bd84b2804300740298021096501b636786fa804326848d689c10e1e010c01f80570cda146c4d68021264227140088001137a00d62f885cf068900864d0802100022712010c0430a4d007e00e80530a8a12d200ec1ff13a6010c01f80e9003e27844ca801f003a07fc4e2806d00fa025c01f804301d227842128199004200d203ec05300ae0b045538038804300841188579029e0f7200fc0e9003a271404c818d00fa06e44ca801f1316192c0dd41b9808600fc481844104be152c1a9998d115e21340dd86330372535c4e741bba36a262a0dcc29b0086010439585cd2e9227042e68043008210fc2a389ce80fb03a403681ff138a1c54318895703762654220867104be152c1a984590a3206e41a0823305e604ac03e8bb0837701b438a8957138a541c00f8974831b03a404c806d003a27140218041007e0a3c4d991fd32420d4c30891b512ae063431882ed0d864a64342899529f626b20c6c01d013203a4020803f324218448da80431366262c00f899c81d3007417a89c480db07fc074897b003a27140cc8043007e007c4ca841b2cce243200fc425013208b400e89c50c66066401f803500aa010c02080570042083c20384990a9636348bb806d25725f040dd85cd0b5a244c2e489010da20bec00f406d8caa1c1c43b8875063e468c036818d2f4a663496981d106b61ef410c41bb803a010c01f8021138a1264020829b051e073c9668ff2813300744e28199007e00d402980430082006402b82c1013200e446c82ab13660a3c47480210462073c0dd8aec85db010c01f898113620af4943854b091a265a118c043007e388c71541af80a6010401f8057058200e4147823106a60d2c0d7425f808600fc412966683ff007412f831103fe01540298043007e015c0a782ed00f5097e00e825f065a010c01f8035037600840e7827a865b00740ff825f008600fc01a827b008600fc01091ad06ea278c4b788cf0ade0e0c19689a486eb01fc0cc838312190d160218041230213ac83b432d922e1dac4aa41ff83fe0c8c48691ad138207fc4a6825f008241920ffc94d235a0e041bf832d13c6245c0e388cf00aa014c020803f03fd0cb61bf82f58332243212fc32d04be0d744aa425f865a0d4c17a91ad00ae0d142fa835d235a010401f895904be) (q (ReplayFast.packedGroup 6 0x31f4b89814f02a2014464d881529fe09142428d56830303ac0c0815119360afcb60418181d600cc10b85830b0206043d287990eba4c7c0348c9b057f069c6a984e109d65ac46ab42458b0215fc27583da834f069c6ae857d0b020afc38d41a7857e16042be83c105c235641738cdb0242038c01081e3197a0ff41f882451ac6355c3dd81af18921ec469f81a719f10b9e1708d5905ba32f41738d3f0246482437b8d6685cf32f415f85810afa0f0446b85b7240a0ff46ab82fb09c2358c27b8d0e85c30afc2c0857d09250b760a8815519365acc6b042cf98da07cc0f381f503da34fc6878d6319f2548c0c885bb05d20b0601a85de80a3085c0a881531936353c6bf8d21019a01440f381f503da343c6b18cf903220a2c9f142458afe0fec1fc83fd07e235746ac8d631aae04840718d5b035e31246878d3f048a33e215fc80b0f2e11c465e4279806632f20cbc3ad2a6a562cba885bd032e0ecc2f04249842e14120d3c5830afa0b740d34217821632f20fcc36706be2e42051c2a517fd01beb4f824903f22ffc5ee8279169a028c10b806f0d6630e2051d69f095a1d5c051427983f22f740958bb317fe09242eb969f0d6a56d444c91a3042e3134c8b95ff1715085ec3088491826657461441f9853604ac12482170bae09e45e38657057e228442681f90cf50afe3d685f883f3127c5e3849d0cae04ac5cc8977042e175c0a78b7106aa07e43fd86010bf109e614d812b0492085c2eb969f029e09e44c88b9f057e228444c88a5109a4aa48e987ff0582127c25082cf03f20d545bb41f987460e9c08c81f906410b3e32a865304122ff4c308383109255fc5f686ef17e50b0633d860725ae2dda15fc7ad13a909e614d865709324ae417088770a5e1d9c3d68007025a2d12124c12b2d3e12b414d8be118962edcc728c03257218cc3858657080e21e443b8875103209246c6912b063e0ca40518383229109266258be10eae1d6c36798611092618c60b8c2d0a9612e42d283cf07aa001c6228b5127ee30f44148b8e814704acb4f814f0536028c895821717c2312c6298c032572195443a91a32bfe2e3a10bd69f31560d0429440a384ba08b414d8d2304122274c7299170bae0d043f49117042e09e413f90611d662bb40628e15014609243c4902f0f661ef425d91a5298d0aee1ad8213067e6322154c36f081a1554a4a868f0d061a243488844853f19b4355428f859e0a7a144c709081a250211dc39504750a0e1aa8303309d03b6076851e801f003cb4842718aa2587a12fc1591d59090e32b884e847b131416985de8403424c39f909e81ef30a403cc55700fd019603c82430cde1c3c5db874f04422ecc100873701ee5a7c003806515222c9c4a98baf0c861af207bc243084a01e45db82010e6e152c3a78221176619bcc30857117462e7c691969f000e1afc20380f715222c9c3fe889332ce254c5d885cd13f22eba100c74f04422ecc5b5820104be0e0cabf969f000e2ec454887bf164d08be080807e80f3090c1178ba300f21c544374079845e2e8cc30807f0e2a10942b58563173e2ea403c84bf047a33cc5d982830d6a09c2141d3a91142205c49883bb09b508f6356823c845f1c54117822100ca2ea414493a70a9a01d45cf422f850601fc5d9822f00ca2ea2117c715045e001cc55428397661b3c31e87150cde10941c18bdf00ea618c5d48079173e152c32e97a10f422ec2138c007164d090e138824326f61b3ca73825e848701941388243176219bc36794e7276a10942ba89df097e143484b88372d69090e3378271276a1b3ca7385ab048615d425f850d09fa48c4b5a4243848619bcc4a8ba2848709c436794e7048509c6141871500ca2ea4110828f176e2e7c356995d04e10a3e1108bb7175201d413882898d5a62f403f427184e20a0e9538bb684e3088438a84250d5a2e8cc30989f26f601e45d4807f173e08f69d48899255260b207bc633109a1c5c28097c080cb109403280f7047a2edc2b1853b2d3e29a4add423d83b601945db40f7976e03dc6004065825a09c411e807f16d601942b181011745019629d84c12b764eb403283bd00fa0b340d886d72e960bba11ec23d025a01fa11ec271047a1c541108b270d5a2dacc5591ab113e1f5c425883d3266100c2144271825a05c412fcba3048701fc11ec10116d508ce29c98ba846319a4cc0422985462f8a111c833169d08660178fc70736096a107c359074908361518be8831303640c4420b8caa09c20ffc347042625c20efc74f0e490746a0c886a839f18c4356992907aa217492a844f0ece21e4ce0839b172906ee15c803883730b241954139854a00e2008c0110271021e0088086827f004409f41b78022248201bc011006d06be00888e08353004430a41998022209a0cac0110a21063600887c4808f004402340b9802202e20c3c011100d05e6008878482870044416411180222442086c01113b103be008842c81d300441e3409180220242052c0111259026600887c880fb004411e407b80220832037c011159101960088c7080b7004423e4057802226fa02ac0110451014e0088bc4809b00441db40438022221a020c011141100fe0088412806b0044502402d802200b2010c01100c9007e32a806e803b18bcab8401b8c92088a00cc5a720110046020804d00aa007c105805b0022) (ReplayFast.packedGroup 6 0x18c7ec815500fd018eb938051312601fa028c03722563d3c075810b00a2018c4bc814500d33acc70a82470149018e028803722563d3c075810b00663f64031814f002a57549e18039090a03d48908793123a079c0f690612bb640ba031c03722563f64067850680a3018c02880c101663f6401b912b02e601a404c8153015a034c88b406980c602cc03480d0818302cc7598015018205d403f40c19fb200dc7a78d6b222e174448a86f90de244ec07881f103d640bc830819101d20b6470a40b380d202ca028c06300d20144059d7391d6605a47a783af2e2e00e406d82a723ea3852028c06300d202cc02880c10195014601b912b1e9e3acc00a805101aa16da060c06900c602cc7ec803722563d3c06092050b6e138406ac3092e964382068c5071fb103060278f4f01d6042c0a7815301ea445c3c9814901a6204470a845b12d102ce7ec804f03c600dc8958f4f01d6042c07a971304421e4c0a6814f002a0c4c40894ff21c2116c0918325000e129a031c069006e44ac7a780eb0216018c3ba83f307f2448488d84f12d6250a400a84871fb101a601b912b019e01a47ec4063806e44ac7a780eb02160304034806301661dd2031c069006e3d3c075810b00c61dd2034c037225602f4062971702da3aca031c50d024244ac1f9806908020fe4890913b2236018c9f992471c8e1be42f58cc70b7a0a4c02d95870229030636e803722563d3c7ec80cf0a4a5c4c1f983f9002a33cc89096b1223502ce1fc80ca81333f640a99117002a35fc01c96db051641840f3815522725adc890969708b6033c7a7810b006624e458986f90ce9010e7a7810b0066010c37c80392276034420080e680a33d3c075810b09c213c408291210f3e0fcc3c5403780a200dc2708f4f2e1e4812028c03709c23d3c9028fd9002a0554b599138806f030401b80e3099900de7a78fd9013200dcba580390df244ec02883fd022502666b58099016644ea04cc099127102ce8708fd9018e3d3c0fb80d50166044e88d83f70225030606081491c2a44e47a780eb028e3f640aa8cc281ab43847a783fd03ee02ca060d13901824484276813c81830304090942901c600840c98e0f07da11d40e9819903aa24ea060cf4f1fb20554b8980c101a904f689c8f4f027a3f640aa9204827b44e47a79429240a053cc49889b277e4a8469a411383564482069c93f0516034c01c40c7819e03048958eb308f6031a081c1ab223503567598477018f35ac06680c70182428c70a8eb3247259e421e844904ed034e0f390608197135488d40bfa9d6428a05ac3f5022502ce7ec90e1023200cc3b7878f0ec61e6407589851fb2438408c8939122a0c0c88b81031afe0052052c147226902660c6809925b21a64aad407787ea0fec89083ad223501a620083ff2276029489840678c8a0f2cb1692eb0822151422b92c901be17d4010851309bd01460fa92b68047014405982dd19b60b840118d5d197a014405982dd19b6038c05f807701d609e410b85830b0215fc238800f0f1a019c034880d1936223c06a80b4817f053c059ccbd01d6008c6ae8077027a1e6c67e8cbc804702cc0118c9b11ca0142059c0510046326c06c80d31aae32f42c185810afe116c23d8d6109da0f7c40988150f821e8c98f8d95029e058466d803b1a9e048412e828b004264fc687402381a6355c0598c7d197a03ac13c80510b0616042bf80bf00d21d943af87c1101e008c22d824507be032c1ec82dd0202358c0278cdb039a04840718d5b1a1d008e2c08583197a03ac13c80b318fa01a43af879b0f0e1d740698d5700a2085c0c081a3263e5a644be83d104ba231c0f181c51a1e0764aed802319f20b3c0f78d21006e34fa0d1c05104f232f407580b318fa16042c180690ec21df416e8cdb131a5bfa0c0ccbd01d609e40598c7d00d202fc028824505ba068a069c0b318fa32f4075827900a2069c6a985830b020eb4b7d8d6101a60fa42708181193601a40af92fe8303072c0d38d53075a02cc63e80512df6358406983e909c2036425784250302053c44d41cb816631f402881a71aa60eb4b7d8d6101a6031c0d1d2e919b5060610b82d5075246fc66d40d3997a03ac13c805108b611dc64d80bf00d2057c12240cb8b0215fc1fb83d8816701440d395431aa501de2708051034e354c27484eb1ac206ac6ab405184f235640658cdb019e0144b898cbc80a3359c0658cdb02aa358403b8d5f0a46054c6a7814f030235642c0857f0e7e35f42bb845b090a13846ab83f307be2054028407780ee032cc374077830201dc6ac80cb19b6033c0698cbd0346053c0a981550166353c6b0828b04fe5adc6878d211aae079c1f98524834735640658cdb016e32f20c0ccbd01d6032c66d8c9b02a2068c6ac40d588b60f7c6ab40cb85c206046ae81a71aa613546af8cbd01d604846ac82170b0615fc065824701ea326c3c680d512f21de4010825d03c6072c3ba8d0f0802356c6b14181830203ac65e41818302336c13c8d5907fe160c2c082bf049a326c124882f05ce1d72126cd590302336c65e8217028a46fc63e845b049a051c6af424d81960ffc12642bf8302336c6ac82bf1936051c6af8217197a091c17042bf89d20afc6b042e780d20b860a28c7c848b160c2c08c2a830335641ff80cf197a06046b084e902aa16620c0c0330302))) (q (ReplayFast.packedGroup 6 0x22a092cb872efe001c5a441058556082c082801b0b9a0c044fe4121860607f2049c74f045a0b5c1558039233a4f3c049411f8c861504391969f0e1a130409880af0dd21bcc0df925c822f0db4bb591bd10d102ce26597a70165045637386dd05ae5a7c2a3811330e22ad41a493792366506ca3e8c390c222f742998c41063a1b54cdb90208227506c8d986430216151c4d1410f897e1364085c547000a1c92083c33d041d023e0478e5902ba3efa082c35b2bc5012648183e30091040e15c813881ef633c43b40a78776125cae495d106ed006e127801b05450116053804517ee225460440a7949a029c53240f58d920722078c3592f01004e3379485002503ae26d854309bd03a62f786d53369000e1a086ad06aa0c2c272994f255e1fec44683a507465d7406681f50806000a073d0dd0e7e435a071c06515cd036e16681ad2d05035631080812d5e0952069c301073a01c2067ca2106162912065c66f24b5032603897d707260e64841408f82a2023a00bd68f2baa005a061c6af0d8266aa05fc12302c900360068762817b1bd4c2140b58c66101c12140a9a362575c11f4077844e06f2023c145002f04dc09580b5043e0944b02969f13a200c400b804700ee0c140e087570152006205ac031021e005a054d5c52e4e124203bd8a70e2601dc05496f10de2150c2ef407780ee02a63ab8015016a00e203bc7132de21bdc378954d0fd60cec2ef8353096e12b40ce80a917aa2f24a2e880517d1011e05f8047028e047c674810d0635011e10f960504a202fc03b801700622744b4f81c10eae5bc40958d290186011c91781912c66150c05e40c3826e1c4c694810f008e150c26d85d5106e5f240ce84d1188102fe05f80312d3e1d5c49c40bf802e00c4b4f87571492051c26c40bd8da21a0203bc21f2c0a01dc00b803113a25a7c18281c106321d5c37086fa80ef005c018821f13a25a7c18281c12c0a094438982050be21b44a9f8757095a56b41f380470dfe5bc42a185d48077313460080f6802f00eca1d82512c0a65fc018821f2d3e1d4c01c801500ee1a7419d803b13a20c140e0960504a20e6c70687530072032400a839b1e8224e40b38017245e18741c6810b324246fc0a39105017a43bc41b848b2b8a55a205ec3fd062d02d61cd910880ef581412881c1007650ec91799b50bde00c4b4f80770ea6005c00a407784a258140e0803b287648bccda80312d3e1edc03b8089869602fa01dc25119d200c4b4f87530076022436c9445026e04ac05a403bac0a087c4e8803119d2094401d8088816b34d400c40898e260c74088866a80771b6cba684f9106e1b82018c0310d361b3c36b803b028e50a426c40778446216a00bc017007100ee01886cf0382032c39c8381256200ecbd788d300fd00ee01881c101961ce449c403183825a7c3a2875b03821d14018871301960cd443283810076087c12881c1060a27440658335026e00c495895db0e8a1bd4be483810e261bdc36e814d019e06b433186230bce215c9ce85d927b201dc017807e80ef217c3518077011202f40688f651dee02d47b740bd8b1e22a407582b681133dcc8c1816b22e501de2ee88672fca5f6c22680d10112482c03b8fe6807747b40888856806307043a2821f04a258144e880cb07024ac4aed80c32f921bcc10281d701a61b740a38125033202f406a803b00fe00c40cd80db01c6039c0f9839b0742236c9798fd081cf039c0aa80e903ce4152074c58f02aa44041ff90fa81cf11fc46d858e81c71ea40718c691f4d038e1ce8fad1f6226646e580771f65036e0cd80db0946233206dc03101b63dcc6e082871ebd036e0aa88db25e63be206ac21900fd034677d815508a5030e0e0821f04a25814182969f13a2032c19a83812562576c38980d112f217dc0798137028e124406187450cc6034c380863b01062e2c04480a902022f32061c5dd0a12030a069c6f303ae137a068c1c104a258140658335138e053438985df099e1c02067c71302660b02065d8bf284d031e2be86b7058a2ada062c4032a21030613d8eba817f1d4400a40b78796191493d953d08ad02ceb1880a480d70ae403540ad939a0052052c3e90b9502663a4857131e501ee2aa812680ef045c14340698e26112a031c6af23b9016e38a98aa805700ac11840518e2608f2027c07b010d01261bf83728087144c0104037826600b200acf4f021603ac01b9131008600547ec80c722721cd4b7681550091005602180bd006e44c400a873509d6448402796b71d65013e01b9131002a13ac89087350086031448f912a8087010c00ac03722623d3c075810b1ad65b0407a920507fe0fec20183f500ee1e340a7912b223644ec890958b0f3254d4083819720c20bf417d911721c206240d78014808700dc8988f4f01d6042c270873509d6448407a879300865b7cb5681032255010e7a780eb021603d43cb8839006e44c427591210e6a1384027850b0dba010c7ec80510b6e016c87098db03d20904830405b829e078c02d913b03ea02fa02dc11f1e9e03ac08581af2256391c02d806880a31b740f1830d288a4382021cf4f01d6121c0bd8037226213ac8908735029e00540a98485222e034c9e140379e9e00dc895805100c63f640b391170242053c075810b01ea16dc904879305f2010c8704063829e02da028c0512272) (q (ReplayFast.packedGroup 6 0x72e0048b6e839300245c241c580122e020dfc009160506f60048ad8836b002452341af80122bfa0d5c0091741069e0048b3883470024625419d801230b20ccc0091395065e0048ba6832700245d64191801230c20c4c009171d060e0048b5083030024622417b8012314a0bac00915c905ce0048b7882d700245cb416580122eda0b0c009182d05760048be082ab0024601415180122c320a6c009163105160048c1e827b0024633413b80122fda093c009164904960048b66824300245a1411f80122d1a08bc00916e904560048a7282270024558410f80122ae2085c0090c9d034e0048b0e819b033406991d8820f0b4c01641058dee56ea078c0090ead034e2008403045502d600498a2815b15142564093800e01d600480ac80d7002403a401b80121d5c03540098012006cb4f8ab48013024c08a8221133e0022049d69f0036276a004c00900365a7c556401b8012006c04980b4819323bc21740b59832151c09d40938012151c04980b5097e1b5c069941b000e032439393790d022eec4878c7b16da18b41dd883727d60c2c29a40d38012024c05a81db0a8e088408a810f169902d60ed80b50226034a05ac5472836001c5d281df05965fb405a40938a8e076c049941b26f202d4a1489a281a7088408a8b3e81270c9c2a386d728364de463d8837299e024c2b796d88127024c34f401b80361ca400485470276304a00dc009000e0414069801b022a03c41104105800e1ca4963899f16765dfc5bd401b800e1ca400d40f18a8e0412069cb27049e506c59740c98a8e077c11040b58a8e5a7c9bc8a412aea268a00dd69f17722a4459381451765002627080930a8e002400d941b000e077c1148c29189a10242a78b8b0fa622ac20b961e80370024270969f0126076c00d8abb155e2ad4a0d80ab0451006e00481db01a6024c1a4801b1852313438484b9158e1b140118c3901922e2a00dc00901a6006c0ed84e1016a03c4362865524c622bc99a87cb109a497c1558349158e506c0928229034208e48d840f18692024c617870909722b1c0118c3f17221b3406440b583b6034c05a8bb9025603c205ad77f06ce01fc0958b6a803700240ed896b0012076c069969f0126006c55a8c29189a295caef401b8012151c06981db09c2041c00d80b4820f0b1cb4f80931576108455740d38a8e2d34069810b0e9e4d749ee89a281a7024c5a28b4d16a6506c0558b2e8013088408a80d3000e506c563863916920024425894316390026110811501262d1459784092d3e29fc41f887932c22cd4004827100fd034e11086bf022a151cb4f8093169a30a4a0d872726f21c2425c863917ba18b461c840901a620fc290854d0aa22ffc004807e81a70884357857d2d3e221416182f10dc648842e698050519032635b87da80e301c406480d3072e0e8484940f78702509a049c12d012502d662682ab02422e42049c53d026e5a7c08380f701262d345938b2f14fe093c5a9409381ee04dcb4f8093016a2ad45ee8c4d17660aec5ff40b5812602d4b4f8137022e03dc08f8bb917c62aec60295df2856658208fc13700fe02d40498655023e497c43a91a32d9665ac5cf411f826e5a7c5488835151103de083811f01ee088408a8b4c81ef047c09b810701ee088408a8b2681ef047c08380b501261c2c093833f04260aac31a8221022a2cd459786572572101c07b4127823e5a7c08381268263462439f9144824f088408a8a7e823f150409b969f020e02d43a798dd023e0004057411f97661d3c9ee8ab5169a1b3c3a7842b1871045e2a081372d3e041c05a809331aa348c2ac8117022a0b1caef822123a6047c3a786cf27ba346c1da8c38823f5a7c0498559016a041cc6a81371a4604541108209133e577c97088b30b120a8ccc6834328de2fba083c67d020e08cc04981070af6150448741179a460cfc2ac4107820e1d3c20e4107820e15049bc969f01e651143c141078ac65a7c2a0941b1ed256ea05ac0b5026e150408340b58a7a15041199379026e5a7c04981170bba07742f980b500ca289a05ac70b06aa084c5c58b87144a287c05a8a1c822f04dc1ac861b06be01945b4410783be0daa078c1f900fd02a60c18b8a81271504054813701262c9c05481370a5102a62b3856101525a7c2fd40a98b66158404980a90036001c5a940a98ac2159c03f80a9184204045c540a98ac2159c03f80a90aba304a054c33f022e2e2a049c56700fe03c409b82d7023e04dcb4f8093176602a455a817b06b20b1c10999bf23a61fe40838303171502a62a080f1024e1584049841b067a0b1c1ac8131041a192409e8213337e1fbc99a87cb015230e209ed69f01262ad2098c359067a15040788127026e5a7c2b38425026253841c48ea4826315040a640f1822a0882049c5b30ace15042b08093026204dcb4f811505ae04f41108abb01e2047c61f413d82625a7c5068213022a0884163833d026e0b5c08f833114c104c62a0969f00360b1c19e807f155a15740da41278e9e14aa049c1370ace024c0988115024e04dc57382a52d3e0ae401c874f177104c657382a52d3e0ae43948365071604c41a49092812704f409b969f022a024c54c8a950e9e15949db4093826e045404981278b662f0a049c093024d04f609b813d028b5dfc5b5413d826e04c6b4f8a90824f04dc5dc408ba786) (ReplayFast.packedGroup 6 0x446a39856f00fe51cc2b786cf0e8e19b44fd808b028e243a086cd170ae64422065c6b3034207fa056c54518f501f60ea803880f3004400a407580224d6a031c0113381013e0788014807700ec03f85fb1576004402781d7097e1b4c28686812b762a443f98aae809f2aec53f81a5151100ee2fd870f00fe013c33182c300c6004455a8a910c62001c1ac803a80c701fc544835f0dae12fc340801100c65b341bf8071233a4eec9358ea480e34ac41bf80cb237e5a5c42b807080c7004403f804f15120d7c3878663057262d419a9092809f1b5c0ea804f03f24a4411e404f83aa0ac403a4019955e0064027405b828e583a027c137009e0044544838511da29b403f8a91042a4d5412c87ef04421f4436798c3316a516c555404f802217ec26385630dae512c95893b315120d4c5488aa1059218f4123807d00770a5c53f4019825a2aba008c34b009e0044597805b069a07040278063002200645504011869a00ec15880108077016c0088063038200661a0941906a604ac003810d022214b434086b9007630a4a308c4c802318f400c8063009e070402d834b169e06dc35693a91132468c5a98b450d764d0c8e398af2f462cec59a8ad5002201fa031c063049207ba031c01900c6178c056805b00320d2c0318b4f0d5a070402781b7008a06b403c868b097206cc20493a9113e226442592a90dca1474281854b09f62cea0d9c34b009e2cba03cc01906962d3c356804f00f106b61a5806303822d12056c0190696018c5a781c1009e12dc5a286ad00f3206c597406380b601140888680809f016c0318079043e5064326812f009e21c409992ab0c3e06cc0d6802d03a2011450086810762589a03cc1cf00c701e402d40198032016c0318079810e07ba031c0190382016c1a5812b015a06dc0dc8079062a018c59841b98696070400c8b44836f2cbc2978b44815b00640564063857a2d3202bc11b26e5006602d8063048607041a6812b00ae34d42bb8019021a0ac200cd1cb287604bc09980f105961c4c0a380190a860ac41258681283261640d682750de21b84020842280af016c121812b239604cc3698057036e0d4c0dc424380b6018c1a682b103a30b2ca0c824330b106e6031834d15122aec0e0834d0d8e2a84557852f00f25182056c34b16a6018e02d834b0372074403f824903de2c7411d8087169a01fc1278ad506fe5b340568133028e018c96898d50439093e597807f1a52152c2b5800b1669092602d8045069a1a0408882b080c705240a3806300e10746095805a8373016c09581d103de0d2c02d81d1010e07045a2807f163a0d7c1278b2f0a5e005c2a58249334e179ca89839d30ba06e200bd2b1002e0baa127cb1d00fe17dc12492b1049b661c0234249965e14bc2a5813131aa15ac11dc101167504c6098918a83a3016c08681cf869a0ac20e0c13700b506e647a900480b7016c1a08bb280b7001c02d41b5870a5cb2085c007010d012639f861900921aa419d4049836a0114095861703aa1cfc291870f00a2177c11381330a8a00b408583c907725ad42ba8473090a0124b1e41b58e7e01140ea822700a20ae40a381330a8a00b408583c909b61bdc0384153a372228444f88990f961f5c8e9823b2bbd021610f8647010a493cbc2414b857208f20a2d1331fa65a3c12f40f386d221440dc40c384e62ec2009c0130381018ea0c8ce900ed011606786cf03aa1a740229427029e1b3c03180c3063a5ebcc458586818750ec2f18fcb02a6439a031c0f3288a0054a1d81ee808b053c03185030d9e011436a86d70d361ce406180f309b65114923943b0bc65002061c6cf0e821ce41bf814f00ba234c6bf814a80c70514067804500c604040c44063808a033c2a886cf04421b5435c93a702022e245b881b50b62018c2e680c2836b01143678221019e15449d3810116e21b545c484b90d7222344458767105613d42778a8907aa0a7c5bb41458daa051409b8c26828b05140678045020216cc5c141458d9e0884022814503122ddc0e78b8a828b011408080cf825601fa061d2eb170d011636b8045155a04ac34e80c30e72509a061c6cf04421b5c5bd830b008a2ab436a807f06be07441bf8afb18260c2c41d80c3028a306cbb18cb316790116095824d0d9e1b5c0678045060250ec22340458dae058436a86cf0dae06d45bf8c1d15fa0d7c14e8211008906d636b86ad036a2b741b18248836b1ab436b92a315f5033e0da8a21142629140678830849b1a74c3b4249a81e0d3414e9350848f14ec84d424581c255b2121c04f05024ab211dc2130c7e0d2c11d82e284830b14c1a4045808a1a1c95141d783ae005205ac0b502c908fe614867f182508f6c5a8038837707740dd423987ca425a11bcc39156a26ac0d140b9836202e20d4c4fd035215d2022c65f0d965e62004c009008902260048088846700245ed423180120df2115c009051d026e004809a8453002411b422380121dc210cc00911bd085e0048848841f0024411420d8012317a105c00915d5082600498e483fb0024c5541f98012134a025c009009507de00486de83eb00246ea41f3801266b20f8c009336507be00498a883d300245f241e780122d920f1c009162d077e004938083bb002456241db80124e1a0ecc00926d9075e004875483ab00243ad41d3801230f20e6c009136d)))) (q (q (ReplayFast.packedGroup 6 0x13412e8021027201b46bf8381294a332400a807f023666bc15c80450042021c96c87b900ba15ac00086fe80bb635400883030311013602e804d012204ac03f8081063a178c042858a810304dc2ba405d809a0084048825d008a6274095927d01320c741528039294a332403f85e30101013601080750596011434080910042097406d80f7009a01fc09b805d0cda04e438996650e62260a02ec5752786093402e40a180220d42048c021000e097421a937b00420c7403f85e3012202849e18ea281230554c128b34810b01fc12e94bf330e3a8c01c80a1014501de0e8808680eb09740814073a83201da035c1b7030501a6356823080cf132411c4055802226ea028c0111911010e0a0989e80670cf4141400f8066003a010c0751766008402180ad03461c4c165943b0c060bc400a99b9033e07545c586dd0dd601a433186f500a2130c02a8133245200b405c8067012203ac62d88a107764cd42cb40678086005403580730e7e019c2a88c1280cf3d2c8969137020203fc062402180d600841af8b8a80432d340568c4d008601d40d186b500ce227c3eb80d5015222943ff88992552212c450881700d601cc5d98b8b06060b14a768241239a0e8c0cf817d02fe07b40108bdd081203b43ba977328f608844878bc12562351404298b480430084043823681ab068c35a80730a5e2f745d98021010e2e2ca3e94ec80cf010c0d180670e3102a65c5947f00d501d6039806b064e010c0a781a3171602a4a2892e100ce229401e80750a5e00845ee40b7844e5da41f2812f006d02b65c5806b00e6155c056949f004222ac3b38075834601d461c40ad80d601cc2ab81a3293e49945ee40958e0a46e43bb8898812301cc0d1935b194a0252035c09100fe02b4c308b0900fe04ac03f80ad00d62ecc03981a300ce1f1c5ff40ad80fe02b4110812b09e502b6048850d015a4dba059c0f100f102b6048807f0a1a1b4c25f80f1096234a4936856d29860faa048c09100fd02565f4802118b5024603981a31826019c25c809117ba14bc04a8c4d0a9e4cbc3b488a3038102560d1807301222f742978c130972145c035823f265e1da445181a300e614bc03381c08123304c0d1802118721acc0958bb3171601cc55e81a280e72e2c048807328fe01fa048c12d185101ce614813700e602440ea98e0812305c4039c0f100f2068a033c1a30c6e175c0108c38808700440d14021804200fe2a2809080434bac01f8021099608141e5806700e6187c2a284df10da1bcc021809508a2556c06c82ad029501ce01f80b680cf00fc056802100ce187c05b40678796035c059403f8042132c975820507961914208854500ce035493d845727e219a476986a10c5500862a284cb03624bac10283cb0c8a4fc426f86a1098a00d401f927b08ae037c0398043004221b490684dc81af151463b40b78a8a02da06ac54504c202da056c3cb0159030684c9821213d02fe06080bf1d5e055c88940c19f9a396c0b18fd4817f056cc7b408b84b63f1c16d80d0801b0fdc00640819afe66ba036c06d02221b3c3a3866d13f64b9405f80392ab60fbc06a82450102022c5f68afb025603041ab8ba28117022c03f40d580da04440008c12817f01b40888c1300da044436789fb054a2bea040c0d72ad901b608886cf0e8e19b497283ef25ca01b4620811100021b3ca0492e500da0604620811100021b3c3a3866d035a187c04080d50b8202fccbc884081ab0444972806d188200040d6807f06c613ac8a640bf97fa309cbd0852d04661bfc05b93d50df502069728181188218c436787470cda2ff432886110e1e361c8a0808120d6098c134826d007219e4766887508320a242e08c268103460497286cf13f66422036c1ad02221b3c3a3866d0ca251cc2a589fb25ca02040d1815500020f5405f914100da17348db886324aa208443c8253021e035433c85ff08d609b409140d58cda1844131826720d63b342c980d4817f044436787470cda4b941f7408182221b3c3a3866d25ca0fbc04081ad0d9e1d1c33680bf17fe001c0fc40bf82221b3c07a852d017e4b9405798f3029e06b44fd83d51eda16dc0e3870320d502fe04081ad02221b3c3a3866d13f64b940008bff07aa45048c080bf25fa073c091d90920d502060d681110d9e1d1c33692e50b9a06e41ea83ef228206cc37e80010e1e1b3c33683ef0c22048c0e7906b0d4a020431d85a9207e16448ae41cf84c609b401c83c31d9903d60d681110d9e1d1c33686510c424b9407a81cf03720f541f7917c839f0fbc8be83d517fe18c40eb40f5835a1b3c3a3866d0ca218842a285d701ea073c5ff81d783ae229c5bb41f984d62cd20ebc85d24aa1d9c43c941d120e19e41298bfb166a0a6cae98aaa839f46dc42e87670383004438e40f582221b3c2e680f500021bea07ac6cf0e8e19b408881b90b9a51cc37d850301ea30a42b48bc100fd06e62e68bff000201b20d6c1110d9e1d1c33694730a9627ec97281ad00022c1c57883d5036646dc42e8863082e20842d28aef07de06e4bd0917d0a6e2c020dcc111035a000436789fb0e8e184430f815125ca2c1c3368af1036646dc42e88530ece51cc2a583d510c620842d28aef0ca218c492a88790cee125c0dc8b050a5a02da0dcd41d0d665f3c8f141b38b9a01b20d6c6cf13f62c220d0c10102c1) (q (ReplayFast.packedGroup 6 0x6240aa807f00d20674038800705920d54203804903fa624434987ef0fda1fc43ea881f0fbe1da416f8521081e027c342868b097a182c12082ff031603f4007407383960aa40ba40718aaa0672034c1890606014a033c15d00d2019c5f140038d820c2c356801105920d54957800309ca653c3ee87fb111a0bfc1d2975d03d605fc73d4069804200145cc8069009a0b2403f83590c62004403893ee80d304b4034807900c622648e980051732001c03996d315dd01e60028b990d6a001c039cacd036e081a034c06900e31ad42fc4069b0c22f3410b800517322f4c55e8b7080cf0084150806900fe04ac033406980ce04dc034998d11561d9c003815d2aae2cba034c55717a5019e5b88b9902ba02146898b2e80c312b4104914880bf05b40b7829480bb05ac0e481c50156045a00bc0170e3101661ac93f480a7001c0c140498092060a026c07f004200140c4808516d62c741ac863100971ad49fa4049968a01ec59a402d8daa0292012c16302b6396200fc085002b00840028015011200140bd808702ba021c00a813704421aec32a80050eb218cc0ce8409004a0d4c93088ad1096659c35d812f043e1c4c2e685db0ba6074c0c086472c6e566c1e48053005a0764104808d003e0a6cb024025833a1aec3588005025601fc0ef8189060e0de4080894522a6508c0b085cd0ba615e4a518232802b060c0ea80788027021c024801301e208d400a4013807e025c367808300260094128805904061c02009c04b0a8a020c367870f010e025c32680e1002602bc35e816702d26542025c5452881012601f8b49007e2d3c0348545010e176c31780490096067c2ca884710f201345a781d5002a08ac441894a809b021c04b864d2926075414d80150e5608aa025c62f169e176c01f80690a8a025c3268049033e48bc2ca884710f2012c24b941108a25fd4182952f053660145ca9823166d012e5a785db0c5e067c2ca884710f248bc0bb801d06ee194432c829b01d2621cc028ad68093176c04b825130f232a414d80a6808f1adc0e94045808a083409e8125269205aa022c2a5006b19545be8d50806307740a8810f02ca02d40c4821504de18d40798180804b193404b854504ae4d3a00bc6ad03090016095807f004a005c01a9987000a57540a8807900221cfc12d402f85a2041a00bc137006a011400b804d00fe008401c800700be009200bc021000a00bc00b80310a96001c02e4031829200c200bc04500fe01240128005005e012c0228017002a1cfc018824d0289005e0248005005e012c0228061008e152c1268016808f00941a98005008a00bccd280470bee1cfc09888f315be04042b58079035d0186002802f009601241cf8025008a00e439f807f219a00c4126968f1f6a05647464049800a00bc022804d00960544008909c808b053c067404183420622017c021005e07540a0810b0572620c03e402f826e00d4017866d0d5604ac002807f0042001c0a88adf14da2b541af8036805f009401a80cf029e001401087130216001c15c988327860cd43318575005e4ba40f780c115e100d61bf8025800a011411380cf029e009410f9419284e0b4c09b80490e8e1d3401a81d50a960174020857500e24eec15982b5053204cc0ca81fb00ce00b2020c061000a033c0129419026e1c4c0228049006a1d342a5805d284e0b4c11380410a1e060c5a28b2f288e2d22030c045000a033c09b80490e8e075436e874d0a960084030819d170626a400887ad06be0c0c07388a52ab21bd40fa87ff02fa05fc88a91110202225c1d14061804200140678025283204dc0228049006a1d1c3a6854b00ba0754a1382d3043e053c113806103120d7c181813300e65ee42ba84ad00e208240fd90e318f202f2039c56b0341018600887ad0e8622945b887ff06be0c0c08083a3179a0a6cb96807080bb2b540a88b0115de00443a140498cde19b40a88adf16022bc4008807906be155439d9112806f1ad4c22402580ba61dc1698227006e089c02e98770cde0b4c0a081d5044a1c4c0128061026e61dc169814103aa4ac43378021009203bc353804108460242030c02d0042020c76183c9027e07da02ec2b9019e053c002804d00ba424c1af8ade80bb00140108011022a0d2400381bc809b00840ee82ab007500d6113942705a6050a002c12b00fe001412e82b900c2506404392d9023604acaea9987008a023c10e8073006a01741b18ea4806b09740268061000a0ae409580350e76506408d8227284e04bc0ea80210ad60104000925901c901ceb6a805d017d0186010800704ba001415c812b2baa013439f998700fe08b408d825b064e066c04580d101421fd407d4035825e089c099802d026e011401580b70ae9001601082a5009a033c0428005006a097439f814f049a017e0f7873f06a60204100815f00be5b6c7414035809a001439f8085019e053c12e802f2d1e00c40f787a8800b033c00281e1019e053c12e80450e265a3c099812f27864f6433696d5090a1204030822700e600b40c3803502f20f240fb83390bbd001612e8979019e053c0268045004204dc0028133025e051c11392b309be00d4016833b078a0eb4310953f03521d32040c14f213e1ea40af9728809b0204a09804d254201b41c0807900fe062443d81a08123020c9a04085800e0082040c021000e) (ReplayFast.packedGroup 6 0xf45a2401b80fe05c411d4019809a01fc009803b23a21db438f8696800b003c00a8005004a0004026807f06be060c181833d2ece62443f691d30fae1fe40a883a30556043c3268097043600fc0238032802b003c00281650002013400a8067164e004403f835f0d6a555c3ca8303006e227c4528ae700761f5c3ff821b30a10056000804d01c61e54593400f82f60014000807f0c622d4c5dc86b500b1001600280b3000a05ea000c001013600640bd809b01e2006400d81bb001e001c00a8261021605440e9816503fa18bc1e940158036008c04d80f1003206ec00380670c66060c0a882a5007252940c48049279e1b1c00a98590e7a19ca00dc019013603c4013812b02ca001c00c801d025600940fe82e50311003e04d812d000e003c00d80f1004f04ac049401b8c0a183400c801d00ce102400d811e803b08b4058809b029e03c400e401b8256026c00c8c2f03260cf4b0081c8801f18142ff860d013604b40038019001e019c204840b043206fc08f8c2f06ca006c089802903260cf4163975b11221cb41b8802702320a1427f40298252026c0968019037e0864c2c81c90d3a00bc222802b0321006e00c977f0391003e04d80190036151420285ff0136001c00c810b04c2004ca08820b01e2125c255800f00520a940a84029892e00e4a52818d023a1e042588035008a0532007c6050bfe1834007867b10ee46ec20f8164801f0a940f1814d2b5e034a000c019000e00040bd8189025605940fe82e4800300a400c802d00021b54a738150800300b40148031003205440008019000a003c2a280070706539c03684d7041e079c18e83ef07965634885402d803200140078545005200c400081d5071e04b40ed800700a619bc1c181650312060c0b0819d06aa1b3425c8055282a00b40e981c3018d01560fe816102aa0fbc0c083d52219014e014801902a100c600c986102a100a60038019054a00a40028049030500a6018802904ba001c00c80f10036014c152803904ba001c02b4053802a0592014c031025a0a9412e8007003203c400d802930d65d6c1809373044100a61ab8125034e047c01499928063015401882a5000e006402f812b04ba08a40d580530395017e111825d064e08a419e895f10b205aa02ac031000e006400282a504ba0124114405392be030c0cb404982ca257c0c440318092097400c8053000a003c36a866700620a9400380190026257c0b2405380920d7412e800700a607542f1831d00ea439c00a838680a701241ae82a504ba001c00c86d101e2006c01c86ed02361bf42e68053060604b40864053824a048400986c503d20372024c25d000e00640e28173024e01240b59277115e22ac42691bb32ea5b4c03381cb00ee006a024c019000e001400780010cce072c2a2804903860e3c016402986ae085445788ab109a46eccba841f0051012610a835701f21f3c8dd841f030500a60098066804704ac4414019803202ca00ec25d012e00a434c4019825a0044002809b000e006400e8b35173e1ad43d682c71132474c2178af130c22fb455e8b76803b026c5f94019800e00140968011003a0064024889f1132229401187d723a61ffc03380970c9a2d145d486b5058e10bc580821b00662e0a024d5571689008e00288a1113e21343ef92b932ea0a6c0718b45160219bc1c1986104362e0c1488c0b06aa012200cc657000a0044382801900460aac5a28ba90d6a46e40a980cb04265844450819f184a5fbc2e6983d00cd007632b8007000a1c14206801d2aae014402a80630a5e1a0c0338b27169200fc9758a7f0b9a272200ec40d0cae001c00280110c621c14450801d00462154029805f0f8e084c536405f95ce084454840538c62103432b870510aa0014c30805315222c9c5d186b5097202545b5405384262ab453f84b90d6a17f4544401d91420074033809700a50076116884d103e205c20686570c62053c24c9975117214bc21b84390b9a0eec576846908ce152c1e79875003a19bc1c1805f2acd0076583801d2c6e2c12029c0070026193445287ff1132474c44f87d7000a0044318806130c2014a030c00700261ad432688a50ffe227c3eb80050c6201845d187c715f6086c0198b7a80c32264954840d0a9a587a029c05315be1f1c5b5405fb2a2075202dc729026e07f402740538d6a1e54573980f0065012636697de804b05ec007c025025a06240078043845e0582012c19d001e05840c480670086038c012800f03aa054408083550cde0664367800100ce01fc04d838330c6082425681551ade195c3d38007021e086c03782912152017c0c7971503ca1bd408491471b260332021c18902ca0a944af8052804b06240808165004a01fc04d815107060d54030402580ce040403f809b041212b40b28659081218cc6c6800703fa2622007c043095a0824007806900ce18cc012806500b601fc1c2804906be05946b7894f02a1016e007815102ca0a94034818900b634240f8818080cb101c204813a80b701a40218209001e12b4012805b00ce18cc0b2815502a206240ce82c9054a001c08d81fd1a56032202dc56f0e1e020c3318919307d0096c7081d5020a04b42b190fb026a01fc1c280bb21c6016c0124049839201cc0b94043801e026c0da400f801e09f40f9400f801e158c0218d2903a9003e033806530c2))) (q (ReplayFast.packedGroup 3 0x20d407e819300ee019c005809d257222e42d282af0019005600d80030e52000400c8005002a007c2bc8d2880370004020807e8033000403f8003001e22ac8dd8007000a1ca400c801b024e62440e5807700b9006e00c800100850066001800f115a1f7c00380190392047c61d81c3252a06440018729000a000403f8007023e072441a8193003e0d9c078862680330054000807f000600141b38729003e03c43139407030100560038003000201fc0fe87f302c9003ebd28188800b001400381ee800b000c394804e8007001c000807f001e01341af8015000a18c40258001003218c4026807f1256000c5a7801b00d6) (q (ReplayFast.packedGroup 2 0x4a006c00b00060024000807f00ce16145c1400b800e00240018631000201fc2d088ab0ece004400b80510a5a243c001800100fe00240d2823a8013000c004800702ca060c41a8188801304dc000807f0006003c45687df115e213440f8007000a195439480190012006c27080150392047c0e6813b1876) (ReplayFast.packedGroup 1 0x210002000c003805a8003001c005800900220014000807f00060d9c006800f04ca155c5c1400f8d6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40064 : (runProg 6 (evenMask 217) (s40064,get4 s40064 0) p40064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h32 h48 h64 h74 h77 h78 h91 h94 h96 h100 h106 h112 h120 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u75 := (R u11 Z493 11)
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have good : Claims4 f s40064 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7482 u64 64),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),Z4909,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),(R (R Z5735 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),(R Z6829 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3833,(R Z7632 u64 64),(R Z249 u14 14)⟩,⟨Z1164,Z5086,Z1164,Z1164⟩,⟨Z2018,Z5998,Z2018,Z2018⟩,⟨(R u57 Z2914 57),Z6971,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u11 Z512 11),(R Z4196 u91 91),Z7724,(R u11 Z512 11)⟩,⟨Z1394,(R (R Z5285 u48 48) u112 112),Z1394,Z1394⟩,⟨(R Z2241 u75 75),Z6378,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3102 u122 122),(R Z7083 u74 74),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4496,(R Z7832 u64 64),(R (R Z780 u14 14) u48 48)⟩,⟨Z1595,(R Z5479 u91 91),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6630,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3378,(R (R Z7171 u64 64) u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7512 u94 94),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z4957 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R Z5813 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z6864,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z301,Z3877,(R Z7650 u94 94),Z301⟩,⟨(R u32 Z1187 32),(R (R Z5131 u48 48) u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2042,Z6070,Z2042,Z2042⟩,⟨(R u121 Z2940 121),Z6990,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4256 u91 91),(R (R Z7753 u64 64) u94 94),(R u68 Z590 68)⟩,⟨(R Z1444 u91 91),(R Z5322 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2321 u13 13),(R Z6453 u94 94),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3198,(R Z7107 u74 74),Z3198,Z3198⟩⟩,⟨⟨Z882,(R (R Z4596 u48 48) u112 112),Z882,Z882⟩,⟨(R u32 Z1623 32),Z5540,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2607 u122 122),Z6722,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3428,Z7420,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,Z7554,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,Z5021,Z1102,Z1102⟩,⟨Z1961,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1961,Z1961⟩,⟨(R u53 Z2763 53),(R (R Z6891 u74 74) u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4076,Z7675,(R u4 Z339 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5184,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6134 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3003 57),Z7011,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u77 Z645 77),Z4312,(R Z7781 u64 64),(R u77 Z645 77)⟩,⟨(R u32 Z1504 32),Z5387,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2384 78),(R Z6494 u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3256,(R (R Z7127 u64 64) u74 74),Z3256,Z3256⟩⟩,⟨⟨Z916,(R (R Z4656 u48 48) u112 112),Z916,Z916⟩,⟨(R Z1736 u42 42),(R Z5583 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2659,(R Z6745 u74 74),Z2659,Z2659⟩,⟨Z3505,Z7436,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3789,(R (R Z7596 u64 64) u94 94),(R u68 Z169 68)⟩,⟨Z1132,Z5046,Z1132,Z1132⟩,⟨Z1986,(R Z5864 u120 120),Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z6940,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4134,(R (R Z7696 u64 64) u94 94),(R u68 Z377 68)⟩,⟨Z1308,(R Z5217 u91 91),Z1308,Z1308⟩,⟨Z2189,Z6318,Z2189,Z2189⟩,⟨(R Z3073 u64 64),(R Z7033 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u11 Z724 11),Z4376,Z7805,(R u11 Z724 11)⟩,⟨(R u32 Z1560 32),Z5411,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2438,(R Z6557 u94 94),Z2438,Z2438⟩,⟨Z3321,(R Z7150 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R Z969 u91 91),(R Z4694 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1802,(R (R Z5691 u48 48) u112 112),Z1802,Z1802⟩,⟨Z2680,Z6800,Z2680,Z2680⟩,⟨Z3577,Z7461,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3637,(R Z7487 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),Z4916,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z5752,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),Z6836,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3854,Z7637,(R Z254 u14 14)⟩,⟨Z1169,(R (R (R Z5095 u48 48) u91 91) u112 112),Z1169,Z1169⟩,⟨Z2023,Z6022,Z2023,Z2023⟩,⟨(R u57 Z2920 57),Z6976,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4220,(R Z7731 u64 64),Z546⟩,⟨(R u32 Z1399 32),(R (R (R Z5294 u48 48) u112 112) u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2266 u42 42),(R Z6398 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7089 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z811,Z4506,Z7837,Z811⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5489 u48 48) u91 91) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6650 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,Z7400,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7525 u94 94),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R Z4972 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1929,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1929,Z1929⟩,⟨(R u117 Z2751 117),Z6872,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z306 u3 3),Z3881,Z7654,(R Z306 u3 3)⟩,⟨Z1195,Z5136,Z1195,Z1195⟩,⟨(R Z2056 u48 48),Z6086,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2944 121),(R Z6995 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z4284,(R Z7757 u94 94),(R u78 (R u77 Z627 77) 78)⟩,⟨Z1449,(R Z5336 u120 120),Z1449,Z1449⟩,⟨(R u77 Z2336 77),Z6466,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3211,(R Z7111 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z889,(R (R Z4621 u48 48) u112 112),Z889,Z889⟩,⟨Z1659,(R (R Z5559 u48 48) u112 112),Z1659,Z1659⟩,⟨(R Z2611 u122 122),Z6728,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3471,(R Z7424 u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3745,(R Z7568 u94 94),(R u4 Z154 4)⟩,⟨Z1114,Z5028,Z1114,Z1114⟩,⟨Z1966,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1966,Z1966⟩,⟨(R u117 Z2787 117),(R Z6895 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4096 u48 48) u112 112),Z7680,(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5192,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z6154 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),Z7016,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),(R Z4340 u91 91),(R Z7786 u64 64),(R u78 (R u77 Z687 77) 78)⟩,⟨(R u32 Z1511 32),(R (R Z5397 u48 48) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u78 Z2394 78),Z6510,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3260,(R (R Z7132 u74 74) u94 94),Z3260,Z3260⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z4664 u48 48) u112 112),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u106 Z1746 106),(R Z5659 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2663,Z6780,Z2663,Z2663⟩,⟨Z3530,Z7442,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3799,Z7613,(R u1 Z176 1)⟩,⟨Z1140,(R Z5058 u91 91),Z1140,Z1140⟩,⟨Z2001,(R Z5869 u120 120),Z2001,Z2001⟩,⟨(R u117 Z2844 117),Z6944,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,Z4148,Z7705,Z387⟩,⟨Z1316,(R Z5231 u120 120),Z1316,Z1316⟩,⟨(R u11 Z2196 11),Z6334,(R u11 Z2196 11),(R u11 Z2196 11)⟩,⟨Z3084,(R Z7069 u74 74),Z3084,Z3084⟩⟩,⟨⟨(R u77 Z735 77),Z4398,Z7812,(R u77 Z735 77)⟩,⟨Z1564,(R Z5419 u91 91),Z1564,Z1564⟩,⟨Z2443,(R (R Z6566 u64 64) u94 94),Z2443,Z2443⟩,⟨Z3337,(R Z7155 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z978 4),Z4704,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1813 u100 100),(R Z5704 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2694,(R Z6805 u64 64),Z2694,Z2694⟩,⟨Z3589,Z7466,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7501,(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z4923,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),(R (R Z5797 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),(R Z6842 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z264,Z3861,(R Z7642 u64 64),Z264⟩,⟨Z1177,(R (R Z5108 u48 48) u112 112),Z1177,Z1177⟩,⟨Z2027,Z6042,Z2027,Z2027⟩,⟨(R u57 Z2927 57),Z6980,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u11 (R u4 Z555 4) 11),Z4234,(R Z7736 u94 94),(R u11 (R u4 Z555 4) 11)⟩,⟨(R u32 Z1407 32),Z5305,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2278,(R Z6410 u94 94),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7094 u64 64) u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4525 u48 48) u112 112),(R Z7845 u64 64),(R u65 Z840 65)⟩,⟨(R u32 Z1608 32),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2576,(R Z6672 u64 64),Z2576,Z2576⟩,⟨Z3415,Z7405,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,Z7533,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R Z4998 u120 120),Z1087,Z1087⟩,⟨Z1937,Z5830,Z1937,Z1937⟩,⟨(R u53 Z2755 53),Z6878,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z327,Z3885,Z7662,Z327⟩,⟨(R u32 Z1202 32),Z5170,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6100 u64 64),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2950 57),(R Z6999 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z4290,(R (R Z7762 u64 64) u94 94),(R u78 (R u77 Z632 77) 78)⟩,⟨(R Z1472 u13 13),(R Z5359 u120 120),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6478,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3235 u64 64),(R Z7115 u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z899,Z4632,Z899,Z899⟩,⟨(R u65 Z1694 65),(R (R Z5567 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z6734 u74 74),Z2635,Z2635⟩,⟨Z3489,Z7428,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u3 3) 4),Z3775,(R Z7577 u64 64),(R u4 (R Z158 u3 3) 4)⟩,⟨(R Z1123 u94 94),(R (R Z5036 u48 48) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1972,(R (R Z5851 u48 48) u112 112),Z1972,Z1972⟩,⟨Z2806,(R (R Z6900 u64 64) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),Z4110,(R Z7684 u64 64),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),Z5199,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2164 106),(R (R Z6168 u64 64) u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3027 121),Z7023,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u11 Z710 11),(R Z4352 u91 91),(R Z7793 u64 64),(R u11 Z710 11)⟩,⟨(R Z1525 u14 14),(R (R Z5401 u48 48) u112 112),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2414,(R Z6534 u94 94),Z2414,Z2414⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7138 u74 74),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z4670 u48 48) u112 112),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1770,Z5678,Z1770,Z1770⟩,⟨Z2668,Z6786,Z2668,Z2668⟩,⟨Z3540,(R Z7448 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z3809,Z7621,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1153,Z5070,Z1153,Z1153⟩,⟨Z2007,(R Z5958 u74 74),Z2007,Z2007⟩,⟨(R u117 Z2848 117),Z6953,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4164 u48 48) u112 112),Z7712,(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z5261 u48 48) u112 112),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2220,(R Z6348 u64 64),Z2220,Z2220⟩,⟨Z3088,(R Z7073 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R u77 Z745 77),Z4414,Z7818,(R u77 Z745 77)⟩,⟨Z1568,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1568,Z1568⟩,⟨Z2447,Z6578,Z2447,Z2447⟩,⟨Z3352,(R Z7159 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z986 4),(R Z4716 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5724,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z6819 u94 94),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,⟨Z3595,Z7472,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7508,(R u65 Z24 65)⟩,⟨Z1044,Z4951,Z1044,Z1044⟩,⟨(R u117 Z1909 117),(R (R Z5801 u48 48) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),Z6857,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z277,Z3873,(R Z7646 u94 94),Z277⟩,⟨Z1181,Z5114,Z1181,Z1181⟩,⟨Z2033,Z6058,Z2033,Z2033⟩,⟨(R u121 Z2936 121),Z6984,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4242,(R Z7742 u94 94),(R u4 Z563 4)⟩,⟨Z1436,Z5312,Z1436,Z1436⟩,⟨Z2316,Z6442,Z2316,Z2316⟩,⟨(R Z3180 u64 64),(R Z7098 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4538 u120 120),(R Z7851 u64 64),(R u65 Z851 65)⟩,⟨(R u32 Z1614 32),(R (R Z5525 u48 48) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2598,(R Z6713 u74 74),Z2598,Z2598⟩,⟨Z3422,Z7412,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3732,Z7546,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1097,Z5007,Z1097,Z1097⟩,⟨Z1948,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1948,Z1948⟩,⟨(R u53 Z2759 53),(R Z6886 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z332,(R Z4062 u91 91),Z7669,Z332⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5176 u48 48) u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),(R Z6122 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,Z7005,Z2999,Z2999⟩⟩,⟨⟨(R u77 Z637 77),Z4302,(R (R Z7767 u64 64) u94 94),(R u77 Z637 77)⟩,⟨(R u77 Z1490 77),Z5371,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u106 Z2380 106),(R Z6490 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3244,(R Z7119 u74 74),Z3244,Z3244⟩⟩,⟨⟨Z911,Z4644,Z911,Z911⟩,⟨Z1706,(R (R Z5571 u48 48) u112 112),Z1706,Z1706⟩,⟨Z2647,(R Z6740 u74 74),Z2647,Z2647⟩,⟨Z3498,Z7432,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,(R Z7587 u64 64),(R u68 Z164 68)⟩,⟨(R Z1127 u94 94),(R (R Z5040 u48 48) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1976,(R Z5858 u120 120),Z1976,Z1976⟩,⟨(R u53 Z2810 53),Z6935,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4124,(R Z7689 u94 94),(R u68 Z367 68)⟩,⟨Z1299,Z5206,Z1299,Z1299⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6306,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u121 Z3039 121),Z7028,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z714,(R Z4360 u91 91),Z7800,Z714⟩,⟨(R u32 Z1556 32),Z5406,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2418,(R Z6545 u94 94),Z2418,Z2418⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7143 u74 74),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z964 u91 91),Z4682,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1788 u3 3),(R (R Z5687 u48 48) u112 112),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2674,Z6791,Z2674,Z2674⟩,⟨Z3568,(R (R Z7452 u64 64) u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3828,Z7627,(R u65 Z214 65)⟩,⟨Z1160,Z5074,Z1160,Z1160⟩,⟨Z2011,Z5982,Z2011,Z2011⟩,⟨(R Z2881 u64 64),Z6959,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4178,Z7719,(R (R Z465 u14 14) u42 42)⟩,⟨(R u11 Z1347 11),Z5266,(R u11 Z1347 11),(R u11 Z1347 11)⟩,⟨(R Z2237 u75 75),(R Z6361 u94 94),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3098,(R Z7077 u74 74),Z3098,Z3098⟩⟩,⟨⟨(R Z756 u75 75),(R (R Z4486 u48 48) u112 112),(R Z7826 u64 64),(R Z756 u75 75)⟩,⟨Z1572,(R Z5462 u91 91),Z1572,Z1572⟩,⟨(R Z2451 u112 112),Z6610,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3359,(R Z7164 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z999 68),Z4732,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z5731,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6824,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3614,Z7477,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,Z7483,(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),Z4910,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R (R Z5736 u48 48) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),Z6831,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3835,(R Z7633 u94 94),(R Z250 u14 14)⟩,⟨Z1165,Z5087,Z1165,Z1165⟩,⟨Z2020,Z6002,Z2020,Z2020⟩,⟨(R u57 Z2916 57),(R Z6972 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u11 (R Z514 u3 3) 11),Z4198,(R Z7726 u64 64),(R u11 (R Z514 u3 3) 11)⟩,⟨(R u32 Z1395 32),Z5290,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2242,Z6379,Z2242,Z2242⟩,⟨(R Z3104 u122 122),(R Z7084 u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4498 u120 120),Z7834,(R u78 Z785 78)⟩,⟨Z1599,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1599,Z1599⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6642,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,(R (R Z7172 u64 64) u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,Z7516,(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1919,Z5816,Z1919,Z1919⟩,⟨(R u117 Z2747 117),(R Z6868 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z302 u3 3),Z3878,(R (R Z7651 u64 64) u94 94),(R Z302 u3 3)⟩,⟨(R u32 Z1190 32),Z5133,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2046,Z6074,Z2046,Z2046⟩,⟨(R u121 Z2941 121),(R Z6991 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4260,(R Z7754 u94 94),(R u68 Z592 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5323 u91 91) u120 120),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u77 Z2325 77),(R Z6454 u94 94),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R Z3205 u122 122),(R (R Z7108 u74 74) u94 94),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z885,(R Z4606 u120 120),Z885,Z885⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5552 u48 48) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2608 u122 122),Z6724,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3430,Z7421,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,Z7555,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R (R Z5022 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1962,(R (R Z5844 u48 48) u112 112),Z1962,Z1962⟩,⟨(R u117 Z2784 117),(R Z6892 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4080,Z7676,(R u4 Z340 4)⟩,⟨Z1235,Z5186,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6138 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3010 57),Z7013,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u77 Z651 77),(R Z4314 u91 91),Z7782,(R u77 Z651 77)⟩,⟨Z1505,Z5388,Z1505,Z1505⟩,⟨(R u106 Z2391 106),Z6498,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3257,(R (R Z7128 u74 74) u94 94),Z3257,Z3257⟩⟩,⟨⟨Z917,(R (R (R Z4658 u48 48) u112 112) u120 120),Z917,Z917⟩,⟨(R Z1738 u42 42),Z5585,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2660,(R Z6746 u74 74),Z2660,Z2660⟩,⟨Z3521,Z7437,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3791,Z7599,(R u68 Z171 68)⟩,⟨Z1134,Z5048,Z1134,Z1134⟩,⟨Z1995,(R Z5865 u120 120),Z1995,Z1995⟩,⟨(R u53 Z2821 53),Z6941,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4136,Z7699,(R u68 Z378 68)⟩,⟨Z1310,(R (R Z5218 u91 91) u120 120),Z1310,Z1310⟩,⟨Z2191,Z6322,Z2191,Z2191⟩,⟨(R Z3074 u64 64),(R Z7035 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z725,Z4392,Z7806,Z725⟩,⟨(R u32 Z1561 32),(R Z5414 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2439,(R Z6561 u94 94),Z2439,Z2439⟩,⟨Z3323,(R (R Z7151 u64 64) u74 74),Z3323,Z3323⟩⟩,⟨⟨Z970,(R Z4696 u120 120),Z970,Z970⟩,⟨Z1803,(R (R Z5692 u48 48) u112 112),Z1803,Z1803⟩,⟨Z2683,Z6801,Z2683,Z2683⟩,⟨Z3579,Z7462,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R Z7488 u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z4919,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1881 53),(R (R Z5789 u48 48) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2732 53),Z6837,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3858,Z7638,(R u78 Z256 78)⟩,⟨Z1172,(R (R Z5098 u91 91) u120 120),Z1172,Z1172⟩,⟨Z2024,(R Z6026 u64 64),Z2024,Z2024⟩,⟨(R u57 Z2921 57),Z6977,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u11 (R u4 Z548 4) 11),(R (R Z4226 u48 48) u112 112),(R Z7732 u64 64),(R u11 (R u4 Z548 4) 11)⟩,⟨(R u32 Z1401 32),(R (R Z5295 u48 48) u112 112),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6402,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7090 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4508,(R Z7839 u64 64),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6666,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3386,(R Z7401 u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R Z7527 u94 94),(R u65 Z33 65)⟩,⟨Z1070,(R Z4975 u120 120),Z1070,Z1070⟩,⟨Z1931,(R (R Z5820 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u117 Z2752 117),(R Z6873 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z315,Z3882,Z7658,Z315⟩,⟨(R u32 Z1197 32),(R (R Z5141 u48 48) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2060,Z6090,Z2060,Z2060⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6996 u94 94),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R Z4285 u48 48) u112 112),(R (R Z7758 u64 64) u94 94),(R u78 (R u77 Z628 77) 78)⟩,⟨Z1469,Z5338,Z1469,Z1469⟩,⟨Z2342,Z6469,Z2342,Z2342⟩,⟨(R Z3232 u64 64),(R Z7112 u74 74),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z890,(R (R Z4622 u48 48) u112 112),Z890,Z890⟩,⟨(R u1 Z1663 1),(R Z5562 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6729,Z2613,Z2613⟩,⟨Z3472,Z7425,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3749,Z7572,(R u4 Z155 4)⟩,⟨Z1115,(R (R Z5029 u48 48) u112 112),Z1115,Z1115⟩,⟨Z1968,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1968,Z1968⟩,⟨(R u117 Z2788 117),(R Z6896 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4104,(R Z7681 u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R Z5193 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),(R Z6158 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),Z7017,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4342 u48 48) u91 91) u112 112),Z7789,(R u78 Z693 78)⟩,⟨(R u32 Z1513 32),(R (R Z5398 u48 48) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2401,Z6526,Z2401,Z2401⟩,⟨Z3261,(R (R Z7134 u74 74) u94 94),Z3261,Z3261⟩⟩,⟨⟨(R Z940 u3 3),(R (R Z4665 u48 48) u112 112),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u106 Z1755 106),Z5661,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2665,Z6781,Z2665,Z2665⟩,⟨Z3531,(R Z7443 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3801,(R Z7617 u64 64),(R u1 Z182 1)⟩,⟨Z1143,Z5059,Z1143,Z1143⟩,⟨Z2003,(R Z5871 u120 120),Z2003,Z2003⟩,⟨(R u117 Z2845 117),(R Z6945 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u11 (R u1 Z389 1) 11),Z4160,Z7706,(R u11 (R u1 Z389 1) 11)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5233,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u11 Z2198 11),Z6338,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨Z3085,(R Z7070 u74 74),Z3085,Z3085⟩⟩,⟨⟨Z739,Z4402,(R Z7814 u64 64),Z739⟩,⟨Z1565,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1565,Z1565⟩,⟨Z2444,(R (R Z6568 u64 64) u94 94),Z2444,Z2444⟩,⟨Z3339,(R Z7156 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z980 4),Z4706,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1814 u100 100),Z5717,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2701,Z6806,Z2701,Z2701⟩,⟨Z3591,(R Z7467 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7502 u94 94),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z4928,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),(R Z6846 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3862,(R Z7643 u94 94),(R u78 Z268 78)⟩,⟨Z1178,(R Z5111 u120 120),Z1178,Z1178⟩,⟨Z2028,Z6046,Z2028,Z2028⟩,⟨(R u57 Z2928 57),(R Z6981 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4236,(R Z7738 u94 94),(R u4 Z557 4)⟩,⟨(R u32 Z1412 32),(R Z5308 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u106 Z2284 106),Z6418,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7095 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4526 u48 48) u112 112),(R Z7847 u64 64),(R u65 Z843 65)⟩,⟨(R u32 Z1609 32),(R Z5494 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2581,Z6702,Z2581,Z2581⟩,⟨Z3417,Z7409,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,Z7540,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z5003,Z1088,Z1088⟩,⟨Z1939,(R Z5833 u120 120),Z1939,Z1939⟩,⟨(R u53 Z2756 53),(R Z6880 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z328,Z3886,Z7663,Z328⟩,⟨Z1209,(R (R Z5172 u48 48) u112 112),Z1209,Z1209⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6110 u74 74),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2951 57),(R (R Z7000 u64 64) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z4292,(R Z7763 u94 94),(R u78 (R u77 Z633 77) 78)⟩,⟨(R Z1473 u13 13),Z5361,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6482,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3237,(R Z7116 u74 74),Z3237,Z3237⟩⟩,⟨⟨Z901,(R Z4634 u120 120),Z901,Z901⟩,⟨(R u65 Z1698 65),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,(R Z6736 u74 74),Z2639,Z2639⟩,⟨Z3491,Z7429,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3776,Z7582,(R u68 Z160 68)⟩,⟨(R Z1124 u94 94),(R (R Z5037 u48 48) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1973,(R (R Z5852 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u53 Z2807 53),Z6932,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4114,(R Z7686 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),Z5200,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2167 106),Z6294,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3028 121),Z7024,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u11 Z711 11),(R (R Z4354 u91 91) u120 120),(R Z7795 u64 64),(R u11 Z711 11)⟩,⟨Z1553,(R (R Z5402 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2415,(R Z6537 u94 94),Z2415,Z2415⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7139 u74 74),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z947,(R (R Z4672 u48 48) u112 112),Z947,Z947⟩,⟨Z1773,(R (R Z5680 u48 48) u112 112),Z1773,Z1773⟩,⟨Z2671,Z6787,Z2671,Z2671⟩,⟨Z3543,(R Z7449 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3823,(R Z7622 u64 64),(R u65 Z207 65)⟩,⟨Z1155,Z5071,Z1155,Z1155⟩,⟨Z2008,Z5970,Z2008,Z2008⟩,⟨Z2866,Z6954,Z2866,Z2866⟩⟩,⟨⟨(R Z461 u14 14),Z4166,Z7715,(R Z461 u14 14)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5262,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2223,Z6350,Z2223,Z2223⟩,⟨Z3095,(R Z7074 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u77 Z746 77),Z4416,Z7820,(R u77 Z746 77)⟩,⟨Z1569,(R (R Z5450 u91 91) u120 120),Z1569,Z1569⟩,⟨(R Z2448 u112 112),(R Z6598 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3353,(R Z7160 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z987 4),(R Z4718 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R (R Z5725 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2716 u100 100),Z6821,(R Z2716 u100 100),(R Z2716 u100 100)⟩,⟨Z3596,(R Z7473 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7509,(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z4952 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),Z5802,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),Z6860,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,Z3874,(R Z7647 u94 94),Z281⟩,⟨Z1182,Z5127,Z1182,Z1182⟩,⟨Z2034,(R Z6061 u94 94),Z2034,Z2034⟩,⟨(R u121 Z2937 121),Z6985,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4246,(R (R Z7747 u64 64) u94 94),(R u4 Z564 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5318 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2318 u13 13),(R Z6446 u64 64),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3181 u64 64),(R Z7101 u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4540 u120 120),(R Z7852 u64 64),(R u65 Z854 65)⟩,⟨(R u32 Z1617 32),(R Z5528 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2599,Z6716,Z2599,Z2599⟩,⟨Z3424,Z7415,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,Z7547,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,Z5009,Z1098,Z1098⟩,⟨Z1951,(R (R Z5840 u48 48) u112 112),Z1951,Z1951⟩,⟨(R u53 Z2760 53),(R Z6887 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z333,(R Z4064 u91 91),(R Z7672 u64 64),Z333⟩,⟨(R Z1231 u120 120),(R (R Z5177 u48 48) u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2100 57),(R Z6126 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3000 57),(R Z7008 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u77 Z639 77),Z4306,(R (R Z7768 u64 64) u94 94),(R u77 Z639 77)⟩,⟨(R Z1495 u94 94),(R (R Z5383 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6491 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3245,(R Z7120 u74 74),Z3245,Z3245⟩⟩,⟨⟨Z913,(R (R Z4650 u48 48) u112 112),Z913,Z913⟩,⟨Z1712,(R Z5573 u120 120),Z1712,Z1712⟩,⟨Z2648,(R Z6741 u74 74),Z2648,Z2648⟩,⟨Z3500,(R Z7433 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,(R Z7591 u94 94),(R u68 Z165 68)⟩,⟨(R Z1128 u94 94),(R (R Z5041 u48 48) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,(R Z5859 u120 120),Z1977,Z1977⟩,⟨(R u53 Z2817 53),(R Z6936 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4126,(R Z7691 u94 94),(R u68 Z371 68)⟩,⟨Z1300,(R Z5208 u91 91),Z1300,Z1300⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6309 u94 94),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R Z3050 u91 91),Z7029,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z715,(R Z4362 u91 91),Z7801,Z715⟩,⟨(R u32 Z1557 32),Z5407,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2419,(R Z6546 u94 94),Z2419,Z2419⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z7144 u64 64) u74 74),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z966,Z4686,Z966,Z966⟩,⟨(R Z1789 u3 3),(R (R Z5688 u48 48) u112 112),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2677,(R Z6792 u64 64),Z2677,Z2677⟩,⟨Z3570,Z7455,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),Z3829,Z7628,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1161,Z5076,Z1161,Z1161⟩,⟨Z2012,Z5986,Z2012,Z2012⟩,⟨(R Z2883 u64 64),Z6965,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4182,Z7720,(R (R Z466 u14 14) u42 42)⟩,⟨(R u11 Z1349 11),(R (R Z5278 u48 48) u112 112),(R u11 Z1349 11),(R u11 Z1349 11)⟩,⟨(R Z2238 u75 75),(R Z6362 u94 94),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3099 u122 122),(R Z7079 u74 74),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z758,(R (R Z4488 u48 48) u112 112),Z7827,Z758⟩,⟨Z1573,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1573,Z1573⟩,⟨(R Z2452 u112 112),Z6618,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3373,(R Z7165 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1002 68),Z4904,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R (R Z5732 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),Z6825,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3615,(R Z7478 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z7485 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z4912,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R (R Z5737 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z6832,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z251,Z3837,Z7634,Z251⟩,⟨Z1166,(R Z5088 u91 91),Z1166,Z1166⟩,⟨Z2021,Z6006,Z2021,Z2021⟩,⟨(R u57 Z2917 57),Z6973,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u11 (R Z515 u3 3) 11),Z4200,(R Z7729 u64 64),(R u11 (R Z515 u3 3) 11)⟩,⟨Z1396,(R (R Z5292 u48 48) u112 112),Z1396,Z1396⟩,⟨(R (R Z2264 u42 42) u48 48),Z6390,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7085 u74 74) u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z786 78),Z4502,Z7835,(R u78 Z786 78)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5486 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,Z7398,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7520,(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R Z4963 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,(R (R Z5817 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6869,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z303 u3 3),Z3879,Z7652,(R Z303 u3 3)⟩,⟨(R u32 Z1191 32),(R Z5134 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2052 u48 48),Z6077,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2942 121),(R Z6992 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z595 u74 74) u75 75),Z4266,(R Z7755 u94 94),(R (R Z595 u74 74) u75 75)⟩,⟨(R Z1446 u96 96),(R Z5325 u91 91),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u77 Z2330 77),(R Z6456 u94 94),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R (R Z3207 u94 94) u122 122),(R Z7109 u74 74),(R (R Z3207 u94 94) u122 122),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨Z887,(R Z4608 u120 120),Z887,Z887⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5555 u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2609,Z6725,Z2609,Z2609⟩,⟨Z3469,(R Z7422 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3741,(R Z7556 u64 64),(R u4 Z152 4)⟩,⟨Z1105,Z5026,Z1105,Z1105⟩,⟨Z1963,(R (R Z5845 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u117 Z2785 117),(R Z6893 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4092,(R Z7677 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z5188 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6142 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3011 57),Z7014,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R Z4322 u91 91),Z7783,(R u78 (R u77 Z680 77) 78)⟩,⟨Z1507,(R (R Z5390 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6502,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3258,(R (R Z7129 u74 74) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z922,(R (R (R Z4660 u48 48) u112 112) u120 120),Z922,Z922⟩,⟨(R u106 Z1743 106),Z5586,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2661,(R (R Z6747 u64 64) u74 74),Z2661,Z2661⟩,⟨Z3527,Z7438,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3792,(R Z7604 u64 64),(R (R u68 Z174 68) u100 100)⟩,⟨Z1135,Z5056,Z1135,Z1135⟩,⟨Z1998,Z5866,Z1998,Z1998⟩,⟨(R u53 Z2822 53),Z6942,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4142,Z7703,(R u68 Z379 68)⟩,⟨Z1311,(R Z5220 u91 91),Z1311,Z1311⟩,⟨(R u11 Z2193 11),Z6326,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R Z3075 u64 64),(R Z7036 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u77 Z733 77),(R (R Z4394 u48 48) u112 112),(R Z7807 u64 64),(R u77 Z733 77)⟩,⟨(R u32 Z1562 32),Z5415,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2441,(R Z6562 u94 94),Z2441,Z2441⟩,⟨Z3325,(R Z7152 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z973 4),Z4700,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z5696,Z1805,Z1805⟩,⟨Z2684,Z6803,Z2684,Z2684⟩,⟨Z3585,Z7463,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,Z7495,(R u1 Z17 1)⟩,⟨Z1018,Z4920,Z1018,Z1018⟩,⟨(R u53 Z1885 53),Z5795,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),(R Z6838 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3859,Z7640,(R u78 Z262 78)⟩,⟨Z1174,(R Z5101 u91 91),Z1174,Z1174⟩,⟨Z2025,(R Z6028 u64 64),Z2025,Z2025⟩,⟨(R u57 Z2922 57),Z6978,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u11 (R u4 Z551 4) 11),(R (R Z4228 u48 48) u112 112),(R Z7734 u94 94),(R u11 (R u4 Z551 4) 11)⟩,⟨Z1403,(R (R Z5296 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u106 Z2271 106),Z6406,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7092 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4520,(R Z7841 u64 64),(R u1 Z823 1)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5491 u48 48) u91 91) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2560,(R Z6669 u64 64),Z2560,Z2560⟩,⟨Z3412,Z7403,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7529 u94 94),(R u65 Z34 65)⟩,⟨Z1076,Z4977,Z1076,Z1076⟩,⟨Z1933,(R (R Z5821 u48 48) u112 112),Z1933,Z1933⟩,⟨Z2753,Z6876,Z2753,Z2753⟩⟩,⟨⟨Z317,Z3883,(R Z7659 u64 64),Z317⟩,⟨Z1198,(R (R Z5158 u48 48) u112 112),Z1198,Z1198⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6094,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2947 57),(R Z6997 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R (R Z4286 u48 48) u112 112),(R Z7760 u94 94),(R u78 (R u77 Z629 77) 78)⟩,⟨(R Z1470 u13 13),Z5339,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2348,Z6470,Z2348,Z2348⟩,⟨(R Z3233 u64 64),(R Z7113 u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z895,(R (R Z4624 u48 48) u112 112),Z895,Z895⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z6730 u64 64),Z2623,Z2623⟩,⟨Z3475,Z7426,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,Z7573,(R u4 Z156 4)⟩,⟨Z1118,Z5034,Z1118,Z1118⟩,⟨Z1969,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1969,Z1969⟩,⟨(R u117 Z2789 117),(R Z6898 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4106 u120 120),Z7682,(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z5196,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z6162 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3015 57),(R Z7021 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R (R Z4344 u48 48) u91 91) u112 112),(R Z7790 u64 64),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u32 Z1515 32),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2412,(R Z6530 u64 64),Z2412,Z2412⟩,⟨Z3263,(R (R Z7135 u74 74) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z4666 u48 48) u112 112),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1761 u100 100),(R (R Z5673 u48 48) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2666,Z6782,Z2666,Z2666⟩,⟨Z3534,(R Z7444 u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3803,Z7619,(R u1 Z187 1)⟩,⟨Z1146,(R (R Z5066 u48 48) u112 112),Z1146,Z1146⟩,⟨Z2004,(R Z5914 u94 94),Z2004,Z2004⟩,⟨(R u117 Z2846 117),Z6947,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4161 u48 48) u112 112),Z7710,(R u1 Z396 1)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z5234,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u11 Z2207 11),Z6342,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨Z3086,(R Z7071 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z740,(R Z4406 u120 120),(R Z7816 u64 64),Z740⟩,⟨Z1566,(R (R Z5427 u91 91) u120 120),Z1566,Z1566⟩,⟨Z2445,Z6570,Z2445,Z2445⟩,⟨Z3341,(R (R Z7157 u64 64) u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z982 4),Z4708,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1815 u100 100),(R (R Z5718 u48 48) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2707,Z6812,Z2707,Z2707⟩,⟨Z3593,Z7468,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7503,(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z4930 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),(R (R Z5799 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),(R (R Z6847 u64 64) u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3866,(R Z7644 u94 94),(R u78 Z269 78)⟩,⟨Z1179,Z5112,Z1179,Z1179⟩,⟨Z2029,Z6050,Z2029,Z2029⟩,⟨(R u57 Z2929 57),(R Z6982 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4238 u120 120),(R Z7739 u94 94),(R u4 Z560 4)⟩,⟨Z1418,(R Z5309 u120 120),Z1418,Z1418⟩,⟨(R (R Z2293 u100 100) u112 112),Z6425,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3158,(R Z7096 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4528 u48 48) u112 112),(R Z7848 u64 64),(R u65 Z845 65)⟩,⟨(R u32 Z1611 32),(R Z5506 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2582,(R Z6710 u64 64),Z2582,Z2582⟩,⟨Z3418,(R Z7410 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,Z7544,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,Z5004,Z1090,Z1090⟩,⟨Z1942,Z5837,Z1942,Z1942⟩,⟨(R u53 Z2757 53),(R Z6882 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z329,Z4052,(R Z7666 u64 64),Z329⟩,⟨Z1211,(R (R (R Z5174 u48 48) u112 112) u120 120),Z1211,Z1211⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6114 u74 74),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2953 57),Z7003,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R Z4298 u120 120),(R (R Z7765 u64 64) u94 94),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u77 Z1485 77),(R (R Z5366 u48 48) u112 112),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6486,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3242,(R (R Z7117 u64 64) u74 74),Z3242,Z3242⟩⟩,⟨⟨Z903,Z4640,Z903,Z903⟩,⟨(R u65 Z1700 65),(R (R Z5569 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6737 u74 74),Z2645,Z2645⟩,⟨Z3493,Z7430,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,Z7585,(R u68 Z161 68)⟩,⟨Z1125,(R (R (R Z5038 u48 48) u112 112) u120 120),Z1125,Z1125⟩,⟨Z1974,Z5854,Z1974,Z1974⟩,⟨(R u53 Z2808 53),Z6933,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4116,(R Z7687 u64 64),(R u68 Z365 68)⟩,⟨(R Z1282 u91 91),(R (R Z5201 u48 48) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2173 106),Z6298,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3036 121),Z7025,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u11 Z712 11),(R (R Z4356 u91 91) u120 120),(R Z7796 u64 64),(R u11 Z712 11)⟩,⟨(R u32 Z1554 32),Z5403,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2416,(R Z6538 u94 94),Z2416,Z2416⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7141 u74 74),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z950,(R Z4678 u120 120),Z950,Z950⟩,⟨Z1782,(R Z5683 u120 120),Z1782,Z1782⟩,⟨Z2672,Z6788,Z2672,Z2672⟩,⟨Z3563,(R Z7450 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3826,Z7625,(R u65 Z208 65)⟩,⟨Z1157,Z5072,Z1157,Z1157⟩,⟨Z2009,Z5974,Z2009,Z2009⟩,⟨Z2878,Z6957,Z2878,Z2878⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4174 u120 120),Z7716,(R (R Z462 u14 14) u42 42)⟩,⟨Z1343,Z5263,Z1343,Z1343⟩,⟨Z2226,Z6354,Z2226,Z2226⟩,⟨Z3096,(R Z7075 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u77 Z747 77),Z4484,Z7821,(R u77 Z747 77)⟩,⟨Z1570,(R Z5452 u91 91),Z1570,Z1570⟩,⟨(R Z2449 u112 112),Z6602,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3355,(R Z7161 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z989 4),Z4724,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z5728 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2717 u100 100) u120 120),Z6822,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩,⟨Z3601,Z7474,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,Z7510,(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R Z4954 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z5808,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),(R Z6862 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z290,Z3875,(R Z7648 u94 94),Z290⟩,⟨(R u32 Z1184 32),Z5129,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2036,(R Z6062 u94 94),Z2036,Z2036⟩,⟨(R u121 Z2938 121),Z6986,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4250,(R Z7748 u94 94),(R u4 Z566 4)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5320 u48 48) u91 91) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R Z2319 u13 13),(R Z6448 u64 64),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R Z3182 u64 64),(R Z7102 u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z859,Z4548,Z859,Z859⟩,⟨(R u32 Z1618 32),Z5534,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2602,Z6719,Z2602,Z2602⟩,⟨Z3425,Z7416,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,Z7550,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,Z5010,Z1100,Z1100⟩,⟨Z1954,(R (R Z5841 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2761 53),(R Z6889 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z4066,Z7673,Z334⟩,⟨(R (R Z1232 u96 96) u120 120),Z5182,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2102 57),(R (R Z6129 u74 74) u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3001 57),Z7009,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u77 Z641 77),Z4308,Z7777,(R u77 Z641 77)⟩,⟨(R u32 Z1501 32),Z5385,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2382,(R Z6492 u64 64),Z2382,Z2382⟩,⟨Z3246,(R Z7122 u74 74),Z3246,Z3246⟩⟩,⟨⟨Z914,(R (R Z4652 u48 48) u112 112),Z914,Z914⟩,⟨(R Z1734 u42 42),Z5575,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2649,(R Z6742 u74 74),Z2649,Z2649⟩,⟨Z3501,(R Z7434 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R Z7593 u94 94),(R u68 Z166 68)⟩,⟨Z1129,Z5042,Z1129,Z1129⟩,⟨Z1982,Z5860,Z1982,Z1982⟩,⟨(R u53 Z2818 53),Z6938,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4128,(R Z7694 u94 94),(R u68 Z372 68)⟩,⟨Z1302,(R Z5213 u91 91),Z1302,Z1302⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6310 u94 94),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨Z3052,(R Z7030 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u11 Z722 11),(R Z4364 u91 91),(R Z7802 u64 64),(R u11 Z722 11)⟩,⟨(R u32 Z1558 32),(R Z5408 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2420,(R Z6549 u94 94),Z2420,Z2420⟩,⟨Z3317,(R Z7146 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z967 u91 91),Z4688,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1790 u3 3),(R (R (R Z5689 u48 48) u112 112) u120 120),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2678,Z6794,Z2678,Z2678⟩,⟨Z3574,Z7457,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),Z3830,(R Z7629 u64 64),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1162,Z5079,Z1162,Z1162⟩,⟨Z2013,(R Z5989 u94 94),Z2013,Z2013⟩,⟨(R Z2884 u64 64),Z6968,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u11 Z499 11),Z4186,Z7721,(R u11 Z499 11)⟩,⟨(R u11 Z1358 11),Z5282,(R u11 Z1358 11),(R u11 Z1358 11)⟩,⟨(R Z2239 u75 75),Z6370,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3100 u122 122),(R Z7080 u74 74),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u32 Z764 32),Z4490,(R Z7829 u64 64),(R u32 Z764 32)⟩,⟨Z1593,(R Z5476 u91 91),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6622,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,(R (R Z7166 u64 64) u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4906 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),(R (R Z5733 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2723 53),Z6827,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3617,Z7480,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3635,Z7486,(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R (R Z4914 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R Z5743 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z6833,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3841,Z7635,(R Z253 u14 14)⟩,⟨Z1167,(R Z5090 u91 91),Z1167,Z1167⟩,⟨Z2022,Z6018,Z2022,Z2022⟩,⟨(R u57 Z2918 57),Z6974,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u11 (R Z517 u3 3) 11),Z4206,Z7730,(R u11 (R Z517 u3 3) 11)⟩,⟨Z1398,(R (R Z5293 u48 48) u112 112),Z1398,Z1398⟩,⟨(R (R Z2265 u42 42) u48 48),Z6394,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7087 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4504,(R Z7836 u64 64),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5488 u48 48) u91 91) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6649 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,Z7399,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R Z7522 u94 94),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z4967,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,(R (R Z5818 u48 48) u112 112),Z1928,Z1928⟩,⟨(R u117 Z2749 117),Z6871,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z304 u3 3),Z3880,Z7653,(R Z304 u3 3)⟩,⟨(R u32 Z1193 32),Z5135,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2055 u48 48),Z6078,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2943 121),(R Z6993 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z4268,(R Z7756 u94 94),(R u78 (R u77 Z626 77) 78)⟩,⟨Z1447,(R (R Z5333 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u77 Z2334 77),Z6462,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R (R Z3209 u94 94) u122 122),(R Z7110 u74 74),(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨Z888,Z4616,Z888,Z888⟩,⟨(R (R u32 Z1630 32) u64 64),Z5557,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2610 u122 122),Z6726,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3470,Z7423,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3743,Z7567,(R u4 Z153 4)⟩,⟨Z1108,Z5027,Z1108,Z1108⟩,⟨Z1965,(R (R Z5846 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u117 Z2786 117),(R Z6894 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4094 u48 48) u112 112),Z7679,(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z5189 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),(R Z6146 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),(R Z7015 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R Z4328 u91 91),Z7785,(R u78 (R u77 Z682 77) 78)⟩,⟨Z1509,Z5395,Z1509,Z1509⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6506,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3259,(R (R Z7131 u74 74) u94 94),Z3259,Z3259⟩⟩,⟨⟨Z935,(R (R Z4662 u48 48) u112 112),Z935,Z935⟩,⟨Z1744,(R (R Z5656 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2662,Z6779,Z2662,Z2662⟩,⟨Z3528,Z7441,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z175,Z3797,Z7606,Z175⟩,⟨Z1137,Z5057,Z1137,Z1137⟩,⟨Z2000,Z5868,Z2000,Z2000⟩,⟨(R u117 Z2843 117),Z6943,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z384,Z4144,(R Z7704 u64 64),Z384⟩,⟨Z1312,(R (R Z5228 u48 48) u112 112),Z1312,Z1312⟩,⟨Z2194,Z6330,Z2194,Z2194⟩,⟨(R Z3077 u64 64),(R Z7068 u74 74),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z4396 u48 48) u112 112),Z7810,(R u77 Z734 77)⟩,⟨(R u32 Z1563 32),Z5417,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2442,(R (R Z6565 u64 64) u94 94),Z2442,Z2442⟩,⟨Z3331,(R Z7153 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z976 4),Z4702,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z5700,Z1808,Z1808⟩,⟨Z2690,Z6804,Z2690,Z2690⟩,⟨Z3586,Z7465,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3644,Z7496,(R (R u1 Z18 1) u3 3)⟩,⟨Z1023,(R Z4922 u91 91),Z1023,Z1023⟩,⟨(R u53 Z1888 53),(R (R Z5796 u48 48) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),(R Z6839 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3860,Z7641,(R u78 Z263 78)⟩,⟨Z1176,Z5103,Z1176,Z1176⟩,⟨Z2026,(R Z6030 u74 74),Z2026,Z2026⟩,⟨(R u57 Z2926 57),Z6979,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u11 (R u4 Z554 4) 11),Z4230,(R Z7735 u94 94),(R u11 (R u4 Z554 4) 11)⟩,⟨Z1404,Z5301,Z1404,Z1404⟩,⟨(R u106 Z2272 106),(R Z6409 u94 94),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7093 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4524,(R Z7842 u64 64),(R u1 Z825 1)⟩,⟨(R u32 Z1607 32),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2575,(R Z6670 u64 64),Z2575,Z2575⟩,⟨Z3413,Z7404,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R (R Z7530 u64 64) u94 94),Z35⟩,⟨Z1084,(R (R Z4995 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1935,(R (R Z5822 u48 48) u112 112),Z1935,Z1935⟩,⟨(R u53 Z2754 53),(R Z6877 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z322,Z3884,Z7661,Z322⟩,⟨(R u32 Z1200 32),(R (R Z5165 u48 48) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6098 u64 64),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2948 57),(R Z6998 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R Z4288 u48 48) u112 112),(R Z7761 u94 94),(R u78 (R u77 Z631 77) 78)⟩,⟨(R Z1471 u13 13),(R (R Z5356 u48 48) u112 112),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2356,Z6471,Z2356,Z2356⟩,⟨(R Z3234 u64 64),(R Z7114 u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z897,Z4628,Z897,Z897⟩,⟨(R u65 Z1692 65),(R (R Z5566 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z6733 u74 74),Z2634,Z2634⟩,⟨Z3488,Z7427,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,Z7576,(R u4 Z157 4)⟩,⟨Z1121,Z5035,Z1121,Z1121⟩,⟨Z1971,(R (R Z5850 u48 48) u112 112),Z1971,Z1971⟩,⟨(R Z2805 u120 120),(R Z6899 u74 74),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4108 u120 120),Z7683,(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),Z5197,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2163 106),(R (R Z6166 u64 64) u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z3026 121),Z7022,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z705,(R Z4346 u91 91),Z7791,Z705⟩,⟨Z1518,(R (R Z5400 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2413,(R Z6533 u94 94),Z2413,Z2413⟩,⟨Z3291,(R (R (R Z7136 u64 64) u74 74) u94 94),Z3291,Z3291⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z4668 u48 48) u112 112),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1765,(R Z5676 u120 120),Z1765,Z1765⟩,⟨Z2667,Z6785,Z2667,Z2667⟩,⟨Z3538,(R Z7447 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3806,Z7620,(R u65 Z202 65)⟩,⟨Z1151,(R Z5069 u120 120),Z1151,Z1151⟩,⟨Z2005,Z5954,Z2005,Z2005⟩,⟨(R u117 Z2847 117),Z6948,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4162 u48 48) u112 112),(R Z7711 u64 64),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5251 u48 48) u112 112),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2210,(R Z6346 u64 64),Z2210,Z2210⟩,⟨Z3087,(R (R Z7072 u74 74) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z741,(R Z4408 u120 120),(R Z7817 u64 64),Z741⟩,⟨Z1567,(R Z5429 u91 91),Z1567,Z1567⟩,⟨Z2446,Z6577,Z2446,Z2446⟩,⟨Z3351,(R Z7158 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z984 4),(R Z4714 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1816 u100 100),(R Z5721 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6818,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3594,Z7471,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,Z7506,(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),(R (R Z4945 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),(R (R Z5800 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),Z6852,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3868,(R Z7645 u94 94),(R u78 Z274 78)⟩,⟨Z1180,Z5113,Z1180,Z1180⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨(R u121 Z2935 121),Z6983,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4240 u120 120),(R (R Z7740 u64 64) u94 94),(R u4 Z561 4)⟩,⟨Z1435,Z5310,Z1435,Z1435⟩,⟨Z2295,Z6426,Z2295,Z2295⟩,⟨(R Z3179 u64 64),(R (R Z7097 u74 74) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4536,(R Z7850 u64 64),(R u65 Z849 65)⟩,⟨(R u32 Z1612 32),(R Z5508 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2585,(R Z6712 u64 64),Z2585,Z2585⟩,⟨Z3420,Z7411,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3730,(R Z7545 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R Z5005 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1945,(R (R Z5838 u48 48) u112 112),Z1945,Z1945⟩,⟨(R u53 Z2758 53),(R Z6883 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z330,Z4060,Z7667,Z330⟩,⟨(R Z1229 u96 96),(R (R Z5175 u48 48) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2083,(R Z6118 u74 74),Z2083,Z2083⟩,⟨(R u57 Z2955 57),Z7004,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R Z4300 u120 120),(R Z7766 u94 94),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u77 Z1487 77),Z5368,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u106 Z2379 106),(R Z6489 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3243,(R (R Z7118 u74 74) u94 94),Z3243,Z3243⟩⟩,⟨⟨Z908,Z4641,Z908,Z908⟩,⟨(R u65 Z1703 65),(R (R Z5570 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R (R Z6738 u74 74) u94 94),Z2646,Z2646⟩,⟨Z3495,Z7431,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,Z7586,(R u68 Z162 68)⟩,⟨(R Z1126 u94 94),(R (R Z5039 u48 48) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,Z5855,Z1975,Z1975⟩,⟨(R u53 Z2809 53),Z6934,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4122,(R Z7688 u94 94),(R u68 Z366 68)⟩,⟨Z1288,Z5203,Z1288,Z1288⟩,⟨(R (R u106 Z2183 106) u122 122),Z6302,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z3037 121),(R Z7026 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z713,(R Z4358 u91 91),Z7797,Z713⟩,⟨(R u32 Z1555 32),(R Z5404 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2417,(R Z6541 u94 94),Z2417,Z2417⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7142 u74 74),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z956,(R Z4680 u120 120),Z956,Z956⟩,⟨(R Z1787 u3 3),Z5685,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2673,Z6790,Z2673,Z2673⟩,⟨Z3566,(R Z7451 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z3827,(R Z7626 u64 64),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1158,(R Z5073 u91 91),Z1158,Z1158⟩,⟨Z2010,Z5978,Z2010,Z2010⟩,⟨(R Z2880 u64 64),(R Z6958 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4176 u120 120),(R Z7717 u64 64),(R Z464 u42 42)⟩,⟨Z1346,(R Z5264 u120 120),Z1346,Z1346⟩,⟨Z2232,Z6358,Z2232,Z2232⟩,⟨Z3097,(R Z7076 u74 74),Z3097,Z3097⟩⟩,⟨⟨Z751,(R (R Z4485 u48 48) u112 112),(R Z7822 u64 64),Z751⟩,⟨Z1571,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1571,Z1571⟩,⟨(R Z2450 u112 112),Z6606,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3357,(R (R Z7162 u64 64) u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z990 4),Z4730,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z5730,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2718 u100 100) u120 120),Z6823,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩,⟨Z3613,Z7476,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7511 u64 64),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z4955 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z5809,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z6863,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z296,Z3876,(R Z7649 u94 94),Z296⟩,⟨Z1186,Z5130,Z1186,Z1186⟩,⟨Z2040,Z6066,Z2040,Z2040⟩,⟨(R u121 Z2939 121),Z6989,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4254 u91 91),(R Z7752 u94 94),(R u68 Z589 68)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5321 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R Z2320 u13 13),Z6450,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3183,(R (R Z7106 u64 64) u74 74),Z3183,Z3183⟩⟩,⟨⟨Z864,(R (R Z4594 u48 48) u112 112),Z864,Z864⟩,⟨(R u32 Z1620 32),(R (R Z5535 u48 48) u112 112),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2605,Z6720,Z2605,Z2605⟩,⟨Z3427,Z7417,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,(R Z7551 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,Z5011,Z1101,Z1101⟩,⟨Z1957,(R (R Z5842 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u53 Z2762 53),(R Z6890 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4068,Z7674,(R u4 Z335 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5183 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6130 u74 74) u94 94),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3002 57),Z7010,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u77 Z644 77),Z4310,Z7778,(R u77 Z644 77)⟩,⟨(R u32 Z1502 32),(R Z5386 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u78 Z2383 78),(R Z6493 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3247,(R Z7126 u74 74),Z3247,Z3247⟩⟩,⟨⟨Z915,(R (R Z4654 u48 48) u112 112),Z915,Z915⟩,⟨Z1735,Z5576,Z1735,Z1735⟩,⟨Z2658,(R Z6743 u74 74),Z2658,Z2658⟩,⟨Z3503,Z7435,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3787,(R Z7595 u94 94),(R u68 Z168 68)⟩,⟨Z1130,Z5044,Z1130,Z1130⟩,⟨Z1984,Z5862,Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z6939,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4130 u91 91),(R Z7695 u94 94),(R u68 Z373 68)⟩,⟨Z1305,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1305,Z1305⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6314,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨Z3072,Z7031,Z3072,Z3072⟩⟩,⟨⟨(R u11 Z723 11),Z4374,Z7803,(R u11 Z723 11)⟩,⟨(R u32 Z1559 32),Z5410,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2421,(R Z6553 u94 94),Z2421,Z2421⟩,⟨Z3319,(R Z7149 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R Z968 u91 91),Z4690,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1791 u3 3),(R (R Z5690 u48 48) u112 112),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2679,Z6795,Z2679,Z2679⟩,⟨Z3575,(R Z7460 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z228,Z3831,(R Z7631 u64 64),Z228⟩,⟨Z1163,(R (R Z5081 u48 48) u112 112),Z1163,Z1163⟩,⟨Z2014,(R Z5990 u94 94),Z2014,Z2014⟩,⟨(R Z2885 u64 64),(R Z6970 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u11 Z505 11),(R Z4194 u91 91),(R Z7722 u64 64),(R u11 Z505 11)⟩,⟨Z1363,Z5283,Z1363,Z1363⟩,⟨(R Z2240 u75 75),Z6377,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3101 u122 122),(R (R Z7081 u64 64) u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u32 Z766 32),Z4492,(R Z7831 u64 64),(R u32 Z766 32)⟩,⟨Z1594,(R Z5478 u91 91),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6626 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R Z7168 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z1006 68),Z4907,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),(R Z6828 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3619,Z7481,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40064 ok40064)
