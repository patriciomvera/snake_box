import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s10616 : Store4 := (node (node (node (node (node (lf 548875) (lf 14966988943) (lf 3473791) (lf 10335027226)) (node (lf 2214731789) (lf 122060489179290) (lf 7516979252) (lf 2214731789)) (node (lf 4228128795) (lf 130857051963562) (lf 117656200675414) (lf 4228128795)) (node (lf 11585104751532957909034) (lf 3522861) (lf 936825693676109836) (lf 11585104751532957909034))) (node (node (lf 1220741) (lf 5839167571) (lf 116557158711354) (lf 393248)) (node (lf 12013723795) (lf 53332287299617) (lf 119853210615862) (lf 12013723795)) (node (lf 6375858191) (lf 811091) (lf 124804099473422) (lf 6375858191)) (node (lf 125908377247941) (lf 3211591) (lf 693632412101591054) (lf 125908377247941))) (node (node (lf 1253509) (lf 118761551593620) (lf 3892756524) (lf 15570108472)) (node (lf 1253401) (lf 1044961022799544484) (lf 117654187327546) (lf 1253401)) (node (lf 3825541157) (lf 7986667575) (lf 124805576065060) (lf 3825541157)) (node (lf 7047094345) (lf 3318163) (lf 81367618813972) (lf 7047094345))) (node (node (lf 11476787339) (lf 6510288981) (lf 95665967775790) (lf 11476787339)) (node (lf 745499) (lf 128108541542568) (lf 981896877409255500) (lf 745499)) (node (lf 96218744414351) (lf 3514795) (lf 15235530846) (lf 96218744414351)) (node (lf 14698504387) (lf 3359091) (lf 8191048005539336503318) (lf 14698504387)))) (node (node (node (lf 1204359) (lf 999913480043151502) (lf 8925921324) (lf 10335158298)) (node (lf 5436088337) (lf 69825498701915) (lf 112155286782006) (lf 5436088337)) (node (lf 6375612439) (lf 7315693613) (lf 1035953265466703968) (lf 6375612439)) (node (lf 94905178124557991190806554) (lf 3391797) (lf 108861046964236) (lf 94905178124557991190806554))) (node (node (lf 122887) (lf 14698586323) (lf 116557158809684) (lf 118753161887776)) (node (lf 1220629) (lf 827491) (lf 8456503350) (lf 1220629)) (node (lf 11476967587) (lf 2023651) (lf 124804636344342) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 3211601) (lf 936826793187606542) (lf 8412670172895966150788))) (node (node (lf 1384593) (lf 122610110882003) (lf 125351036928044) (lf 1384593)) (node (lf 5972893719) (lf 135805324288199) (lf 119853210615866) (lf 5972893719)) (node (lf 11342766245) (lf 206716105719896) (lf 1859632) (lf 11342766245)) (node (lf 14027399365) (lf 3514795) (lf 90169885884436) (lf 14027399365))) (node (node (lf 5167751181) (lf 119311374647448) (lf 7516635188) (lf 5167751181)) (node (lf 14631002258) (lf 909411) (lf 963886876006727764) (lf 14631002258)) (node (lf 62125695688749) (lf 3293449) (lf 78074720927756) (lf 62125695688749)) (node (lf 12249124497688531386380) (lf 3252619) (lf 82467533094934) (lf 12249124497688531386380)))) (node (node (node (lf 1335443) (lf 62128917192781) (lf 119855693643820) (lf 114359544709146)) (node (lf 14026940557) (lf 8523620447) (lf 126450682773558) (lf 14026940557)) (node (lf 1812127759) (lf 8523735143) (lf 8456634464) (lf 1812127759)) (node (lf 8523341883) (lf 3391803) (lf 127552744914956) (lf 8523341883))) (node (node (lf 1237127) (lf 14698569875) (lf 125353386295396) (lf 13288128544)) (node (lf 116558232961156) (lf 1859747) (lf 112156629106746) (lf 116558232961156)) (node (lf 92370051022980) (lf 1859763) (lf 1022439171539320858) (lf 92370051022980)) (node (lf 15503909063) (lf 3227993) (lf 936826793187737614) (lf 15503909063))) (node (node (lf 1646761) (lf 119311441649815) (lf 116555749425196) (lf 1646761)) (node (lf 3825475609) (lf 9076870068535266394310) (lf 126450683084858) (lf 3825475609)) (node (lf 3959791659) (lf 1007707) (lf 124809468690494) (lf 3959791659)) (node (lf 15638077641) (lf 3457381) (lf 9932570644) (lf 15638077641))) (node (node (lf 112159649513604) (lf 12765696389844703002698) (lf 8456192052) (lf 112159649513604)) (node (lf 2214813709) (lf 811051) (lf 1026937269984690260) (lf 2214813709)) (node (lf 3959857203) (lf 3162391) (lf 675616912067182604) (lf 3959857203)) (node (lf 114362968260804) (lf 3449251) (lf 1044917583901622294) (lf 114362968260804)))) (node (node (node (lf 172037) (lf 14027432137) (lf 112159112134710) (lf 127553684439066)) (node (lf 10403094675) (lf 14967070935) (lf 981901273039798326) (lf 10403094675)) (node (lf 6375563279) (lf 62129454063665) (lf 124803965255692) (lf 6375563279)) (node (lf 13356277955) (lf 3350935) (lf 675618013592076302) (lf 13356277955))) (node (node (lf 1253511) (lf 119311307415701) (lf 119852807651372) (lf 14898937888)) (node (lf 83573018345606) (lf 13134568226422340206628) (lf 116554675683386) (lf 83573018345606)) (node (lf 783718705347707014) (lf 974903) (lf 1859616) (lf 783718705347707014)) (node (lf 5973286983) (lf 3440987) (lf 675621310113693716) (lf 5973286983))) (node (node (lf 10403029131) (lf 9076798001593970114710) (lf 8456503340) (lf 10403029131)) (node (lf 14563877015) (lf 7047274597) (lf 126451354222650) (lf 14563877015)) (node (lf 11068532859376786292748) (lf 14093884496544902398014) (lf 1044959921408114758) (lf 11068532859376786292748)) (node (lf 14698520779) (lf 3539307) (lf 118757188632596) (lf 14698520779))) (node (node (lf 1140973581) (lf 104576584825607806998102042) (lf 117655261069364) (lf 1140973581)) (node (lf 156132798840844) (lf 1958091) (lf 1026937271729553492) (lf 156132798840844)) (node (lf 1387137825643986964) (lf 3522845) (lf 76969974956044) (lf 1387137825643986964)) (node (lf 14027415695) (lf 3359103) (lf 84665616826394) (lf 14027415695))))) (node (node (node (node (lf 1138821) (lf 16040730767) (lf 3506559) (lf 999883785980084250)) (node (lf 3288473613) (lf 120410617757850) (lf 8456503348) (lf 3288473613)) (node (lf 6375612443) (lf 7584194661) (lf 119855223930970) (lf 6375612443)) (node (lf 11585104751532957909018) (lf 3211569) (lf 9395634188) (lf 11585104751532957909018))) (node (node (lf 1351813) (lf 6107603027) (lf 125353251864634) (lf 118753161838624)) (node (lf 14161207443) (lf 1585320401457315872) (lf 119854284357686) (lf 14161207443)) (node (lf 10551960982613844508694) (lf 811059) (lf 15234875406) (lf 10551960982613844508694)) (node (lf 7822338331541218279556) (lf 3342663) (lf 7969687072256372719630) (lf 7822338331541218279556))) (node (node (lf 1384581) (lf 1761367) (lf 6442893356) (lf 13959299134)) (node (lf 1677910037) (lf 125909249589412) (lf 1035945568885194810) (lf 1677910037)) (node (lf 3825606697) (lf 16577781975) (lf 15235055652) (lf 3825606697)) (node (lf 13490512069) (lf 3375457) (lf 81368021467156) (lf 13490512069))) (node (node (lf 13624270987) (lf 103971162662587912732344344) (lf 95665028284462) (lf 13624270987)) (node (lf 6107389979) (lf 1049465172316979368) (lf 112158642536524) (lf 6107389979)) (node (lf 96218677297294) (lf 3178761) (lf 15571116136) (lf 96218677297294)) (node (lf 14698504331) (lf 3391859) (lf 738672804677025814) (lf 14698504331)))) (node (node (node (lf 1204363) (lf 1071971074081079438) (lf 8925954092) (lf 10335223834)) (node (lf 5436219409) (lf 6510338139) (lf 116553870164022) (lf 5436219409)) (node (lf 4228128783) (lf 7315497005) (lf 125351842578528) (lf 4228128783)) (node (lf 4228341815) (lf 3424565) (lf 114358605185036) (lf 4228341815))) (node (node (lf 188423) (lf 14698602707) (lf 116554675683335) (lf 507936)) (node (lf 5704687637) (lf 1876195) (lf 125352782102582) (lf 5704687637)) (node (lf 11476983971) (lf 2023635) (lf 15234940950) (lf 11476983971)) (node (lf 12027664485213765386246) (lf 3244369) (lf 972855590743441422) (lf 12027664485213765386246))) (node (node (lf 1646737) (lf 122610110881991) (lf 8456192044) (lf 1646737)) (node (lf 2214797333) (lf 135805324288167) (lf 1035947767908483130) (lf 2214797333)) (node (lf 15637749927) (lf 206716105719864) (lf 127558583386160) (lf 15637749927)) (node (lf 14564270277) (lf 3375461) (lf 8560027921910960783380) (lf 14564270277))) (node (node (lf 81000834017446539126980612) (lf 119311374549144) (lf 8456159284) (lf 81000834017446539126980612)) (node (lf 14631002250) (lf 909387) (lf 963886876946251860) (lf 14631002250)) (node (lf 11215841098488869093392) (lf 3326217) (lf 6051198665889813790732) (lf 11215841098488869093392)) (node (lf 12249124496039062568972) (lf 3375481) (lf 936831191234117654) (lf 12249124496039062568972)))) (node (node (node (lf 1597587) (lf 12396644407632368042000) (lf 8925921332) (lf 118757591285786)) (node (lf 1543675923) (lf 6376087639) (lf 7516667958) (lf 1543675923)) (node (lf 4228079639) (lf 1958119) (lf 1035953267077333092) (lf 4228079639)) (node (lf 8523341879) (lf 3440955) (lf 81373390077966) (lf 8523341879))) (node (node (lf 1368199) (lf 1744981) (lf 8926511216) (lf 13959299104)) (node (lf 116558434312324) (lf 1876069) (lf 1035940071326974010) (lf 116558434312324)) (node (lf 1026913085091496068) (lf 135255098540210) (lf 124805575901216) (lf 1026913085091496068)) (node (lf 8486466154191170060422) (lf 3277145) (lf 972855590743687182) (lf 8486466154191170060422))) (node (node (lf 7379454317793767374980) (lf 135804250415255) (lf 116556688949292) (lf 7379454317793767374980)) (node (lf 5972959257) (lf 8781695141208057757862) (lf 7516979258) (lf 5972959257)) (node (lf 95668988559498) (lf 1007675) (lf 127558583386174) (lf 95668988559498)) (node (lf 15638143177) (lf 3506533) (lf 9932619796) (lf 15638143177))) (node (node (lf 112159850864772) (lf 12765696389844703002650) (lf 112158642372660) (lf 112159850864772)) (node (lf 1812111373) (lf 614443) (lf 1035944469373648980) (lf 1812111373)) (node (lf 3959873587) (lf 3375389) (lf 693631312589963276) (lf 3959873587)) (node (lf 936861435992506508) (lf 3187075) (lf 10066788374) (lf 936861435992506508)))) (node (node (node (lf 303109) (lf 14027432081) (lf 116557158711350) (lf 8560289133987883630618)) (node (lf 12013707411) (lf 14967062742) (lf 116554675683382) (lf 12013707411)) (node (lf 6375858203) (lf 13577312605488510992464) (lf 15234859020) (lf 6375858203)) (node (lf 1613893) (lf 3547567) (lf 7969669057857863204878) (lf 1613893))) (node (node (lf 1384583) (lf 118761551708356) (lf 6442876972) (lf 15570108448)) (node (lf 963853893275631750) (lf 13134568224772871192612) (lf 1035944469373550650) (lf 963853893275631750)) (node (lf 1035920284480454790) (lf 8523800679) (lf 124809468690464) (lf 1035920284480454790)) (node (lf 7047028807) (lf 3473755) (lf 675621311724306452) (lf 7047028807))) (node (node (lf 11476770955) (lf 1777753) (lf 125352782102572) (lf 11476770955)) (node (lf 14563877013) (lf 7584161895) (lf 126452293746746) (lf 14563877013)) (node (lf 11068532857727317475340) (lf 115457101795695841518534718) (lf 15235416144) (lf 11068532857727317475340)) (node (lf 1663171) (lf 3285391) (lf 127553281785876) (lf 1663171))) (node (node (lf 2214731791) (lf 122610245066907) (lf 117656200593460) (lf 2214731791)) (node (lf 156132396138508) (lf 1958059) (lf 116556689178708) (lf 156132396138508)) (node (lf 34638441930775) (lf 3490079) (lf 936825693675978764) (lf 34638441930775)) (node (lf 14966988999) (lf 3383707) (lf 84666556350490) (lf 14966988999))))) (node (node (node (node (lf 1204357) (lf 14966907023) (lf 3539327) (lf 1044919782924877850)) (node (lf 5435957261) (lf 999919527894007962) (lf 125352782102580) (lf 5435957261)) (node (lf 2214780943) (lf 7584194637) (lf 1026940570264436826) (lf 2214780943)) (node (lf 11585104751532957843482) (lf 3309873) (lf 9395699724) (lf 11585104751532957843482))) (node (node (lf 1613957) (lf 6107619411) (lf 8926396474) (lf 458784)) (node (lf 12013756563) (lf 1585320401457250336) (lf 119855223881782) (lf 12013756563)) (node (lf 794657) (lf 679987) (lf 15234924564) (lf 794657)) (node (lf 8412634141899923931268) (lf 3440973) (lf 78068547059726) (lf 8412634141899923931268))) (node (node (lf 1646725) (lf 48934106488855) (lf 125351036895276) (lf 14496235582)) (node (lf 2214797335) (lf 1892455) (lf 117655261069370) (lf 2214797335)) (node (lf 7046832169) (lf 16577773782) (lf 1044959919126413348) (lf 7046832169)) (node (lf 14564270279) (lf 3408225) (lf 972858889278324756) (lf 14564270279))) (node (node (lf 11476885643) (lf 119311441764505) (lf 95665968250926) (lf 11476885643)) (node (lf 6107389979) (lf 128108541313192) (lf 8486529206778466173004) (lf 6107389979)) (node (lf 130853629149350) (lf 3227913) (lf 639588115048153100) (lf 130853629149350)) (node (lf 1679437) (lf 3424627) (lf 82466593570838) (lf 1679437)))) (node (node (node (lf 1335435) (lf 1071978771065127054) (lf 112159112134700) (lf 972862187813453850)) (node (lf 9731956877) (lf 69825498701911) (lf 119852807700534) (lf 9731956877)) (node (lf 6375612431) (lf 7584211047) (lf 126451354222688) (lf 6375612431)) (node (lf 69823216705591) (lf 3473717) (lf 118756651761676) (lf 69823216705591))) (node (node (lf 581639) (lf 14430134419) (lf 1035945571099918422) (lf 122052099424288)) (node (lf 83572884127876) (lf 1892579) (lf 8456634422) (lf 83572884127876)) (node (lf 1351717) (lf 2023603) (lf 124804904779802) (lf 1351717)) (node (lf 12027736542807803314182) (lf 3375445) (lf 9529720846) (lf 12027736542807803314182))) (node (node (lf 1384601) (lf 135804653084887) (lf 112158642372652) (lf 1384601)) (node (lf 3825410069) (lf 128108608413863) (lf 119854284357690) (lf 3825410069)) (node (lf 15637749925) (lf 206716105588792) (lf 811064) (lf 15637749925)) (node (lf 15638012101) (lf 3391845) (lf 9932505108) (lf 15638012101))) (node (node (lf 79174300680324) (lf 119311240331416) (lf 6442926132) (lf 79174300680324)) (node (lf 119857170497674) (lf 909355) (lf 981901273442500692) (lf 119857170497674)) (node (lf 11216124826914795094032) (lf 3195149) (lf 666609714825691148) (lf 11216124826914795094032)) (node (lf 114912724082829) (lf 3408249) (lf 10066591766) (lf 114912724082829)))) (node (node (node (lf 7158066364012550996100) (lf 12396716465226405969936) (lf 8925954100) (lf 8191327230915257237530)) (node (lf 1812127763) (lf 8523604059) (lf 112156629106742) (lf 1812127763)) (node (lf 6375563287) (lf 1958063) (lf 125352782200932) (lf 6375563287)) (node (lf 8523341871) (lf 3506491) (lf 5682272792713718054926) (lf 8523341871))) (node (node (lf 1630343) (lf 48933972369429) (lf 116553870114860) (lf 14496235552)) (node (lf 5838921751) (lf 57731139018789) (lf 112158642372666) (lf 5838921751)) (node (lf 125355399856260) (lf 1040503) (lf 15234105376) (lf 125355399856260)) (node (lf 4899528773) (lf 3359067) (lf 9529966606) (lf 4899528773))) (node (node (lf 1006739467) (lf 9076798002144061571270) (lf 117656200593452) (lf 1006739467)) (node (lf 5973155865) (lf 9076870067985174806694) (lf 8456503354) (lf 5973155865)) (node (lf 26941055131661) (lf 14093884496544902529118) (lf 15235317828) (lf 26941055131661)) (node (lf 6107537483) (lf 3539301) (lf 108861583835156) (lf 6107537483))) (node (node (lf 9961448974183116652550) (lf 12765696389844702937114) (lf 116555749425204) (lf 9961448974183116652550)) (node (lf 2214764557) (lf 109412288176133264657432618) (lf 116556689047636) (lf 2214764557)) (node (lf 1387139475112869924) (lf 3391773) (lf 84671790792716) (lf 1387139475112869924)) (node (lf 114362968260748) (lf 3219847) (lf 10066837526) (lf 114362968260748)))) (node (node (node (lf 565253) (lf 114912656949392) (lf 125353251864630) (lf 4161142816)) (node (lf 14161191059) (lf 53332690018337) (lf 116555749425206) (lf 14161191059)) (node (lf 4228046863) (lf 974947) (lf 1022399588314824718) (lf 4228046863)) (node (lf 55531042086981) (lf 3195205) (lf 82472901722126) (lf 55531042086981))) (node (node (lf 1646727) (lf 118761551708308) (lf 7516618796) (lf 882795691481956388)) (node (lf 117657945956486) (lf 127558718603460) (lf 116555749425210) (lf 117657945956486)) (node (lf 1384489) (lf 8523800663) (lf 127558583386144) (lf 1384489)) (node (lf 7047028805) (lf 3490139) (lf 693635710636474388) (lf 7047028805))) (node (node (lf 13624254603) (lf 5973401685) (lf 126451354222636) (lf 13624254603)) (node (lf 1269787) (lf 7584161893) (lf 8456634426) (lf 1269787)) (node (lf 1433647) (lf 3416479) (lf 14496325720) (lf 1433647)) (node (lf 1794251) (lf 3457393) (lf 693636808134836246) (lf 1794251))) (node (node (lf 3288473615) (lf 122060489244874) (lf 119854284357684) (lf 3288473615)) (node (lf 2214813719) (lf 1859787) (lf 981902372954128470) (lf 2214813719)) (node (lf 31339772698647) (lf 3440941) (lf 9395503116) (lf 31339772698647)) (node (lf 14027382927) (lf 3408255) (lf 936833390257373210) (lf 14027382927))))) (node (node (node (node (lf 1138823) (lf 1071978771065159878) (lf 8925904940) (lf 90170288537626)) (node (lf 3288604689) (lf 1826911) (lf 8456634420) (lf 3288604689)) (node (lf 4228128791) (lf 7584194605) (lf 119855224062042) (lf 4228128791)) (node (lf 11585104749883086422042) (lf 3375413) (lf 9395748876) (lf 11585104749883086422042))) (node (node (lf 1105927) (lf 14430150867) (lf 116554675683333) (lf 114354578505760)) (node (lf 14161240211) (lf 1585320401054597152) (lf 7516979254) (lf 14161240211)) (node (lf 11208532131) (lf 13651140118577370775602) (lf 1022401787874983958) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 3457357) (lf 78069486583822) (lf 8412670170696942895236))) (node (node (lf 1253521) (lf 103367511432038939215151126) (lf 8456159276) (lf 14898937918)) (node (lf 3825410071) (lf 57731273252903) (lf 117656200593466) (lf 3825410071)) (node (lf 7046897705) (lf 7047159865) (lf 15235072038) (lf 7046897705)) (node (lf 15638012103) (lf 3490145) (lf 9932374036) (lf 15638012103))) (node (node (lf 13624369291) (lf 119311374647496) (lf 6442893364) (lf 13624369291)) (node (lf 10403070090) (lf 128108407095464) (lf 112158642667596) (lf 10403070090)) (node (lf 130853629116558) (lf 3260681) (lf 639588116121894924) (lf 130853629116558)) (node (lf 44535388872717) (lf 3539315) (lf 82467130441750) (lf 44535388872717)))) (node (node (node (lf 1597579) (lf 1071978770662473870) (lf 116557158711340) (lf 999883785980330010)) (node (lf 14026940559) (lf 6510338135) (lf 6442926134) (lf 14026940559)) (node (lf 6375858209) (lf 8523751535) (lf 126452293746784) (lf 6375858209)) (node (lf 4228341807) (lf 3359035) (lf 122055186694156) (lf 4228341807))) (node (node (lf 1171591) (lf 14698569923) (lf 125353252077668) (lf 127550328651808)) (node (lf 954846693886673028) (lf 1859779) (lf 981896874993221690) (lf 954846693886673028)) (node (lf 55528894341157) (lf 1859795) (lf 15234973722) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 3424599) (lf 999877188910317582) (lf 98531217821732469624815622))) (node (node (lf 1646745) (lf 122610110881943) (lf 1026937269984591916) (lf 1646745)) (node (lf 5972893717) (lf 135805189808295) (lf 119855223881786) (lf 5972893717)) (node (lf 127554691580068) (lf 1040507) (lf 1859640) (lf 127554691580068)) (node (lf 14564335817) (lf 3424613) (lf 972858889278521364) (lf 14564335817))) (node (node (lf 918813498284261508) (lf 1794139) (lf 7516667956) (lf 918813498284261508)) (node (lf 2214813717) (lf 811083) (lf 981901275455766612) (lf 2214813717)) (node (lf 3691421747) (lf 3244303) (lf 81373255860236) (lf 3691421747)) (node (lf 114912724033677) (lf 3424633) (lf 999881586956828694) (lf 114912724033677)))) (node (node (node (lf 106501) (lf 101553901350691461164236816) (lf 8926511156) (lf 122056126218266)) (node (lf 10134659219) (lf 8523604055) (lf 112158642372662) (lf 10134659219)) (node (lf 4228079631) (lf 62129856716849) (lf 126452293828710) (lf 4228079631)) (node (lf 4765294659) (lf 3522875) (lf 675618011578810382) (lf 4765294659))) (node (node (lf 79791760605869320014184452) (lf 1531272257522516036) (lf 117653515960364) (lf 999917870841004064)) (node (lf 84023517546404981246148614) (lf 13134568226422340206660) (lf 981901273039798330) (lf 84023517546404981246148614)) (node (lf 127005338427555) (lf 974935) (lf 124807723647008) (lf 127005338427555)) (node (lf 5436416071) (lf 3391835) (lf 122055320911886) (lf 5436416071))) (node (node (lf 9597722763) (lf 9076770979996205891734) (lf 119855223881772) (lf 9597722763)) (node (lf 10268893333) (lf 1908841) (lf 125352782102586) (lf 10268893333)) (node (lf 26941055082509) (lf 14093884496544902529086) (lf 15235334214) (lf 26941055082509)) (node (lf 1679563) (lf 3457387) (lf 114359142055956) (lf 1679563))) (node (node (lf 783705509597364358) (lf 12765696388194831515674) (lf 116556688949300) (lf 783705509597364358)) (node (lf 156132798840852) (lf 1958115) (lf 1026937270790029396) (lf 156132798840852)) (node (lf 1387139475112869908) (lf 3490077) (lf 76969035431948) (lf 1387139475112869908)) (node (lf 112713499443340) (lf 3416479) (lf 999881586957074454) (lf 112713499443340)))) (node (node (node (lf 1155205) (lf 1728595) (lf 8926511158) (lf 114354578391072)) (node (lf 10403111059) (lf 53332689952801) (lf 117655261069366) (lf 10403111059)) (node (lf 6375858199) (lf 974899) (lf 1022401787338113038) (lf 6375858199)) (node (lf 97926090784102505085681668) (lf 3162439) (lf 693632410088325134) (lf 97926090784102505085681668))) (node (node (lf 1187973) (lf 117112082825364) (lf 8456142892) (lf 14496235576)) (node (lf 117657878806662) (lf 127558718603428) (lf 116556688949306) (lf 117657878806662)) (node (lf 7046766631) (lf 8523800631) (lf 124805575999524) (lf 7046766631)) (node (lf 5973352521) (lf 3539291) (lf 84672327663636) (lf 5973352521))) (node (node (lf 10403045515) (lf 6510288983) (lf 8456634412) (lf 10403045515)) (node (lf 483355) (lf 128108541542600) (lf 954875279644983372) (lf 483355)) (node (lf 26941189316623) (lf 3449251) (lf 15235481688) (lf 26941189316623)) (node (lf 1663115) (lf 3482023) (lf 693636810148102166) (lf 1663115))) (node (node (lf 5435957263) (lf 122060489244826) (lf 119855223881780) (lf 5435957263)) (node (lf 2214813711) (lf 1859755) (lf 981902374967394390) (lf 2214813711)) (node (lf 3825655861) (lf 3457325) (lf 90169349013516) (lf 3825655861)) (node (lf 16040845521) (lf 3441023) (lf 972862187813208090) (lf 16040845521))))))
set_option maxRecDepth 524288 in
private def p10616 : Prog := (q (q (ReplayFast.packedGroup 6 0x1b2046c1cd034d01be0e381b280af015c046806e829308a413f41278292049a348c22704b107e60fc820306010e860e7821c835706d40cb81ab033e0d6c1d0406b82ae01aa274c04d009e13a2125c1c504951a3e2ad868d8632152206bc0990161025e06b80968a1b153c1a3855e8a17142c28482dd0a19142e16c82db0a150e1e1c783868a6f0ad429b468b8ab60a842af42f385e609da344c2ab05620534099424b855a0abc12581b28cc300843304687839202440f7821c8d0b0ff432681828d07146c07a85248d0314e428d80f501e2149433d852e863f0c7c0b5466181320164330467f861e0cd432f436786ce098a04bc097015902ee04b80d70175049e09381308cfb01dc0a682bc8cf7036c16a435584c20cd41aa82a287bf0f7c1ff467983b209f21f5c3eb069909560d8834304a90f3e16e834887330ab41e74383872e101432f42b987320ae21b6c36d07050e261c483ec8cef197c1768180846b0dac1c283b302ee08d41a6467582a20602091c193024519ce113826a856f0b7415b439987320fb232ac40304ce19ca1aac65506a9028e0d0823e8143028c0508332841b015c046806c84130824106466f85ca18e6026826a8ba7011c135458783b219ba2bac09f074907b60f68300814b029419944e9859a0b9224fc05900dd124e18e83230cbe193c0c04431864a0faa1fdc07d00f6187a0e1c08900fe16920ccc1c303310fde06d80b287eb0c4c18043f38222169a1f8c0ab02ed02d611080b486e70cec1b943ef866a0d621f4c25f04c213a2161c313068606c416143e783a60b9a1f0c12f057109a60c9826884e7038412ec22304e5091e0708272816b02d412e824687bf0e141a643dd80a2013413643db82e6060a05ec0d9017906160c284ad0522129a1ecc1dd0cdd06160c284a6879b011c10e43c981be060a175c04704d906160c281250c7106162538185095a0cd414381250532127c12f82a307860b841754185850e12b425180e1066a0d740c2405b80b601b2175c3590322124a138c2e104e20bac1aa40f981c203e21b1c22907820e740d081d304d6036c11f431f86c60c7a04dc09b015905b618f836302d90f0611481a104750e8e09280e107450ede05b837186e209e20c2c185092503e609280f8874709cc1c8c39105450e760d082bc873709841a442f981c2075413a420985f208220ccc1990365018e017806286bf07541af4269869e09a215bc2a9056d067e00e819e80d7005c03540b7805602da03ac02900e906b601681ac835f00b40d741ab805a06aa1acc34f06b10dd61fb837487330fdc1e6432587f60c921c0c39b07010de61cd837886f70f241bd437787920dda1abc3df06ad0e2e1ef83dc870b0fc41f7436b87e20e2a1b4c39907450d8e1e0838486b70fd41ce432787ce0c9a192c3e1064d0bd61ec82f4806f0dac01b431f86d200da13cc363006d061614a819101ca060c192834f030a0bcc18f82ed06b60ff41fb83b704f106061a9818083130d4c0c4418386a6060a0c3c353030d0d6e1a7835a84eb0d4413a427986a209e2138c35104e109ce1a8827284ef0d4413b42b985520ae20f5c30b03d50e9601883da857f0aac15f42d580420e9209cc033027104ee019813a836700d40d94071803e01c2037c01f00dd02c601080b0815f008405740ad804202b2169c2ad05a902ee01880ba817f00c405f40bd806202f2039c01f00e502e601880b88167008405942c185560b02168c2ad05a50b0e15682d08263008c0984133804604ca09ac0230269069601281a4834700940d141a9804a06a20d3c025034d01de15582c280c701dc030806306010f962c385d301ea18aa1e8c0ef01ea15d21bfc3df06fd0e361e883df07190d961f48365006d0eae1d5803686e30fcc1b843e387ee0f8c19343b387e20f94193438987ee0e221b6c3f506d90d9e01b836707650eae1d5836487630ec41d5c3e9075510be217843100a503ae047805281d303ac00580e88ce70494152467186a6063413443b5854a0e461c883b4875f0fc41d7466f845209f21afc35301c60d7a1cbc39b072d196e1a9818d0cb519b61a9817303160602335c211054919a60eb81f08ccf07641ebc22905050f1e0a682e486c30c3c1aa435787ae0bd219dc3fb076909a619f835884cf0d841e341df84ce013c13441db83be076c00a4311869e0cec18883568ccb0ab418981b106860b5215fc14b02920afa1dec3610779198e1fb83b68cc30abc1588014874f0f7c1d3465f869e0d5a32ec2ab057d196e0b9818087b7036405c4355869e0d521b3c3db06cd026e04e809b06650926124824d0665192e0958152879f0c4c0eb8300874b0264056406d803e01b21cfc1490066049c09d437d87e60e7a1afc187064a09da0f5c12f03d50aee1a7833f03260d6a0f5c19d00d20aa415d83cf06be0df41d2864b05e607aa1c7c3fb071d0e461fd83c286bb0d3c1c8839506ba0d841fe83bd06aa0bac13a464b8616192a15ec2ab057919660ec82828caf0d3c0c880df02a2061232ac2e10785048e05a81228ca708ac14c81dd04f90a16115829903ba0a12328c2ab03420b0a327c3fd0c9b0fdc1c8464b80d2056a22ec4d90a2e0cd4148834f03220d641fe835d0722037c0c2815108b919260e682e487f3049415142e187f60fe207cc06901f10b7e16f805105c1) (q (ReplayFast.packedGroup 6 0x91429541a9865e0aac15781a9034a072c11e41ef85560abc0e481ee831b00c404f818c86770cbc15582af047a023209dc13b0a8d06ce0e281b284af0ca41978031006a095a17fc0db039e09aa176c2ab055a142a154c057041500560178014831b0ac4157801f0551044608880fd01fe14720b4c2ed02d2062c238817f08960aac26b82b1026a0cec238416986920bdc17f82ad088e12b40c6854b02d211840b2839f067e15121a4c2ab055a0b7a19fc2ab0956111c097846a822314a40888520802b008415882af00be026400a433d855a0ac40a5813a867704bc2a042ed855a0aac0c682df0aa5063617682ab055a063428b42f385e614f219cc49709be004c25a43278a3214d40ab8532864b149c28f81050a590c6e0e982e2862315242a181570a3505060a081430a7d07be0f781a483670ab4157825103650bbe11c82ee85e714dc29942f18d1a158a177c1cb0d310bb616e82ab055a144a175c68f0ac50ad62a182b50aa90ba627d82dd09f10a2605a84f481d7073c0754271816a10a2115c3350512098413883ea83c3089c11e41ad81d2039c114800d03c100de1158678800300dc1b2836906de00040d642e3855a0aac17142a980b20052152c26107210a5e00984a4851b12e4096849a84e30cec138426184c202d206ec2c301b909ce145860284930494148835481bb134409280dd0976098426d827305460f0c170824884e7136c14884d084b30a2c139424984d21242091c1c50365037614684b304b2132c33380dd09b2134409286530492130c20184db06f6048c248428d89b20a34268812504220a941e182e10493096426584d10ca6130c12484da851b0964265828707b10966268826f01d20494070860084930a3419e8360846f161c155836304920f02110c00b008e02b20f1c30907c1063616c851483130ee41df83b3072e0bc40c34013802608840c44013831a02d413080130466077c2ae418d816a098419c835302e60f8c1f6834d02fe04b40f1818c831302d41308013025a062423d41e384c20f8c0f1421f80960baa009c653025a004c05a826108fe062619c817f03120e241a640138672088c00940b9814202e2009c18b0025078e19283ed075a08dc1cd418d890e12141548431079d06061a1825882ef0c3c18d416b86da05aa0bac1250cd505be0cd823e825b06340b983390cee0e141b58327043e05d4096816f02fe05dc1a680a904b608f20b7c18d02e605bc0a88181067e0e5c1878405090211f4144867082df10e421e80e30d0a19fa096c16f025a10d40a8833f061e11d20bac339031a05cc193821f067205cc0ba82ed0c9105d60ee8296825b06340b983390cee0e141b5816f02fe0d2c0ba82d7025a19740c681e3089e124c22841e383c604bc27b428581c61a7212cc1b104b105be05a833904c206340b98677070a0d2416b83270442088c0b782e907fa19341ed818101ba10dc142843885d319fc1888479058611720c4c17302fe0fc2009c17306a2039400982ef031102d617484a905d202d40b9833906a61164241815102fe15341c9866c85d302d417484a7071a110a0f1c1e30cfd0ba605a82f302df05fc0c68173066a0d4c33b82e902dd0bce05a818d090219fc1fe864d030210ea14bc18d02e609f4141828701ba193c1ac42478022039a05ac48f09aa064c26a848f09a619fc1ff8385016a134416d834b08d902d605a84c9044619fc14a83fd0cc6091a05ac67f07fe0ebc24780b505e6130205ac29701690bce11582990aea0a120c4c2f30311193e32781888aeb0d0c0d882550aea0962009c18b02e603940094657866a0d821abc151060e0d5a1c6c1910cae193c33f4179825e0f841c68178870f05c40a8812f030e0e1c0bc465f80ce039a324c0df03221a1432f4383830e0e3c1e541e387fa19341c141e183c2078c13e450985ba142227ec1310c9219ba02ec07105020174141434f852e13f2193c34f064d19de1c98676864f0ba419383b3072e19de1ff867685d30bc417443a38b6a17d4082862a83e7075c0f9439185160e8a12ec39104b901de012802300ed0b4e0ec81f4846f0b4c11b435786ae061a351c0f30af90b4e16b819b057908d6019803505a505be19c816f046915362a6823486f30de407b46a1809e0134173460b81de182a177c39304ee0bbc1d9401386a60ee41df83b3072e0bc40c4400f801e004c073435786460d5a0acc0690616056234fc60b0c4a03c42c2469d83aa09da0d1c35f0c92068a34dc6210b9a03bc304469381221a5a289c2db0a2519d609382cb0cb919be172865c8cb719f417282bc8c930d7c02881cd026219722e9c2bf0cba192403b435f80ee19f409842f583aa0bd41ab839707760d7a140c05900e108be0ec828083c7078c00a41e1845e078413e449385ba0d2a1e4c17107910e0e0b88674869705fc19c834a867f0cfc1c14123852e048a1a0c1d30cdd0ba61748492816b0d0405a418182e6060203ac0c900e901ae041806a87f70a4413442b786060ada03fc07f07f5070e04581c2870706341c1865a830305440c68180816f074c1364095812201ca03ac245012a02da000c00100e90bee06d8693015d019e03380650601059e02585d282c7059c17d81628d330abc15581a68d2f016403640a5814e029234ac65105bd1a4e004800501b6073c029427f8016) (ReplayFast.packedGroup 6 0x23e0ca8462810f13740c7846480f704642d3400b86fa06ba001c6530006002c1328043055a0aac16f8329012e0b5409c82ea8017000c0b480e9001607ac063400b810e01ea001c653000603a403d8227011e002c11f81d30102093c0e28208811f030c11c809701360af404080d506860594106826280f70fdc061818d016e0834115400b8472026c1a1812a8007000c03d800b0686099407480b880f7073c136804d01da03641728665073203a403080808017073c011807b0439000e075822704ca03a40658239012e02b415e80810016023c00140b9817204e6040820103fa1a42075c1cf04da036c06c80e902720202065c23f0d0e0632044c0cb0111018603082128117022c07540c78aa214c4080853a810f093c10080868007080c00181f900c6084c063426b807e0a220abc57102ae178a12cc1dd07ad084e0b0864a83df084c2ea41d3847204e6106818c80ef034406285f2800f001c03b412b83a6196c16f407f84b218ea03cc07f00f1034e0698300822304ac09c408782220c9203fc08703dd01f603f807c84c71864078859084bb03c42c54237807a00e4135418d846e06320b5c6330bae03d42c5411d8bda04742d640d581aa189c2f581130bf903560b5825d06320354089860484bb187408985f880f701ec34a42598bb603d42c8425184a21882094c1290b2509462c180f50b9907c617e81f084830bf40fb423787a216fc078856e80a3014431c422b81b2020210bc0e90101084e07a858883d30aac04d4007800e039a0e1c2dd05b61392061c69b01860c640a7c633029e1842061c63b0c3203bc2ed40838186020a0b2c1250425026e06d809a829f03bc2eb412981ea15a2063c14f02ca04a409a408586060ae41e7407b83a60f1a00dc07b0035020e04285b9018e170203dc08700f5006e03d808b010615ea00cc0190036005c2b541c185e60c9c0b740d58c5e0c643134081810203520b5c5e5063217c203fc08700fd03560e080d50b3e04742ee407d80fa01fa084c0fd020e042430740c38196070a03ec08b00f90226067816a810b033406580c30bcd020606a81e90216041c2ca407b80f60204044858080f715dc042861e80f301ec2d280790aed070e06880c50b7501fe03f81c30b61084e16d850880f7020403d856683eb074c135407d80fa16a20f7c07d010615920e2c1c504a2036413541eb852202d414a84ec83d3177c2fd81050b41035606a81170202044c2cb40d5838203fc07e8598800700bc00140d3825204c2067c0cf01a603542e041db82fe06120d6c5bd0bf603d42b9417382e205cc23540f381e603c42e1419d833a06b428082930a0505660eb8313041500961dd83bf074e0dfc1cb81e902b20c5c012414b8066052c02241b9824a09640708379077d06b614a834e82f306440bc402188ee114c01084be82f305e4254419d85220a3c14584fe82f3062c26a400582a20c2c002416d815605b20b7c44508b604b4224415f866608ec0cd8014828b0754108814482b7098412e41458516038409283b504e905062568497042212a2076c04f079901d6015807503720dc2075c14502810326196823680b301640734003800603aa03bc0030359014e00181da808b000c0294043865e05bc00a404182ce0e8201fc0b5051900961a983568047012c02482e4804313e4097830902e2054417481e302f20f2c1ea838f0702061c079815a803f0324063863e800b0d4417a400380060674020840d080e103c00f8411044600fc204817f0009007e00f802503b207da001c19d0006057a002c22b04e1000e001803f025e0012001c03f0006001620a812d0825000e03b804100860114001842101560b9c01080230b960b742124003807e04b420c81eb003e00140018023004a07dc2bf81d901e603b430341eb8042008c2e4419d82be07bc0ce84090026102a0cec1ef033a07ac209419d83de004c0ce8415004600940bf81f482bf057c0f741f5825e18f20f7c041007e106c0968420839b00ac1db4041808200840128045039900fe2198043008a01dc173803f082e107c0bf8640807f010401f8023004a010c02282d705ba0b0421741cd848219cc11f41c9865608fa0e0c5fb07e617a20c6c5c70d4618020b6c0e3070d05ae06885ce82bf057c00980770845057e03b841c82830c640e0816c817714e4046c0870a91005600a81250a71005629c8555002a0bbc04681ef0d0502361a48563069205042aa801505de06a417e81f50a7202ec065801903ca02342ad818d03821524178852b028a085c01583aa8283084c29c413d8a4603fc29740bb8aaa00541778524811b155400a82ef00d704f429c405585ee0bf41544015811a157c2a78015068e158a00ac539065e155405d81c90d3208f4078852f002a148c02a854f01020aac15781a503ca0cf434485490a8e05042a1815f02ae05ac035408d811a146a05dc55505560abc04682fd03ea06940e680ba811b14e42aa81ef011a084e044855a839703f4295413d8a5e03bc292408d811a02ee2868562811b0aac1578555039a06940f2808d046614e40f7868b055a157c06980bb0332090c2ad81bf04260ec413140bb8aae157c0dc802d0a72034c15582af0aaa07340468233067607bc34586890a86006c171813d06ce090c05d81ca85b3072c2ab424589e60b6427841cb8abe))) (q (ReplayFast.packedGroup 6 0x8d40238017040e014c09b80190411005e161866506261a8407681d7041e005c0b08028806b0a3c31b4033824a037c301402d801e083400580970319006e00d8253017900ae135800107b1001e003814880530c4c3328017057e044200dc01b0749009e1e081e90145001e003818e8023037c07084ce801703f4008800a803f05a425b401d85ae0b6c06e40098012034a00dc009014100660048062802f0024180400581c6001200ac1650a0d004e24e80130979002e07e800b023e04242ef4011821e047a007c00f0022046c08781210b3d004600780b90c06045c2d7400f801e004403d85fa8023040c08685a0801f02e4316400b82060402004c539002e00440048115046e090c0078035018e00c405d8033004e005400e852b0a8e155c2b180c5027e065c163800b04f1004600b8039007a010c1368010802f00a400a819b0a72005c1198043003207940f8824105fe198429781cb048600540d981ab0aad006629c8019003e006401483490ac6006c0158049074100ae15582b10265007e08c80570279006e00a819b056a006a00cc029002e08cc2ad83490a72005400f80190496155c01581e700aa146a015c015032e156c2b181bd011a0aac15681c3033e0d6c1d48214803f0bb42b140178a72023401480150336077c10f83dd0486007c02281cf03e2005a00fc0150636158c0de801d055a0ac406080db01b214942a7852b0126051c0e6817d0275005e15682ab07ba0c6c2b18017043e007c17d8001003100a61568115055600a400b85390abe0a74000856080530d242b1401184ae003c01a803300620ab42b185470aae0b64008401f80d6127c026401b85560c440b740198ac2156c14f8538802f02d41224009801200e40574011858e10b2007c03d00760b8a000c01f002e0a640ee802b001e09ec0258251000205ac16983e500220c541898087063201fc16f8341047a02b40d1401187ca05ac00d812b04a200a402f820501ce04a4008802d036e006415682ab0d0606a416f80408033017c073809f010600440a18301014a054c030815d068a024403982d10422053400c8125063e055c0bd848903220502014c16b001e082c01482b1055a0aac34181a900de0102014c251001e197c03383010022027c0528153010605740b18127019a0b3c00c865d00fe066409183190116142c0e483e90051000600b802b003e012c13d8299040207fc0fd81290002013615882ab01fe1a0c0d48349008304d40e04001801e094403c81dd0cbe019c18080a50022027c0a98163024e010410c81f70002069c33a85d2800300640ae8083005a04ac0a1823d014601441f38000808300640ae8083025600b40a18041047a068c026800180fe06ec1a282c500020352026c2cb05bd012e00b802b04f6003c14c801f00b2004434b8693041a0a04025804902ce04c411e86690d32069c32e84fd014a0b240ac402b803e063400b81dd050608c41068299017e020200fc02b0132039c032800d002e19ec06b82d5009a013c13d800f003e08ec02d80748057005c12c80b1013a01da00fc01f002e0b4c07f81890cce02640ff865e803f005c015801e80b70ab40ee83f4803f01c4333801e8057026402c4017853603a4015818d00fa03a40bc869f0286025c143805b0402081400d801680fb093404d405b81d20342015c0f1041a03a407980b301d204e434d8143041a090c044802b03fe01ac02d402b829e01f401580cf0542041408585ac81e7025c106821681e303a4078820d01660782078c20d01a3025c04040b3849e020203ac4fd034901ce0ed8185031611ba00fc0b30162011c13f40178d3e007c039810501a2005c15080f2802f18042be86310bda005c03a40d18c261634078863480e706b40bf8443094212a4039848e819f02d4213842b0329033608e82cd0045022604480cf0c46033406885c4835b120c233812d08d901d60bd8074829b05340984195837e0d9a0c7c2290479034e0a680d281eb176431a80f50b19062606b80b104621962039c33500e505960b284cc80e705440b880e306ba061a038c071044201ca0bcc6210c1203c42c141398c4a182c2e8412b8ba2189407a8584804b0c1c0a880e3025607540348024800b075409c8004810b0b740424169825a12620b2c12d094504e6190831d064604e413b415f83420d7a0a5c2dd03c504e61a9818882570894142411586520452094c1ef0c6103ce12e861081371a0404d40ef835a03cc2bc80ef0ad9044e28180e309a903f608980fd0c59047e08085fb023e177208ec1c709d2052a08ac331065e057a07fc01503360902015c0ff0c5203fc2ff81170b5500a601580290b35042e08581170c01044e08980fd81fa04242f0810f0bbd040608a811b0bd103f608080fd0bed03fe08e860d01fe16ca08ec1010216168a003c099000d032e065811d0745025625884e3025a1252048c17909aa064c247405b8122025402d81ec8227180c08985ee80bb08a4333805c820f041c32341198122127a047c4470316112a043c08f010d041e322829d0c5504163228643054218aa075c26104be13aa03bc1dd0505007e03b801f0bd9004e096801309f5035609485ac811f064404740cb8196041c08285b4819717d4085859c818f00540de81b50ab1030e19a83fb02fe0f7a05cc5b701fe185a056c00d048d) (q (ReplayFast.packedGroup 5 0x1e0008003007e001c01b81df006600540834007800600fc148800101d2001c1878249002a006c070860e800f000c01f81250522001c00d8261001a0a8a003c003007e049414880e102b6004a002c003000e001400481ad03220f24015839509420ef414a82f88013000c0c8829107de0ff4201864d04ce0f240ba8468800b000c003848f052200140f28001088201a4011858f091a0a0402e4007800e00ac074800a800f000c14883fb0806099c0ba8003025a0fec1fe866308de030c12d825f098a000c148800503ca000417c800700110016002800f002500560c981910915003e0028003007e098414883f9001b000c14883c305c209a40c24005800600fc0018291000900260018015095e123418782110012100400c4009860a000c1c5801d02ed001610886550cad000e0048511001200ac281826b09aa00040018459000a00941868501002e143a004c00303ca002402b82810002003a004c009000601a4092857c8013000c22f8211000200240a283d908ad00262258453087e0984055812501be03dc15383750789000e00183390006138c000800907b21382004c00d04de007a001c00d000600241378001002303a40164009802200042c380090a0900460088033052d004600d800104d6049401b81df01d600d4275400d8006135c25a8011099e003401984be802309bc074801100521352001c003096a009c26a84cf002200040748020804f137401384c7000200da013c33708e2135412f8085025e112a001c00309ce11cc06f80270899000e00180df005e141c0008587006613ea017c26f01d21444014c001004304941394003804200bc13780310052089c001823d047602a40cd82b707960f4c1c7837702e609bc0718183030e03a430480fb02aa023a018c4590226009c241402f8002161c017845680530b74014825f08aa11ec0718026805309bc159819d01be03a414d86150c361a840fa4021804200a4018402185660084019c18903b20984000822f006e09f40ef80a700b203d2018c297003500be23f80df004f05c40a581510705005e113801680470a2c17c837301f1003611480c9004d00260eb839d0ca20024189800c80170244005401985220aea00bc01704a90036006804f034219f4172839c801b068433e839d003207cc0af800d004601b200cc1d104360062005c001001e002c10680ee8017025c0054029805e00a411182a509a900be014802f015605b40dc8458805f00a40728483051604940ad40298566008200fc0e9051600ca00dc01f09dd005e0d880168033011401780310195005e00b801b0301005e1618227016e08b433283430626) (ReplayFast.packedGroup 1 0x600140038095024a0a4400080030c5a064c0c88488800f000400385870021))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10616 : (runProg 5 (evenMask 217) (s10616,get4 s10616 0) p10616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h46 h58 h60 h64 h78 h79 h91 h94 h96 h103 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u122 := (R u128 (R u126 (R u94 Z3197 94) 126) 128)
  have u118 := (R u128 (R u126 (R u94 Z3199 94) 126) 128)
  have u110 := (R u128 (R u126 (R u94 Z3200 94) 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s10616 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u103 Z2012 103),Z3884,(R (R (R Z7303 u46 46) u80 80) u110 110)⟩,⟨(R u4 Z345 4),(R (R Z2345 u110 110) u125 125),(R (R (R Z5399 u90 90) u112 112) u120 120),(R u4 Z345 4)⟩,⟨(R u15 Z708 15),(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R Z5801 u112 112) u127 127),(R u15 Z708 15)⟩,⟨(R Z1469 u30 30),Z3534,(R Z6823 u88 88),(R Z1469 u30 30)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 Z2086 57),(R Z4382 u93 93),(R (R (R (R Z7430 u46 46) u80 80) u88 88) u110 110)⟩,⟨(R u65 Z427 65),Z2472,(R (R Z5481 u91 91) u112 112),(R u65 Z427 65)⟩,⟨(R u15 Z725 15),(R u57 Z2926 57),(R Z6042 u80 80),(R u15 Z725 15)⟩,⟨Z1755,Z3644,(R Z6923 u95 95),Z1755⟩⟩,⟨⟨(R u68 Z165 68),(R (R Z2188 u110 110) u122 122),(R (R (R Z5088 u86 86) u91 91) u93 93),(R (R (R Z7728 u46 46) u92 92) u110 110)⟩,⟨Z546,(R Z2610 u122 122),(R (R Z5552 u93 93) u112 112),Z546⟩,⟨(R u4 Z984 4),(R u57 Z3015 57),(R Z6358 u92 92),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z3756,(R (R Z7071 u80 80) u92 92),(R u4 Z1837 4)⟩⟩,⟨⟨(R u65 Z213 65),(R u60 Z2254 60),(R (R Z5221 u91 91) u127 127),(R u65 Z213 65)⟩,⟨(R u15 (R u14 Z603 14) 15),(R (R Z2714 u120 120) u124 124),(R Z5686 u127 127),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1167,Z3337,(R (R Z6690 u46 46) u110 110),Z1167⟩,⟨(R u117 Z1914 117),Z3833,Z7185,(R u117 Z1914 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u103 Z2025 103),(R (R Z4130 u86 86) u91 91),(R (R (R Z7339 u46 46) u88 88) u110 110)⟩,⟨(R u4 Z352 4),Z2404,(R (R Z5419 u91 91) u93 93),(R u4 Z352 4)⟩,⟨(R u15 Z712 15),(R u53 Z2760 53),(R Z5838 u112 112),(R u15 Z712 15)⟩,⟨Z1473,Z3564,(R (R Z6865 u46 46) u110 110),Z1473⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u121 Z2115 121),(R Z4562 u112 112),(R (R Z7456 u80 80) u95 95)⟩,⟨Z440,(R u57 (R u53 Z2512 53) 57),(R (R (R Z5493 u91 91) u112 112) u127 127),Z440⟩,⟨(R u65 Z843 65),(R u121 Z2936 121),(R Z6174 u80 80),(R u65 Z843 65)⟩,⟨Z1763,Z3690,(R Z6940 u80 80),Z1763⟩⟩,⟨⟨(R u68 Z169 68),Z2216,(R (R Z5109 u86 86) u93 93),(R u68 Z169 68)⟩,⟨(R u4 Z555 4),Z2647,(R (R Z5559 u93 93) u112 112),(R u4 Z555 4)⟩,⟨(R u68 Z999 68),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R (R Z6478 u46 46) u88 88) u110 110),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z3763,(R (R Z7091 u46 46) u110 110),(R u68 Z1857 68)⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z2291 u112 112) u124 124),(R (R (R Z5323 u90 90) u91 91) u120 120),(R u14 Z248 14)⟩,⟨(R (R (R Z648 u78 78) u79 79) u93 93),(R u53 Z2726 53),(R Z5757 u120 120),(R (R (R Z648 u78 78) u79 79) u93 93)⟩,⟨Z1186,Z3357,(R (R Z6727 u46 46) u110 110),Z1186⟩,⟨(R Z1948 u46 46),Z3854,(R (R Z7193 u80 80) u95 95),(R Z1948 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2044,(R Z4158 u86 86),(R (R Z7384 u46 46) u110 110)⟩,⟨(R u68 Z373 68),(R u15 Z2411 15),(R (R Z5426 u91 91) u93 93),(R u68 Z373 68)⟩,⟨(R u15 Z716 15),(R u53 Z2817 53),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u15 Z716 15)⟩,⟨(R u15 Z1569 15),Z3591,(R (R Z6879 u46 46) u110 110),(R u15 Z1569 15)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u121 Z2128 121),(R Z4692 u127 127),(R (R (R Z7470 u46 46) u80 80) u110 110)⟩,⟨(R (R Z491 u78 78) u90 90),(R u121 (R u117 Z2551 117) 121),(R (R Z5525 u93 93) u112 112),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z911 u86 86) u90 90),(R u121 Z2943 121),Z6282,(R (R Z911 u86 86) u90 90)⟩,⟨(R u103 Z1808 103),Z3727,(R Z6976 u88 88),(R u103 Z1808 103)⟩⟩,⟨⟨(R u68 Z173 68),Z2224,(R (R Z5153 u86 86) u120 120),(R u68 Z173 68)⟩,⟨(R u4 Z563 4),Z2660,(R (R Z5567 u93 93) u112 112),(R u4 Z563 4)⟩,⟨(R u53 Z1032 53),(R u57 (R u53 Z3122 53) 57),(R Z6590 u95 95),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),Z3780,(R (R (R Z7124 u46 46) u92 92) u110 110),(R u68 Z1863 68)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z2316 u46 46),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z279 u78 78) u86 86)⟩,⟨(R u14 Z654 14),(R u53 Z2732 53),(R Z5768 u112 112),(R u14 Z654 14)⟩,⟨(R u57 Z1242 57),Z3422,(R Z6749 u80 80),(R u57 Z1242 57)⟩,⟨(R (R Z1971 u110 110) u118 118),Z3861,(R Z7200 u80 80),(R (R Z1971 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u103 Z2057 103),(R Z4322 u91 91),(R (R Z7393 u46 46) u110 110)⟩,⟨(R u65 Z418 65),(R u103 Z2438 103),(R Z5465 u91 91),(R u65 Z418 65)⟩,⟨(R u15 Z720 15),Z2878,(R Z5970 u80 80),(R u15 Z720 15)⟩,⟨(R u65 Z1689 65),Z3613,(R Z6908 u95 95),(R u65 Z1689 65)⟩⟩,⟨⟨(R u68 Z161 68),Z2177,(R (R Z5080 u86 86) u90 90),(R (R (R Z7483 u46 46) u80 80) u110 110)⟩,⟨(R (R Z540 u79 79) u91 91),(R Z2582 u58 58),(R (R Z5544 u93 93) u112 112),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z964 u91 91),(R u60 (R u57 Z3003 57) 60),(R (R (R Z6334 u46 46) u80 80) u110 110),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),Z3737,(R Z7038 u80 80),(R u4 Z1827 4)⟩⟩,⟨⟨(R u65 Z206 65),Z2241,(R (R (R Z5177 u86 86) u112 112) u127 127),(R u65 Z206 65)⟩,⟨(R u68 Z581 68),(R u60 Z2668 60),(R (R Z5577 u93 93) u120 120),(R u68 Z581 68)⟩,⟨(R Z1100 u30 30),(R Z3234 u64 64),Z6646,(R Z1100 u30 30)⟩,⟨(R u117 Z1905 117),Z3809,(R (R Z7163 u46 46) u110 110),(R u117 Z1905 117)⟩⟩,⟨⟨(R u4 Z335 4),Z2321,(R (R Z5386 u90 90) u120 120),(R u4 Z335 4)⟩,⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R u117 Z2744 117),(R Z5778 u127 127),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3458,(R (R Z6784 u80 80) u95 95),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u103 Z2007 103),Z3880,(R (R Z7295 u80 80) u88 88),(R u103 Z2007 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u103 Z2013 103),Z3885,(R Z7304 u80 80)⟩,⟨(R u4 Z346 4),(R (R Z2346 u110 110) u125 125),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u4 Z346 4)⟩,⟨(R u15 Z709 15),(R u53 Z2754 53),(R (R Z5822 u112 112) u127 127),(R u15 Z709 15)⟩,⟨(R Z1470 u30 30),Z3546,(R (R (R Z6825 u46 46) u88 88) u110 110),(R Z1470 u30 30)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 Z2089 57),(R Z4398 u93 93),(R (R Z7439 u80 80) u92 92)⟩,⟨(R u65 Z428 65),(R (R Z2477 u46 46) u64 64),(R (R Z5484 u91 91) u120 120),(R u65 Z428 65)⟩,⟨(R u15 Z728 15),(R u57 Z2927 57),(R (R Z6086 u46 46) u110 110),(R u15 Z728 15)⟩,⟨Z1760,Z3651,Z6927,Z1760⟩⟩,⟨⟨(R u68 Z166 68),Z2189,(R (R (R Z5095 u86 86) u91 91) u112 112),(R (R (R Z7783 u46 46) u95 95) u110 110)⟩,⟨(R u4 Z548 4),(R (R Z2611 u118 118) u122 122),(R Z5554 u93 93),(R u4 Z548 4)⟩,⟨(R u4 Z987 4),(R u121 Z3039 121),(R (R Z6386 u46 46) u110 110),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z3758,(R (R Z7073 u80 80) u95 95),(R u68 Z1848 68)⟩⟩,⟨⟨(R u65 Z214 65),Z2264,(R (R Z5231 u93 93) u120 120),(R u65 Z214 65)⟩,⟨(R u14 Z609 14),(R Z2716 u124 124),(R (R Z5692 u112 112) u127 127),(R u14 Z609 14)⟩,⟨(R (R Z1176 u88 88) u95 95),Z3351,(R (R Z6694 u46 46) u110 110),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u117 Z1917 117),Z3835,(R Z7188 u80 80),(R u117 Z1917 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u103 Z2026 103),(R (R Z4134 u86 86) u93 93),(R (R (R Z7349 u46 46) u92 92) u110 110)⟩,⟨(R u4 Z353 4),(R u15 Z2405 15),(R (R Z5421 u91 91) u93 93),(R u4 Z353 4)⟩,⟨(R u15 Z713 15),(R u53 Z2763 53),(R (R Z5839 u112 112) u120 120),(R u15 Z713 15)⟩,⟨(R u15 Z1565 15),Z3566,(R (R Z6870 u46 46) u110 110),(R u15 Z1565 15)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u121 Z2121 121),(R Z4563 u112 112),(R (R (R (R Z7457 u46 46) u80 80) u95 95) u110 110)⟩,⟨(R u14 Z459 14),(R u121 (R u117 Z2538 117) 121),(R (R Z5498 u91 91) u127 127),(R u14 Z459 14)⟩,⟨(R u65 Z849 65),(R u121 Z2937 121),(R (R Z6218 u46 46) u110 110),(R u65 Z849 65)⟩,⟨(R Z1787 u39 39),Z3691,(R Z6941 u80 80),(R Z1787 u39 39)⟩⟩,⟨⟨(R u68 Z170 68),Z2220,(R (R (R Z5114 u86 86) u93 93) u127 127),(R u68 Z170 68)⟩,⟨(R u4 Z557 4),Z2648,(R Z5561 u93 93),(R u4 Z557 4)⟩,⟨(R u68 Z1006 68),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R Z6486 u88 88),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z3775,Z7093,(R u68 Z1859 68)⟩⟩,⟨⟨Z251,(R (R Z2293 u112 112) u124 124),(R (R (R Z5326 u90 90) u91 91) u127 127),Z251⟩,⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R u53 Z2728 53),(R Z5760 u127 127),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R Z1203 u32 32),Z3359,Z6734,(R Z1203 u32 32)⟩,⟨(R Z1949 u46 46),Z3858,(R Z7196 u80 80),(R Z1949 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2052 u39 39),(R (R Z4254 u90 90) u91 91),(R (R Z7388 u46 46) u110 110)⟩,⟨(R u1 Z389 1),(R u15 Z2414 15),(R (R (R Z5427 u91 91) u93 93) u120 120),(R u1 Z389 1)⟩,⟨(R u15 Z717 15),(R u117 (R u103 Z2844 103) 117),(R Z5856 u127 127),(R u15 Z717 15)⟩,⟨(R u15 Z1572 15),Z3593,(R (R Z6897 u46 46) u110 110),(R u15 Z1572 15)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z2136,(R (R Z4718 u120 120) u127 127),(R (R (R Z7475 u46 46) u80 80) u110 110)⟩,⟨(R (R Z492 u78 78) u90 90),Z2560,(R Z5527 u93 93),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z914 u90 90),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z6294 u80 80),(R Z914 u90 90)⟩,⟨Z1815,Z3729,(R Z7004 u95 95),Z1815⟩⟩,⟨⟨(R u68 Z174 68),Z2225,(R (R Z5156 u86 86) u127 127),(R u68 Z174 68)⟩,⟨(R u4 Z564 4),Z2662,(R (R (R Z5568 u93 93) u112 112) u120 120),(R u4 Z564 4)⟩,⟨(R (R Z1070 u86 86) u93 93),(R u57 (R u53 Z3123 53) 57),(R Z6594 u95 95),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u68 Z1864 68),Z3782,(R (R (R Z7141 u46 46) u95 95) u110 110),(R u68 Z1864 68)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z2318 u46 46),(R (R Z5362 u90 90) u127 127),(R (R Z280 u78 78) u86 86)⟩,⟨(R u14 Z657 14),(R u53 Z2735 53),(R Z5769 u112 112),(R u14 Z657 14)⟩,⟨(R u57 Z1248 57),Z3451,(R Z6770 u95 95),(R u57 Z1248 57)⟩,⟨(R Z1973 u118 118),Z3866,(R (R (R Z7244 u46 46) u92 92) u110 110),(R Z1973 u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u103 Z2060 103),(R Z4330 u91 91),Z7395⟩,⟨(R u65 Z421 65),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R Z5466 u91 91) u112 112),(R u65 Z421 65)⟩,⟨(R u15 Z721 15),(R Z2880 u64 64),(R (R Z6014 u46 46) u110 110),(R u15 Z721 15)⟩,⟨Z1712,Z3620,Z6912,Z1712⟩⟩,⟨⟨(R u68 Z162 68),(R (R Z2183 u110 110) u122 122),(R (R (R Z5081 u86 86) u90 90) u112 112),(R (R (R Z7484 u46 46) u80 80) u110 110)⟩,⟨(R Z543 u91 91),(R Z2585 u58 58),(R Z5546 u93 93),(R Z543 u91 91)⟩,⟨(R Z967 u91 91),(R u57 Z3010 57),(R Z6338 u80 80),(R Z967 u91 91)⟩,⟨(R u4 Z1828 4),Z3738,(R Z7042 u92 92),(R u4 Z1828 4)⟩⟩,⟨⟨(R u65 Z207 65),Z2242,(R (R Z5182 u86 86) u127 127),(R u65 Z207 65)⟩,⟨(R u68 Z587 68),(R u60 Z2671 60),(R (R Z5580 u93 93) u127 127),(R u68 Z587 68)⟩,⟨(R Z1101 u30 30),Z3237,(R (R Z6658 u46 46) u110 110),(R Z1101 u30 30)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z3823,(R (R Z7168 u46 46) u110 110),(R u117 (R u103 Z1909 103) 117)⟩⟩,⟨⟨(R u4 Z339 4),Z2334,(R (R Z5389 u90 90) u127 127),(R u4 Z339 4)⟩,⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R u117 Z2745 117),(R (R Z5785 u120 120) u127 127),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1347,Z3465,(R Z6787 u80 80),Z1347⟩,⟨(R u103 Z2008 103),Z3881,(R (R Z7298 u80 80) u95 95),(R u103 Z2008 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u103 Z2021 103),Z3886,(R Z7305 u80 80)⟩,⟨(R u4 Z347 4),(R Z2347 u125 125),(R (R Z5407 u90 90) u127 127),(R u4 Z347 4)⟩,⟨(R u15 Z710 15),(R u53 Z2756 53),(R Z5827 u127 127),(R u15 Z710 15)⟩,⟨(R Z1471 u30 30),Z3550,(R (R (R Z6835 u46 46) u92 92) u110 110),(R Z1471 u30 30)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 Z2095 57),(R (R Z4406 u93 93) u120 120),(R (R (R (R Z7440 u46 46) u80 80) u92 92) u110 110)⟩,⟨(R u65 Z430 65),(R (R Z2478 u46 46) u64 64),(R (R Z5487 u91 91) u127 127),(R u65 Z430 65)⟩,⟨(R u15 (R u14 Z762 14) 15),(R u57 Z2928 57),(R (R Z6154 u46 46) u110 110),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1761,Z3674,(R (R Z6934 u80 80) u88 88),Z1761⟩⟩,⟨⟨(R u68 Z167 68),Z2198,(R (R Z5096 u86 86) u91 91),(R (R (R Z7787 u46 46) u95 95) u110 110)⟩,⟨(R u4 Z551 4),Z2613,(R (R Z5555 u93 93) u120 120),(R u4 Z551 4)⟩,⟨(R u4 Z989 4),(R (R (R Z3050 u91 91) u124 124) u127 127),Z6394,(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z3759,(R Z7077 u80 80),(R u68 Z1853 68)⟩⟩,⟨⟨(R u65 Z218 65),Z2272,(R (R Z5309 u120 120) u127 127),(R u65 Z218 65)⟩,⟨(R u15 Z615 15),(R (R Z2717 u120 120) u124 124),Z5693,(R u15 Z615 15)⟩,⟨(R (R Z1177 u88 88) u95 95),Z3353,(R Z6716 u80 80),(R (R Z1177 u88 88) u95 95)⟩,⟨Z1924,Z3837,(R (R Z7190 u80 80) u88 88),Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u103 Z2028 103),(R Z4142 u86 86),(R Z7365 u95 95)⟩,⟨(R u68 Z361 68),Z2407,(R (R Z5423 u91 91) u93 93),(R u68 Z361 68)⟩,⟨(R u15 Z714 15),(R u53 Z2807 53),(R (R Z5843 u112 112) u120 120),(R u15 Z714 15)⟩,⟨Z1566,Z3568,(R (R Z6874 u46 46) u110 110),Z1566⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u121 Z2125 121),Z4604,(R (R Z7458 u80 80) u95 95)⟩,⟨(R (R Z487 u78 78) u90 90),(R u121 (R u117 Z2544 117) 121),(R (R (R Z5505 u91 91) u120 120) u127 127),(R (R Z487 u78 78) u90 90)⟩,⟨Z864,(R u121 Z2938 121),(R Z6234 u80 80),Z864⟩,⟨(R Z1788 u39 39),Z3707,(R (R (R Z6942 u46 46) u80 80) u110 110),(R Z1788 u39 39)⟩⟩,⟨⟨(R u68 Z171 68),Z2221,(R (R Z5137 u86 86) u127 127),(R u68 Z171 68)⟩,⟨(R u4 Z560 4),Z2649,(R (R Z5562 u93 93) u120 120),(R u4 Z560 4)⟩,⟨(R u68 Z1012 68),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R (R Z6517 u46 46) u92 92) u110 110),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z3776,(R (R (R Z7114 u46 46) u88 88) u110 110),(R u68 Z1860 68)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z2294 u112 112) u124 124),(R (R (R Z5333 u90 90) u93 93) u112 112),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z650 u78 78) u93 93),(R u53 Z2729 53),(R Z5761 u112 112),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1207 u32 32),Z3373,(R Z6739 u95 95),(R Z1207 u32 32)⟩,⟨Z1954,Z3859,(R (R (R Z7198 u46 46) u80 80) u110 110),Z1954⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2053 u39 39),(R (R Z4258 u90 90) u93 93),Z7389⟩,⟨(R u1 Z398 1),(R u15 Z2417 15),(R (R Z5447 u91 91) u112 112),(R u1 Z398 1)⟩,⟨(R u15 Z718 15),(R u117 (R u103 Z2848 103) 117),(R (R Z5859 u120 120) u127 127),(R u15 Z718 15)⟩,⟨(R u15 Z1573 15),Z3595,Z6901,(R u15 Z1573 15)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2140,(R (R Z5078 u86 86) u90 90),(R (R (R Z7479 u46 46) u80 80) u110 110)⟩,⟨(R u15 Z512 15),Z2576,(R (R Z5531 u93 93) u127 127),(R u15 Z512 15)⟩,⟨(R (R Z915 u86 86) u90 90),(R u60 (R u57 Z3000 57) 60),(R (R Z6302 u80 80) u88 88),(R (R Z915 u86 86) u90 90)⟩,⟨(R u4 Z1822 4),Z3733,(R (R (R Z7005 u46 46) u95 95) u110 110),(R u4 Z1822 4)⟩⟩,⟨⟨(R u1 Z176 1),Z2236,(R (R Z5164 u86 86) u127 127),(R u1 Z176 1)⟩,⟨(R u4 Z566 4),Z2665,(R (R (R Z5571 u93 93) u112 112) u127 127),(R u4 Z566 4)⟩,⟨Z1079,(R Z3232 u64 64),(R (R Z6614 u46 46) u110 110),Z1079⟩,⟨(R u53 Z1879 53),Z3783,(R (R Z7154 u46 46) u110 110),(R u53 Z1879 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z2319 u46 46),(R (R Z5378 u90 90) u120 120),(R Z304 u39 39)⟩,⟨(R u14 Z663 14),(R u53 Z2736 53),(R (R Z5773 u112 112) u127 127),(R u14 Z663 14)⟩,⟨(R (R Z1310 u30 30) u58 58),Z3452,(R (R Z6775 u46 46) u110 110),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z1974 u110 110) u118 118),Z3868,(R (R (R Z7261 u46 46) u95 95) u110 110),(R (R Z1974 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z2082 u112 112) u120 120),(R Z4346 u91 91),(R (R (R Z7425 u80 80) u88 88) u95 95)⟩,⟨(R u65 Z422 65),Z2461,(R (R Z5469 u91 91) u120 120),(R u65 Z422 65)⟩,⟨(R u15 Z722 15),(R u57 Z2920 57),Z6034,(R u15 Z722 15)⟩,⟨Z1729,Z3633,(R (R Z6913 u46 46) u110 110),Z1729⟩⟩,⟨⟨(R u68 Z163 68),(R (R Z2185 u110 110) u122 122),(R (R (R Z5084 u86 86) u90 90) u120 120),(R Z7514 u92 92)⟩,⟨(R (R Z544 u79 79) u91 91),(R (R Z2607 u118 118) u122 122),(R (R Z5547 u93 93) u120 120),(R (R Z544 u79 79) u91 91)⟩,⟨Z970,(R u57 Z3011 57),(R Z6342 u80 80),Z970⟩,⟨(R u4 Z1834 4),Z3739,(R Z7059 u95 95),(R u4 Z1834 4)⟩⟩,⟨⟨(R u65 Z208 65),(R u60 Z2245 60),(R (R Z5183 u86 86) u120 120),(R u65 Z208 65)⟩,⟨Z599,(R u60 Z2677 60),(R (R (R Z5583 u93 93) u120 120) u127 127),Z599⟩,⟨Z1129,Z3331,(R (R Z6673 u46 46) u110 110),Z1129⟩,⟨(R u117 (R u103 Z1911 103) 117),Z3829,(R Z7173 u80 80),(R u117 (R u103 Z1911 103) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z2342 u110 110) u125 125),(R (R Z5393 u90 90) u120 120),(R u4 Z340 4)⟩,⟨(R u15 Z706 15),(R u117 Z2747 117),(R Z5789 u112 112),(R u15 Z706 15)⟩,⟨Z1349,Z3530,(R (R (R Z6789 u46 46) u80 80) u110 110),Z1349⟩,⟨(R u103 Z2010 103),Z3882,(R Z7301 u80 80),(R u103 Z2010 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u103 Z2024 103),(R (R Z4126 u86 86) u90 90),(R (R Z7316 u46 46) u110 110)⟩,⟨(R u4 Z351 4),Z2401,(R (R (R Z5414 u90 90) u120 120) u127 127),(R u4 Z351 4)⟩,⟨(R u15 Z711 15),(R u53 Z2757 53),(R (R Z5834 u120 120) u127 127),(R u15 Z711 15)⟩,⟨(R Z1472 u30 30),Z3563,(R (R (R Z6852 u46 46) u95 95) u110 110),(R Z1472 u30 30)⟩⟩,⟨⟨Z88,(R u121 Z2112 121),(R Z4561 u112 112),(R (R Z7455 u80 80) u95 95)⟩,⟨(R u65 Z431 65),(R (R Z2480 u46 46) u64 64),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u65 Z431 65)⟩,⟨(R u65 Z840 65),(R (R u57 Z2929 57) u58 58),Z6170,(R u65 Z840 65)⟩,⟨Z1762,Z3675,(R (R Z6937 u80 80) u95 95),Z1762⟩⟩,⟨⟨(R u68 Z168 68),Z2212,(R (R (R Z5101 u86 86) u91 91) u127 127),(R (R (R Z7791 u46 46) u95 95) u110 110)⟩,⟨(R u4 Z554 4),Z2623,(R (R Z5558 u93 93) u127 127),(R u4 Z554 4)⟩,⟨(R u4 Z990 4),(R u60 Z3072 60),(R (R Z6434 u46 46) u110 110),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z3762,(R (R (R Z7078 u46 46) u80 80) u110 110),(R u68 Z1854 68)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z2289 u112 112) u124 124),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u65 Z219 65)⟩,⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z2718 u120 120) u124 124),(R (R Z5704 u120 120) u127 127),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R (R Z1180 u88 88) u95 95),Z3355,(R Z6719 u88 88),(R (R Z1180 u88 88) u95 95)⟩,⟨Z1937,Z3841,(R (R Z7191 u80 80) u92 92),Z1937⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u103 Z2029 103),(R Z4150 u86 86),(R Z7367 u95 95)⟩,⟨(R u68 Z367 68),(R u15 Z2408 15),(R (R (R Z5424 u91 91) u93 93) u112 112),(R u68 Z367 68)⟩,⟨(R u15 Z715 15),(R u53 Z2808 53),(R (R Z5846 u112 112) u127 127),(R u15 Z715 15)⟩,⟨(R u15 Z1567 15),Z3589,(R (R Z6878 u46 46) u110 110),(R u15 Z1567 15)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u121 Z2126 121),(R Z4690 u127 127),(R (R Z7459 u80 80) u95 95)⟩,⟨(R Z488 u78 78),(R u121 (R u117 Z2550 117) 121),(R Z5524 u93 93),(R Z488 u78 78)⟩,⟨Z882,(R u121 Z2942 121),(R (R Z6278 u46 46) u110 110),Z882⟩,⟨Z1789,Z3719,(R Z6943 u80 80),Z1789⟩⟩,⟨⟨(R u68 Z172 68),Z2222,(R Z5151 u86 86),(R u68 Z172 68)⟩,⟨(R u4 Z561 4),Z2659,(R (R Z5565 u93 93) u127 127),(R u4 Z561 4)⟩,⟨(R (R Z1018 u88 88) u92 92),(R u57 (R u53 Z3116 53) 57),(R (R (R Z6518 u46 46) u92 92) u110 110),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u68 Z1862 68),Z3778,(R Z7123 u92 92),(R u68 Z1862 68)⟩⟩,⟨⟨(R Z276 u78 78),Z2295,(R (R (R Z5336 u90 90) u93 93) u120 120),(R Z276 u78 78)⟩,⟨(R u14 Z653 14),(R u53 Z2731 53),(R Z5767 u127 127),(R u14 Z653 14)⟩,⟨(R u57 Z1239 57),Z3385,(R (R Z6744 u46 46) u110 110),(R u57 Z1239 57)⟩,⟨Z1963,Z3860,(R Z7199 u80 80),Z1963⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z2056,(R (R Z4310 u90 90) u127 127),(R (R Z7392 u46 46) u110 110)⟩,⟨(R u65 Z415 65),(R u15 Z2420 15),(R (R Z5453 u91 91) u127 127),(R u65 Z415 65)⟩,⟨(R u15 Z719 15),Z2869,(R (R Z5865 u120 120) u127 127),(R u15 Z719 15)⟩,⟨(R u1 Z1663 1),Z3596,(R Z6902 u80 80),(R u1 Z1663 1)⟩⟩,⟨⟨(R u4 Z158 4),(R (R Z2157 u46 46) u58 58),(R (R Z5079 u86 86) u90 90),(R Z7480 u80 80)⟩,⟨Z517,(R Z2581 u58 58),(R Z5543 u93 93),Z517⟩,⟨Z956,(R u60 (R u57 Z3002 57) 60),(R Z6318 u80 80),Z956⟩,⟨(R u4 Z1825 4),Z3735,(R (R Z7031 u46 46) u110 110),(R u4 Z1825 4)⟩⟩,⟨⟨(R u65 Z202 65),Z2239,(R (R Z5171 u86 86) u127 127),(R u65 Z202 65)⟩,⟨(R u68 Z574 68),Z2666,(R (R Z5576 u93 93) u127 127),(R u68 Z574 68)⟩,⟨Z1088,(R Z3233 u64 64),(R (R Z6638 u46 46) u110 110),Z1088⟩,⟨(R u117 (R u103 Z1900 103) 117),Z3806,(R (R Z7159 u46 46) u110 110),(R u117 (R u103 Z1900 103) 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z2320 u46 46),(R (R Z5381 u90 90) u127 127),(R Z328 u79 79)⟩,⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R u117 Z2742 117),(R Z5775 u120 120),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R (R Z1311 u30 30) u58 58),Z3456,(R (R Z6781 u80 80) u88 88),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z1975 u110 110) u118 118),Z3875,(R Z7262 u95 95),(R (R Z1975 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z2083,(R (R Z4366 u91 91) u127 127),(R (R Z7428 u80 80) u88 88)⟩,⟨(R u65 Z424 65),Z2463,(R (R Z5477 u91 91) u120 120),(R u65 Z424 65)⟩,⟨(R u15 Z724 15),(R u57 Z2922 57),Z6038,(R u15 Z724 15)⟩,⟨Z1734,Z3642,(R Z6917 u80 80),Z1734⟩⟩,⟨⟨(R u68 Z164 68),(R (R Z2187 u110 110) u122 122),(R (R (R Z5087 u86 86) u90 90) u127 127),(R (R (R Z7723 u46 46) u92 92) u110 110)⟩,⟨(R (R Z545 u79 79) u91 91),(R (R Z2608 u118 118) u122 122),(R (R Z5550 u93 93) u127 127),(R (R Z545 u79 79) u91 91)⟩,⟨(R u4 Z980 4),(R u57 Z3012 57),(R Z6354 u88 88),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z3741,(R (R Z7064 u46 46) u110 110),(R u4 Z1836 4)⟩⟩,⟨⟨(R u65 Z212 65),(R u60 Z2248 60),(R (R (R Z5189 u86 86) u120 120) u127 127),(R u65 Z212 65)⟩,⟨(R u15 (R u14 Z602 14) 15),(R (R Z2713 u120 120) u124 124),(R Z5671 u127 127),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1135,Z3333,(R (R Z6674 u46 46) u110 110),Z1135⟩,⟨(R u117 (R u103 Z1913 103) 117),Z3830,(R Z7179 u95 95),(R u117 (R u103 Z1913 103) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z2344 u110 110) u125 125),(R (R Z5396 u90 90) u127 127),(R u4 Z341 4)⟩,⟨(R u15 Z707 15),(R u117 Z2748 117),(R Z5795 u127 127),(R u15 Z707 15)⟩,⟨(R u60 Z1398 60),Z3531,(R (R Z6802 u46 46) u110 110),(R u60 Z1398 60)⟩,⟨(R u103 Z2011 103),Z3883,(R Z7302 u80 80),(R u103 Z2011 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10616 ok10616)
