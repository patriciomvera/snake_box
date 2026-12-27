import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28419 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 86866653331463) (lf 103358254252058) (lf 90117)) (node (lf 783718705347707014) (lf 86865042833438) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121509793849485) (lf 963872583295090746) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056371) (lf 124809335324742) (lf 2056371) (lf 2056371))) (node (node (lf 1253521) (lf 8926117942) (lf 7969822198936891752496) (lf 1253521)) (node (lf 8781442908838841073806) (lf 86869741076510) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269451923604) (lf 1026940570130219098) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3260685) (lf 738667308863750156) (lf 3260685) (lf 3260685))) (node (node (lf 1812111379) (lf 119855693938778) (lf 7969930296323065118788) (lf 1812111379)) (node (lf 66524279119897) (lf 125352647884844) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876195) (lf 1022418280415428628) (lf 1876195) (lf 1876195)) (node (lf 3178821) (lf 6789194530728616263694) (lf 3178821) (lf 3178821))) (node (node (lf 4093878299) (lf 98964099989532) (lf 4093878299) (lf 4093878299)) (node (lf 13758931139) (lf 963869284357554228) (lf 13758931139) (lf 13758931139)) (node (lf 1958091) (lf 1022431475763118118) (lf 1958091) (lf 1958091)) (node (lf 3375485) (lf 828744798566563862) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1204359) (lf 112155286667271) (lf 14899970074) (lf 1204359)) (node (lf 11342766245) (lf 783713204902936606) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551622) (lf 112158239735884) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523817079) (lf 16846143708) (lf 8523817079) (lf 8523817079))) (node (node (lf 13624270987) (lf 102263641718842) (lf 999907980739133488) (lf 13624270987)) (node (lf 3959857203) (lf 98964368425004) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 126452293927014) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 990888684440387596) (lf 3293463) (lf 3293463))) (node (node (lf 12147957909) (lf 125352782102535) (lf 12147957909) (lf 12147957909)) (node (lf 137451571470514) (lf 7527109347266800336942) (lf 137451571470514) (lf 137451571470514)) (node (lf 9003056068993060733092) (lf 1022418280549646358) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178833) (lf 999913476015652878) (lf 3178833) (lf 3178833))) (node (node (lf 34636696870935) (lf 981886979388424220) (lf 34636696870935) (lf 34636696870935)) (node (lf 1035937878814244998) (lf 102261024309302) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941709) (lf 124809335144496) (lf 1941709) (lf 1941709)) (node (lf 8926511111) (lf 6789194535126662774806) (lf 8926511111) (lf 8926511111)))) (node (node (node (lf 1220741) (lf 95666437537838) (lf 7674692301558441803812) (lf 1220741)) (node (lf 11745452195) (lf 86869740535838) (lf 11745452195) (lf 11745452195)) (node (lf 6107619411) (lf 1035945568885194830) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543862660726840) (lf 6493920523659648335884) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 43432789811215) (lf 112159112527948) (lf 122060556140600) (lf 43432789811215)) (node (lf 93091568025198314593337364) (lf 1026922976333217836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769369) (lf 1022424876948422668) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211559) (lf 122055186432012) (lf 3211559) (lf 3211559))) (node (node (lf 963857191810515078) (lf 86867861291036) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685099188) (lf 963865985822670894) (lf 12685099188) (lf 12685099188)) (node (lf 9076870067985174806694) (lf 124807186710554) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 120956211380244) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 126450682937372) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 117656200593462) (lf 14027399367) (lf 14027399367)) (node (lf 15906709713) (lf 1044959920468590648) (lf 15906709713) (lf 15906709713)) (node (lf 112159246352412) (lf 999906879482658838) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 598023) (lf 98961281417221) (lf 7969822193439333613606) (lf 598023)) (node (lf 90673421238059478307602444) (lf 86869472296990) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832787653) (lf 981902372954128470) (lf 14832787653) (lf 14832787653)) (node (lf 14093884496544902529086) (lf 999881590043754508) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5435957263) (lf 9060712526) (lf 1044957171957956668) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 8053702700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126021967399051466) (lf 1022413881966198798) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3178809) (lf 6051207674188580175886) (lf 3178809) (lf 3178809))) (node (node (lf 14563877013) (lf 8321859612) (lf 14563877013) (lf 14563877013)) (node (lf 1515697) (lf 98964502659124) (lf 1515697) (lf 1515697)) (node (lf 893003) (lf 1022420480512458788) (lf 893003) (lf 893003)) (node (lf 3359083) (lf 846758097967349780) (lf 3359083) (lf 3359083))) (node (node (lf 125906229469349) (lf 125351037239324) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107521035) (lf 8456732726) (lf 6107521035) (lf 6107521035)) (node (lf 974899) (lf 124809065988158) (lf 974899) (lf 974899)) (node (lf 8321728519) (lf 972868784883023898) (lf 8321728519) (lf 8321728519))))) (node (node (node (node (lf 286727) (lf 1026907583170199557) (lf 122058407641114) (lf 286727)) (node (lf 1035923583015338118) (lf 86867861405726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 1026922976333529146) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056518695862450) (lf 1022435876628267088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1646745) (lf 125353251864630) (lf 7231970450385677025328) (lf 1646745)) (node (lf 1450033) (lf 837765192095219756) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 125352647884896) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 990882087370522636) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 9060712544) (lf 122060556238916) (lf 14161191059)) (node (lf 12416622761) (lf 8322482220) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 1022431474555158548) (lf 1876069) (lf 1876069)) (node (lf 3293509) (lf 7674638246268285353998) (lf 3293509) (lf 3293509))) (node (node (lf 1946329101) (lf 112155286749212) (lf 1946329101) (lf 1946329101)) (node (lf 15369576645) (lf 981883682867068980) (lf 15369576645) (lf 15369576645)) (node (lf 2056395) (lf 138003608813606) (lf 2056395) (lf 2056395)) (node (lf 3473789) (lf 936831191234068502) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1335435) (lf 125353251864620) (lf 6789194542823244169252) (lf 1335435)) (node (lf 11879653541) (lf 810734799580200990) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 963882478497087564) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800679) (lf 5534662810227242549260) (lf 8523800679) (lf 8523800679))) (node (node (lf 42334217805837) (lf 102262634921991) (lf 999917876343930928) (lf 42334217805837)) (node (lf 12550840499) (lf 5234933804) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1022399588180606988) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 7674674273965792755724) (lf 3244315) (lf 3244315))) (node (node (lf 84022336846697872777953286) (lf 126452763705446) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 837765194645454894) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798918) (lf 1022431474689376278) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 675621309711040532) (lf 3342673) (lf 3342673))) (node (node (lf 10671538318) (lf 102262903357468) (lf 10671538318) (lf 10671538318)) (node (lf 1646665) (lf 963882476215304246) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 1044959919931719728) (lf 7449927759) (lf 7449927759)) (node (lf 2953019399) (lf 7305703369191469744150) (lf 2953019399) (lf 2953019399)))) (node (node (node (lf 122887) (lf 95666437881902) (lf 122056797044772) (lf 122887)) (node (lf 12550758539) (lf 8043618172535514284062) (lf 12550758539) (lf 12550758539)) (node (lf 6107586579) (lf 119854821228622) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 7674512144379207122956) (lf 1007675) (lf 1007675))) (node (node (lf 96216999387275) (lf 117656670355534) (lf 120958896029756) (lf 96216999387275)) (node (lf 101716973740181) (lf 102263037575212) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384921) (lf 1130522263121756172) (lf 14564384921) (lf 14564384921)) (node (lf 3457325) (lf 990906276626694156) (lf 3457325) (lf 3457325))) (node (node (lf 3825410071) (lf 95660598984732) (lf 3825410071) (lf 3825410071)) (node (lf 34638576082975) (lf 95665565466670) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731273498665) (lf 124808529051674) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408225) (lf 738671706910261268) (lf 3408225) (lf 3408225))) (node (node (lf 11476983971) (lf 981902372551442460) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 119855223881782) (lf 14564270277) (lf 14564270277)) (node (lf 15906513073) (lf 1022431477239513148) (lf 15906513073) (lf 15906513073)) (node (lf 117656804573212) (lf 999907978994302998) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 335897) (lf 981883683739484212) (lf 936839987327385638) (lf 335897)) (node (lf 34637904994319) (lf 963857189729648670) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443482329) (lf 117656066457686) (lf 16443482329) (lf 16443482329)) (node (lf 3416479) (lf 792710503452590092) (lf 3416479) (lf 3416479))) (node (node (lf 401425) (lf 981902375437156438) (lf 120959567183934) (lf 401425)) (node (lf 34638441930791) (lf 117655797940268) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832845004) (lf 1022425976594284558) (lf 14832845004) (lf 14832845004)) (node (lf 3309881) (lf 990874390923231246) (lf 3309881) (lf 3309881))) (node (node (lf 50029859676187) (lf 95662746484764) (lf 50029859676187) (lf 50029859676187)) (node (lf 97322144410151951708749891) (lf 837768495193604148) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 909387) (lf 1022431475628900388) (lf 909387) (lf 909387)) (node (lf 3482023) (lf 999902481301864468) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682161262724) (lf 8456503324) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698504387) (lf 918836586618650682) (lf 14698504387) (lf 14698504387)) (node (lf 111830139851395718072385586) (lf 16846143550) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 8455946247) (lf 846773490995822618) (lf 8455946247) (lf 8455946247))))) (node (node (node (node (lf 548875) (lf 86870479306782) (lf 14898675738) (lf 548875)) (node (lf 3825541159) (lf 86869874671646) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629901) (lf 1026922978078392378) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121131061) (lf 138003609157712) (lf 8121131061) (lf 8121131061))) (node (node (lf 1006739467) (lf 9060712502) (lf 990895283926171696) (lf 1006739467)) (node (lf 1369121227708629008) (lf 98959670804524) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610110882003) (lf 8322482272) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227925) (lf 6936723446222775697420) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 9060728928) (lf 8560262142076933308496) (lf 1220629)) (node (lf 34638710399003) (lf 810743598760230958) (lf 34638710399003) (lf 34638710399003)) (node (lf 107598678076771388835266596) (lf 124809469132820) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 990895281644470286) (lf 3227975) (lf 3227975))) (node (node (lf 10478020865789331144716) (lf 6442893340) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 56630687948871) (lf 98964100350004) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 1022420481317765168) (lf 1941613) (lf 1941613)) (node (lf 3383707) (lf 6125057705276382412822) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 126450682658823) (lf 8560081973902582349860) (lf 1597603)) (node (lf 15637815465) (lf 810734802801426462) (lf 15637815465) (lf 15637815465)) (node (lf 101553310987325458780586000) (lf 1035940071327137868) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 6936615359831718608908) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017453136398098436) (lf 102263037575175) (lf 7969840217733447778360) (lf 81000834017453136398098436)) (node (lf 12550824083) (lf 125351036895276) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 1022408384273760268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244321) (lf 846753699920838668) (lf 3244321) (lf 3244321))) (node (node (lf 87421443301523) (lf 8926511224) (lf 87421443301523) (lf 87421443301523)) (node (lf 33539064438813) (lf 837765196658720814) (lf 33539064438813) (lf 33539064438813)) (node (lf 135805324288199) (lf 138003608682518) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227993) (lf 747678904554307604) (lf 3227993) (lf 3227993))) (node (node (lf 6509813789) (lf 1026932871938015260) (lf 6509813789) (lf 6509813789)) (node (lf 7047028807) (lf 117653516173366) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 1022424879901212728) (lf 7449731119) (lf 7449731119)) (node (lf 98959536390151) (lf 7674674279463350894614) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 1171591) (lf 95666572329006) (lf 6789194543922755797030) (lf 1171591)) (node (lf 26941055082509) (lf 837756400565698590) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 8322285646) (lf 1728659) (lf 1728659)) (node (lf 14020088513050675347516) (lf 8559955859918876213260) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 711647915559436422) (lf 9060483150) (lf 8560172059089269456956) (lf 711647915559436422)) (node (lf 103916265447573) (lf 1026932871938015276) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558312547387064394) (lf 138003608600588) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244337) (lf 999917873928011788) (lf 3244337) (lf 3244337))) (node (node (lf 5972893717) (lf 112155286667292) (lf 5972893717) (lf 5972893717)) (node (lf 69823216672815) (lf 1035923580263383086) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257893) (lf 15235514394) (lf 15638257893) (lf 15638257893)) (node (lf 3424613) (lf 747678906165018644) (lf 3424613) (lf 3424613))) (node (node (lf 1351717) (lf 117656066375708) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 8322285622) (lf 15638143177) (lf 15638143177)) (node (lf 1712305) (lf 124809335242812) (lf 1712305) (lf 1712305)) (node (lf 125351036682245) (lf 122060555862038) (lf 125351036682245) (lf 125351036682245)))) (node (node (node (lf 1187975) (lf 98965107179572) (lf 7969930279830390702118) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 1026907583170740254) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443449493) (lf 1026938371241181270) (lf 16443449493) (lf 16443449493)) (node (lf 3211529) (lf 891789696731136012) (lf 3211529) (lf 3211529))) (node (node (lf 11879456911) (lf 117656670666838) (lf 120960775290942) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 1026940568519524396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967062686) (lf 1130522263255973902) (lf 14967062686) (lf 14967062686)) (node (lf 3506491) (lf 120955808727054) (lf 3506491) (lf 3506491))) (node (node (lf 50029725442059) (lf 98959670804508) (lf 50029725442059) (lf 50029725442059)) (node (lf 8338874188302428700867) (lf 918833288352202804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 138003608797220) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3252619) (lf 990906277163565076) (lf 3252619) (lf 3252619))) (node (node (lf 56628540203047) (lf 126451891093532) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 102261024473146) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 1022431477776384068) (lf 2007251) (lf 2007251)) (node (lf 783713205641134110) (lf 120958090608666) (lf 783713205641134110) (lf 783713205641134110))))) (node (node (node (node (lf 1138821) (lf 98964972404780) (lf 122059749982234) (lf 1138821)) (node (lf 7046766629) (lf 783713201815928862) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 102262903865402) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 124809469689944) (lf 2007269) (lf 2007269))) (node (node (lf 9597722763) (lf 9060728886) (lf 891809487940730928) (lf 9597722763)) (node (lf 1450153) (lf 963869282075574316) (lf 1450153) (lf 1450153)) (node (lf 122610110881943) (lf 1035953267077333092) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162391) (lf 6789194529629104635916) (lf 3162391) (lf 3162391))) (node (node (lf 10182836929063844724740) (lf 125352379449351) (lf 1044956074325377112) (lf 10182836929063844724740)) (node (lf 94905178115550791936065562) (lf 95663954509870) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 128108474179749) (lf 137998775828502) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457357) (lf 7305793436785970806798) (lf 3457357) (lf 3457357))) (node (node (lf 4228112411) (lf 8456159260) (lf 4228112411) (lf 4228112411)) (node (lf 118210990497987) (lf 98964368982068) (lf 118210990497987) (lf 118210990497987)) (node (lf 8389501005) (lf 1022431476434206768) (lf 8389501005) (lf 8389501005)) (node (lf 3506559) (lf 7231871356900223533078) (lf 3506559) (lf 3506559)))) (node (node (node (lf 172037) (lf 9060712492) (lf 990893084097576996) (lf 172037)) (node (lf 3154485291) (lf 963857187447685150) (lf 3154485291) (lf 3154485291)) (node (lf 14027432137) (lf 112158642733132) (lf 14027432137) (lf 14027432137)) (node (lf 66527500640313) (lf 5534689831825006821388) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 112159649513604) (lf 1026932874152804428) (lf 990900782021263416) (lf 112159649513604)) (node (lf 33538930286613) (lf 918836583665713196) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 1130504670935449612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195173) (lf 999902480764993548) (lf 3195173) (lf 3195173))) (node (node (lf 711652314142883974) (lf 86864371630108) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570810925) (lf 95663954706478) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805189808295) (lf 124805710135322) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 81368021418004) (lf 3359067) (lf 3359067))) (node (node (lf 1297053187236364304) (lf 117653516173340) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 5973352521) (lf 8456355894) (lf 5973352521) (lf 5973352521)) (node (lf 1958121) (lf 1130517868027969592) (lf 1958121) (lf 1958121)) (node (lf 102258473926661) (lf 936831191234363414) (lf 102258473926661) (lf 102258473926661)))) (node (node (node (lf 57349) (lf 95666572345390) (lf 8560081975002093977638) (lf 57349)) (node (lf 90671650296583557193433100) (lf 918821193724297246) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698569923) (lf 126452159529038) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884832141422) (lf 6789077436038792790028) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1187857) (lf 9060679758) (lf 990910677894496316) (lf 1187857)) (node (lf 134702322458773) (lf 112158642372652) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610379350227) (lf 1022399588314824718) (lf 122610379350227) (lf 122610379350227)) (node (lf 3424565) (lf 666610814337318926) (lf 3424565) (lf 3424565))) (node (node (lf 10268893333) (lf 6442811420) (lf 10268893333) (lf 10268893333)) (node (lf 11732696719070832541726) (lf 98962489393204) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15638241449) (lf 138004279394330) (lf 15638241449) (lf 15638241449)) (node (lf 3457383) (lf 828743699457835028) (lf 3457383) (lf 3457383))) (node (node (lf 55528894341157) (lf 1035947767908483100) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167996995) (lf 126452159529014) (lf 5167996995) (lf 5167996995)) (node (lf 958547) (lf 124807723647038) (lf 958547) (lf 958547)) (node (lf 8926461980) (lf 792724797103849498) (lf 8926461980) (lf 8926461980)))) (node (node (node (lf 1187973) (lf 102263507337270) (lf 828759092620623920) (lf 1187973)) (node (lf 96218744414351) (lf 8486529181489698734110) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854691524) (lf 1026940568519573594) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3326217) (lf 122055186137100) (lf 3326217) (lf 3326217))) (node (node (lf 14027202705) (lf 1026940568519524359) (lf 127558247841854) (lf 14027202705)) (node (lf 66524279136309) (lf 8053850156) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859683) (lf 1022399588717477908) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 6789149494732342476814) (lf 3309887) (lf 3309887))) (node (node (lf 85232590831888008332066826) (lf 981883680853491740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953832472922519257092) (lf 98964100202548) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941707) (lf 1022420480646676518) (lf 1941707) (lf 1941707)) (node (lf 3449251) (lf 122060555845652) (lf 3449251) (lf 3449251))) (node (node (lf 88859811120685952419553286) (lf 8456699932) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301387) (lf 102263037739066) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023635) (lf 138003609059396) (lf 2023635) (lf 2023635)) (node (lf 86870478733342) (lf 936849882931986458) (lf 86870478733342) (lf 86870478733342)))))) (node (node (node (node (node (lf 548869) (lf 86870478929950) (lf 936852081955274778) (lf 548869)) (node (lf 8486285992611741450374) (lf 837756396002181150) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 981886979791339578) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859795) (lf 124809469542470) (lf 1859795) (lf 1859795))) (node (node (lf 1384593) (lf 5234933767) (lf 990893084902883376) (lf 1384593)) (node (lf 1071953480082866318) (lf 86869875294238) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1098999269854576788) (lf 119855089909850) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3293453) (lf 7231862344203410636812) (lf 3293453) (lf 3293453))) (node (node (lf 1812127763) (lf 125351037239301) (lf 8560226106682844512324) (lf 1812127763)) (node (lf 11511025036863824265240) (lf 125352782102572) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1892579) (lf 1022420479438716948) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 6936768483318561112078) (lf 3195205) (lf 3195205))) (node (node (lf 15944730714125) (lf 98964368424988) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 963869284625989684) (lf 15369543875) (lf 15369543875)) (node (lf 1958059) (lf 1022435873809694758) (lf 1958059) (lf 1958059)) (node (lf 3391869) (lf 846759197344481302) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1335431) (lf 8926117932) (lf 127558113624090) (lf 1335431)) (node (lf 11879653543) (lf 783713205037154334) (lf 11879653543) (lf 11879653543)) (node (lf 12322785372643846045710) (lf 112158508171340) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8121147495) (lf 127558584336488) (lf 8121147495) (lf 8121147495))) (node (node (lf 909820592747806859) (lf 981886982274367546) (lf 990906279042613296) (lf 909820592747806859)) (node (lf 3557187619) (lf 98964502642732) (lf 3557187619) (lf 3557187619)) (node (lf 122609976631447) (lf 8456732792) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326231) (lf 999895883695128588) (lf 3326231) (lf 3326231))) (node (node (lf 810731505810817156) (lf 125353386295396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 137451571470506) (lf 837765193437495342) (lf 137451571470506) (lf 137451571470506)) (node (lf 9003074083391570215076) (lf 137998776123414) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 990910674807488526) (lf 3211601) (lf 3211601))) (node (node (lf 34636696870927) (lf 102261024309276) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486466154191170060422) (lf 102262634922038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 138003474677808) (lf 15906676941) (lf 15906676941)) (node (lf 86870478536732) (lf 6936768487716607623190) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 1351813) (lf 95661135872007) (lf 7969840206738331500580) (lf 1351813)) (node (lf 12550791339) (lf 86869874753566) (lf 12550791339) (lf 12550791339)) (node (lf 5839151171) (lf 117655797940302) (lf 5839151171) (lf 5839151171)) (node (lf 1024123) (lf 6789068428839538032652) (lf 1024123) (lf 1024123))) (node (node (lf 43433863667727) (lf 112159246745676) (lf 1044956072177893432) (lf 43433863667727)) (node (lf 93091568025196665124454420) (lf 1035930175722176556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691792317210438467608) (lf 1022425976460066828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227943) (lf 999906878811570188) (lf 3227943) (lf 3227943))) (node (node (lf 1253401) (lf 86869471903772) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 963865986091106350) (lf 34638576148527) (lf 34638576148527)) (node (lf 1908841) (lf 138001326243866) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 122055723008020) (lf 3539291) (lf 3539291))) (node (node (lf 11208532131) (lf 8053702684) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 119853210615862) (lf 14564270279) (lf 14564270279)) (node (lf 15906709681) (lf 124807186726972) (lf 15906709681) (lf 15906709681)) (node (lf 5234720775) (lf 7674737329858134196246) (lf 5234720775) (lf 5234720775)))) (node (node (node (lf 335877) (lf 98964972617780) (lf 990893084231794726) (lf 335877)) (node (lf 1433647) (lf 86869740732446) (lf 1433647) (lf 1433647)) (node (lf 14832787605) (lf 981902374564741206) (lf 14832787605) (lf 14832787605)) (node (lf 3195139) (lf 8559964867118130970636) (lf 3195139) (lf 3195139))) (node (node (lf 139277) (lf 8926511182) (lf 972885277557686334) (lf 139277)) (node (lf 9002857884217955877012) (lf 8322138156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020867820241098) (lf 1022418280012775438) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211577) (lf 6124994650483552600078) (lf 3211577) (lf 3211577))) (node (node (lf 14564139161) (lf 8456077340) (lf 14564139161) (lf 14564139161)) (node (lf 12617973936) (lf 837768493180338228) (lf 12617973936) (lf 12617973936)) (node (lf 892971) (lf 124805576114212) (lf 892971) (lf 892971)) (node (lf 3391851) (lf 7674692292762348781588) (lf 3391851) (lf 3391851))) (node (node (lf 810740302977712260) (lf 126450683084828) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13758980291) (lf 918836583800078394) (lf 13758980291) (lf 13758980291)) (node (lf 811091) (lf 138003205521470) (lf 811091) (lf 811091)) (node (lf 9060712476) (lf 120957419438106) (lf 9060712476) (lf 9060712476))))) (node (node (node (node (lf 548871) (lf 86869471903751) (lf 114354578505754) (lf 548871)) (node (lf 1384489) (lf 1026907583170314270) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 102262635233338) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 124809335406672) (lf 2007157) (lf 2007157))) (node (node (lf 1646761) (lf 8053506055) (lf 7305757426680649449520) (lf 1646761)) (node (lf 11215841098488869093392) (lf 918829986595848236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788998) (lf 125352782102624) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326223) (lf 999889286625263628) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 8456503301) (lf 999917877820325958) (lf 12013723795)) (node (lf 12416622745) (lf 8456699948) (lf 12416622745) (lf 12416622745)) (node (lf 57731139018789) (lf 1022435872601735188) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 990888684574605326) (lf 3342661) (lf 3342661))) (node (node (lf 4093878293) (lf 5234933788) (lf 4093878293) (lf 4093878293)) (node (lf 15369609413) (lf 981883683135504436) (lf 15369609413) (lf 15369609413)) (node (lf 2056363) (lf 1044959919260631078) (lf 2056363) (lf 2056363)) (node (lf 3506557) (lf 972859988789903382) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597579) (lf 125351036813319) (lf 6936768495413189017636) (lf 1597579)) (node (lf 12416524453) (lf 810734800788160542) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412361) (lf 963882478765523020) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800663) (lf 6051171644292049518604) (lf 8523800663) (lf 8523800663))) (node (node (lf 80999653353768227677749252) (lf 102263507877946) (lf 122060556075056) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 117653515976748) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 1130485979237498892) (lf 135804653068439) (lf 135804653068439)) (node (lf 3490077) (lf 7969822179145682452492) (lf 3490077) (lf 3490077))) (node (node (lf 84023517438318590189256710) (lf 126452897923174) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064504365) (lf 8412553062806469427246) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798886) (lf 1022435872735952918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424599) (lf 6789077440436839301140) (lf 3424599) (lf 3424599))) (node (node (lf 14899470486) (lf 102263037575196) (lf 14899470486) (lf 14899470486)) (node (lf 4899528773) (lf 112156629106742) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 1022420481854636088) (lf 7449927727) (lf 7449927727)) (node (lf 9060057116) (lf 7674638250666331865110) (lf 9060057116) (lf 9060057116)))) (node (node (node (lf 188423) (lf 1026916381478387758) (lf 999907979933827108) (lf 188423)) (node (lf 837765199679471754) (lf 837756398552432670) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761491) (lf 119855089664078) (lf 1761491) (lf 1761491)) (node (lf 2056411) (lf 7969660049559096819724) (lf 2056411) (lf 2056411))) (node (node (lf 96217938927759) (lf 117656804573262) (lf 122058407657532) (lf 96217938927759)) (node (lf 103915996995749) (lf 112155421147180) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311374549144) (lf 124809334849548) (lf 119311374549144) (lf 119311374549144)) (node (lf 3457327) (lf 999913475881435148) (lf 3457327) (lf 3457327))) (node (node (lf 5972893719) (lf 98959536521244) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 95665833902126) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500754985) (lf 138002668584986) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473761) (lf 7674584206371291693076) (lf 3473761) (lf 3473761))) (node (node (lf 12013854883) (lf 117654187327516) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 125351037239350) (lf 15638012101) (lf 15638012101)) (node (lf 1908945) (lf 1130517868296405052) (lf 1908945) (lf 1908945)) (node (lf 119852807454727) (lf 990906277297782806) (lf 119852807454727) (lf 119852807454727)))) (node (node (node (lf 598041) (lf 98964972765236) (lf 120957419634726) (lf 598041)) (node (lf 34637770743823) (lf 963857189998084126) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832836757) (lf 117656200675414) (lf 14832836757) (lf 14832836757)) (node (lf 3514795) (lf 828739301008424972) (lf 3514795) (lf 3514795))) (node (node (lf 663569) (lf 1026938371845161046) (lf 122059078811710) (lf 663569)) (node (lf 34638441930775) (lf 117656066375724) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245099679) (lf 1022431474152505358) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359035) (lf 999881590177972238) (lf 3359035) (lf 3359035))) (node (node (lf 32437539397651) (lf 95665565057052) (lf 32437539397651) (lf 32437539397651)) (node (lf 13356277955) (lf 918833285265195060) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 1022435873675477028) (lf 909355) (lf 909355)) (node (lf 3359091) (lf 120956211675156) (lf 3359091) (lf 3359091))) (node (node (lf 1026919682362613892) (lf 125352379449372) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698504331) (lf 918836586887086138) (lf 14698504331) (lf 14698504331)) (node (lf 2023669) (lf 127558583386174) (lf 2023669) (lf 2023669)) (node (lf 9060728860) (lf 96761184387098) (lf 9060728860) (lf 9060728860))))) (node (node (node (node (lf 286739) (lf 86870345105438) (lf 122059078811674) (lf 286739)) (node (lf 7046766631) (lf 6641611579735509680158) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 1035930176930496570) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566565) (lf 1044959922079203408) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812045835) (lf 8456159237) (lf 999902483180912688) (lf 1812045835)) (node (lf 11879702697) (lf 837768490630152236) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 8456700000) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277077) (lf 747674508118507532) (lf 3277077) (lf 3277077))) (node (node (lf 29139004497941) (lf 1035953267547095140) (lf 122060556337232) (lf 29139004497941)) (node (lf 94905178124558541550665770) (lf 810743598894448686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 130307766132933) (lf 138003608666132) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342663) (lf 972855590743687182) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 126450682740764) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 98964368785460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501029) (lf 1130506872374657072) (lf 8389501029) (lf 8389501029)) (node (lf 3408255) (lf 6789140491931134230550) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7158066364012550996100) (lf 8926461996) (lf 6936804524210208047140) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 837756396002263070) (lf 15637881001) (lf 15637881001)) (node (lf 12396576851988690042896) (lf 112158508318796) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 639588117061419020) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787531) (lf 112159112151116) (lf 990895284463042616) (lf 112709673787531)) (node (lf 837768498751226002) (lf 8053506092) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061571222) (lf 1022413881831981068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277089) (lf 7674692288364302270476) (lf 3277089) (lf 3277089))) (node (node (lf 118207768879251) (lf 8456699911) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570860077) (lf 7896125293534955274286) (lf 68723570860077) (lf 68723570860077)) (node (lf 135805324288167) (lf 1044959918186889238) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277145) (lf 792714901499101204) (lf 3277145) (lf 3277145))) (node (node (lf 6509813777) (lf 112158239719452) (lf 6509813777) (lf 6509813777)) (node (lf 5436416069) (lf 6443089974) (lf 5436416069) (lf 5436416069)) (node (lf 1958119) (lf 1130511270958104632) (lf 1958119) (lf 1958119)) (node (lf 98965106622492) (lf 990893083158052886) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 1237127) (lf 95665967710213) (lf 6936768496512700645414) (lf 1237127)) (node (lf 33538393350157) (lf 7896125284738862252062) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 8456503374) (lf 14698602707) (lf 14698602707)) (node (lf 1711436586065756220) (lf 675616911664529420) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 783705509597364358) (lf 125353251864654) (lf 999907981544439868) (lf 783705509597364358)) (node (lf 101716973625493) (lf 1035940071326973996) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547387064346) (lf 1044959917515800588) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260721) (lf 122060555780108) (lf 3260721) (lf 3260721))) (node (node (lf 466969) (lf 5234851868) (lf 466969) (lf 466969)) (node (lf 69823216672799) (lf 95665968316462) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257865) (lf 16846127130) (lf 15638257865) (lf 15638257865)) (node (lf 3457381) (lf 999890386673778708) (lf 3457381) (lf 3457381))) (node (node (lf 29140078338083) (lf 117656200593436) (lf 29140078338083) (lf 29140078338083)) (node (lf 8560262142083443769540) (lf 8456503350) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1071986469257216176) (lf 138003474776124) (lf 1071986469257216176) (lf 1071986469257216176)) (node (lf 125351036682247) (lf 1044957169407819798) (lf 125351036682247) (lf 125351036682247)))) (node (node (node (lf 1253511) (lf 98964972994612) (lf 999913477626265638) (lf 1253511)) (node (lf 97318524510351) (lf 1035914782559698974) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832672917) (lf 117656066654294) (lf 14832672917) (lf 14832672917)) (node (lf 3227913) (lf 936825693675929612) (lf 3227913) (lf 3227913))) (node (node (lf 14026940559) (lf 117656804884566) (lf 122060286918718) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 119855089664044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967029918) (lf 124809334865934) (lf 14967029918) (lf 14967029918)) (node (lf 3522875) (lf 122055320354830) (lf 3522875) (lf 3522875))) (node (node (lf 50031738724379) (lf 837768490630152220) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 918833288486420532) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 1044959919126413348) (lf 1958125) (lf 1958125)) (node (lf 3375481) (lf 999913476418306068) (lf 3375481) (lf 3375481))) (node (node (lf 88858040197222780681601030) (lf 126452159528988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386436) (lf 1035930175722340410) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007219) (lf 1022435875822960708) (lf 2007219) (lf 2007219)) (node (lf 810734797835190279) (lf 122057602236442) (lf 810734797835190279) (lf 810734797835190279))))) (node (node (node (node (lf 1204357) (lf 8925921324) (lf 1044949469739221018) (lf 1204357)) (node (lf 3825606697) (lf 8043564129339985739806) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 102263038083130) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547829) (lf 138003609223256) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476770955) (lf 918836587491065914) (lf 936845484885524528) (lf 11476770955)) (node (lf 1450129) (lf 98962489376812) (lf 1450129) (lf 1450129)) (node (lf 135804250415303) (lf 125352782266468) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211543) (lf 6936768482219049484300) (lf 3211543) (lf 3211543))) (node (node (lf 10182836931263069331460) (lf 125353252061284) (lf 127558248792168) (lf 10182836931263069331460)) (node (lf 94905178124557991190806554) (lf 95665565122606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003074085041039229124) (lf 1022407285433204758) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440975) (lf 7969885230639977381902) (lf 3440975) (lf 3440975))) (node (node (lf 2080563215) (lf 918836583665713180) (lf 2080563215) (lf 2080563215)) (node (lf 127008023060679) (lf 98964503199796) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389500973) (lf 1130517867491098672) (lf 8389500973) (lf 8389500973)) (node (lf 3539327) (lf 7305658333195195957270) (lf 3539327) (lf 3539327)))) (node (node (node (lf 303109) (lf 8926511148) (lf 999900283352317988) (lf 303109)) (node (lf 3020251171) (lf 981871586225602590) (lf 3020251171) (lf 3020251171)) (node (lf 14027432081) (lf 112158642765900) (lf 14027432081) (lf 14027432081)) (node (lf 13872496543863466164312) (lf 666609712409772044) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 112159850864772) (lf 1026932871938015239) (lf 999907981276004408) (lf 112159850864772)) (node (lf 31339638464533) (lf 102259816349740) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1022420478901846028) (lf 1777753) (lf 1777753)) (node (lf 3227941) (lf 936825693676224524) (lf 3227941) (lf 3227941))) (node (node (lf 7895918115861830975622) (lf 86865042718748) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570810909) (lf 95665565319214) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266394310) (lf 124806381305882) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 891794094777647124) (lf 3391835) (lf 3391835))) (node (node (lf 10625756948515482959888) (lf 119852807864348) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 7047094345) (lf 117654187327542) (lf 7047094345) (lf 7047094345)) (node (lf 1958097) (lf 1022435875017654328) (lf 1958097) (lf 1958097)) (node (lf 102263507337244) (lf 972859988790198294) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 139271) (lf 98964972421172) (lf 6936804525309719674918) (lf 139271)) (node (lf 90673421238059478307651620) (lf 918821193858514974) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569875) (lf 8322482254) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529086) (lf 675616914080448524) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1140973581) (lf 8322138117) (lf 999917877149237308) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 117653516173356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610379350219) (lf 124804099424270) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522869) (lf 7305577264003856629774) (lf 3522869) (lf 3522869))) (node (node (lf 12416393367) (lf 125351036813340) (lf 12416393367) (lf 12416393367)) (node (lf 12685090993) (lf 1035926877187260468) (lf 12685090993) (lf 12685090993)) (node (lf 1049465172316979368) (lf 1022408385884373028) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3228009) (lf 7674674278363839266836) (lf 3228009) (lf 3228009))) (node (node (lf 88253503491431971867082756) (lf 119854821228572) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 126452293746742) (lf 6107537483) (lf 6107537483)) (node (lf 958515) (lf 124807857881150) (lf 958515) (lf 958515)) (node (lf 9060679708) (lf 828753594659684378) (lf 9060679708) (lf 9060679708)))) (node (node (node (lf 1253509) (lf 102258474139655) (lf 7231952435987167510576) (lf 1253509)) (node (lf 131403384938639) (lf 1026907584781385758) (lf 131403384938639) (lf 131403384938639)) (node (lf 990910679371776148) (lf 1035947767908532314) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3178765) (lf 1044912086343434252) (lf 3178765) (lf 3178765))) (node (node (lf 936845489248256140) (lf 1035947769988956250) (lf 7674737355146901635140) (lf 936845489248256140)) (node (lf 66524279136297) (lf 8322285612) (lf 66524279136297) (lf 66524279136297)) (node (lf 827491) (lf 124804502077460) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 7674593210272011567118) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957988797898440714) (lf 98962489376796) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11953940559313576148996) (lf 98964368638004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941675) (lf 124805710331942) (lf 1941675) (lf 1941675)) (node (lf 3473785) (lf 1044956069761974292) (lf 3473785) (lf 3473785))) (node (node (lf 96218610196643) (lf 8456732700) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724082829) (lf 963872581281824826) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 1044959921273897028) (lf 2023603) (lf 2023603)) (node (lf 837756401169678366) (lf 972878680487821338) (lf 837756401169678366) (lf 837756401169678366)))))) (node (node (node (node (node (lf 90119) (lf 963857190736281630) (lf 972880879511109658) (lf 90119)) (node (lf 1035920284480454790) (lf 86866653446174) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 981886981670387770) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 138003609075782) (lf 1859763) (lf 1859763))) (node (node (lf 1646737) (lf 9060335670) (lf 8560118009296671146032) (lf 1646737)) (node (lf 1071953480082833550) (lf 86869875327006) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1761367) (lf 119855224127578) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 7674584201973245181964) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 8322285573) (lf 999917877686108228) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 126452159529004) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1859779) (lf 1022424877485293588) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 792711603903922190) (lf 3227973) (lf 3227973))) (node (node (lf 33537051025429) (lf 98964502642716) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758963909) (lf 963869284760207412) (lf 13758963909) (lf 13758963909)) (node (lf 1859787) (lf 124809335062566) (lf 1859787) (lf 1859787)) (node (lf 3416479) (lf 82467533045782) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 119855693643820) (lf 6789149506826970382372) (lf 1597575)) (node (lf 12416524455) (lf 6862999530218191224862) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551566) (lf 8043744298613848326220) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121147479) (lf 127558584352872) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740957888523) (lf 1026922978548154426) (lf 999913478297354288) (lf 24740957888523)) (node (lf 3557187603) (lf 102258474139692) (lf 3557187603) (lf 3557187603)) (node (lf 118211661586583) (lf 1022395190134030348) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162395) (lf 6936804511016068513804) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 126452763689062) (lf 1237015) (lf 1237015)) (node (lf 1126003273486450858) (lf 7896044228741662457902) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1892455) (lf 1022424877619511318) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 999917874062229518) (lf 3244369) (lf 3244369))) (node (node (lf 34636696838159) (lf 1026922976333217820) (lf 34636696838159) (lf 34636696838159)) (node (lf 1035945575462789254) (lf 102262903357494) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1957999) (lf 124809469362224) (lf 1957999) (lf 1957999)) (node (lf 2953019397) (lf 792716001950433302) (lf 2953019397) (lf 2953019397)))) (node (node (node (lf 1613957) (lf 837765197128482862) (lf 990895283120865316) (lf 1613957)) (node (lf 11745452171) (lf 7527109338470707314718) (lf 11745452171) (lf 11745452171)) (node (lf 5839151123) (lf 117656066375758) (lf 5839151123) (lf 5839151123)) (node (lf 1040507) (lf 6936642381429482881036) (lf 1040507) (lf 1040507))) (node (node (lf 81604190059559036492267526) (lf 112159112544332) (lf 882808885621538876) (lf 81604190059559036492267526)) (node (lf 93091568025198314593222676) (lf 102262634922028) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691900407449987383320) (lf 1022431474018287628) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3309863) (lf 999907978323214348) (lf 3309863) (lf 3309863))) (node (node (lf 1677910037) (lf 86869740339228) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148511) (lf 981880382721572910) (lf 34638576148511) (lf 34638576148511)) (node (lf 66527500755045) (lf 124807723647002) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 1044916484389945364) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 8322138140) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 119854821228598) (lf 15638012103) (lf 15638012103)) (node (lf 1941713) (lf 1022424880169648188) (lf 1941713) (lf 1941713)) (node (lf 9060335644) (lf 7969885235038023893014) (lf 9060335644) (lf 9060335644)))) (node (node (node (lf 335889) (lf 98961281417223) (lf 8560118003799113007142) (lf 335889)) (node (lf 34637904994343) (lf 86869874950174) (lf 34637904994343) (lf 34637904994343)) (node (lf 14161584277) (lf 981902374833176662) (lf 14161584277) (lf 14161584277)) (node (lf 3227907) (lf 738667307118837772) (lf 3227907) (lf 3227907))) (node (node (lf 3288473613) (lf 8456355847) (lf 122058944577598) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 117654187327532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126021967331868874) (lf 1022420479036063758) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227961) (lf 675618013592076302) (lf 3227961) (lf 3227961))) (node (node (lf 972878684850667668) (lf 810743593928343580) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1597507) (lf 837768494790950964) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 1022424878559035428) (lf 909411) (lf 909411)) (node (lf 3457387) (lf 7969840197942238478356) (lf 3457387) (lf 3457387))) (node (node (lf 1026913085091496068) (lf 8053850140) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698520779) (lf 7896125300132025040954) (lf 14698520779) (lf 14698520779)) (node (lf 811059) (lf 15235514430) (lf 811059) (lf 811059)) (node (lf 8455946245) (lf 122056931065882) (lf 8455946245) (lf 8455946245))))) (node (node (node (node (lf 155659) (lf 86870479274014) (lf 118753161887770) (lf 155659)) (node (lf 2751782949) (lf 86869472018462) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 102262903668794) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389599349) (lf 138003474939984) (lf 8389599349) (lf 8389599349))) (node (node (lf 7379454317793767374980) (lf 8321941509) (lf 7674692308155511570480) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 95665833492524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788950) (lf 126452159529056) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3178773) (lf 6494001588452941152268) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 8926511200) (lf 122060556255302) (lf 14161207443)) (node (lf 101716906541208) (lf 8456732716) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280644) (lf 124809334915092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 828740400922951694) (lf 3162439) (lf 3162439))) (node (node (lf 4093878285) (lf 117653515976732) (lf 4093878285) (lf 4093878285)) (node (lf 8412634141899923931268) (lf 981883683269722164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1663147) (lf 1022418282294476848) (lf 1663147) (lf 1663147)) (node (lf 3539325) (lf 120956345597974) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1335443) (lf 125353386082348) (lf 990888686051000356) (lf 1335443)) (node (lf 15637749925) (lf 810734802398773278) (lf 15637749925) (lf 15637749925)) (node (lf 53331750395977) (lf 963882478899740748) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 6124958620587021942796) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000833945388945089052676) (lf 102263642095674) (lf 846777889176649784) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 119852807667756) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 124803965206540) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178785) (lf 990893082486964236) (lf 3178785) (lf 3178785))) (node (node (lf 84023517546404981246148614) (lf 8926494840) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504349) (lf 837765196256067630) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214755541699262988326) (lf 124809334931478) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490135) (lf 7305586274501646270484) (lf 3490135) (lf 3490135))) (node (node (lf 14899470478) (lf 963882476215304220) (lf 14899470478) (lf 14899470478)) (node (lf 5436416071) (lf 112158508154934) (lf 5436416071) (lf 5436416071)) (node (lf 8523735119) (lf 124806918291512) (lf 8523735119) (lf 8523735119)) (node (lf 95666437472284) (lf 999895884366217238) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 319495) (lf 95665565057031) (lf 999917875538624548) (lf 319495)) (node (lf 24741897609229) (lf 837756400163045406) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 125351037239374) (lf 1794259) (lf 1794259)) (node (lf 2056379) (lf 990873291277369356) (lf 2056379) (lf 2056379))) (node (node (lf 96217938911371) (lf 119855693643854) (lf 1044938474622795836) (lf 96217938911371)) (node (lf 103915996995733) (lf 963882476215304236) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 138003474382860) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 8560226075896518934540) (lf 3178801) (lf 3178801))) (node (node (lf 204821) (lf 3624239132) (lf 204821) (lf 204821)) (node (lf 69823216705567) (lf 95665968119854) (lf 69823216705567) (lf 69823216705567)) (node (lf 13282128667113555558440) (lf 124809065988122) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490145) (lf 990882087907393556) (lf 3490145) (lf 3490145))) (node (node (lf 12013887651) (lf 1035945568885194780) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 126450683084854) (lf 14564335817) (lf 14564335817)) (node (lf 1908913) (lf 1022435875286089788) (lf 1908913) (lf 1908913)) (node (lf 119855827861532) (lf 999913476552523798) (lf 119855827861532) (lf 119855827861532)))) (node (node (node (lf 598057) (lf 1026919680013271092) (lf 122056931262502) (lf 598057)) (node (lf 34637770711055) (lf 981871588239163422) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449541) (lf 1026938370838528086) (lf 16443449541) (lf 16443449541)) (node (lf 3383707) (lf 846753699786342412) (lf 3383707) (lf 3383707))) (node (node (lf 5436219409) (lf 1035945571099918422) (lf 120960238354494) (lf 5436219409)) (node (lf 31339772698647) (lf 117656200593452) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967062742) (lf 1130517865209397262) (lf 14967062742) (lf 14967062742)) (node (lf 3391803) (lf 747675606019424270) (lf 3391803) (lf 3391803))) (node (node (lf 50029725442067) (lf 95665833492508) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 7896125296833490157620) (lf 13624729795) (lf 13624729795)) (node (lf 811083) (lf 124809335046180) (lf 811083) (lf 811083)) (node (lf 3391859) (lf 122055723302932) (lf 3391859) (lf 3391859))) (node (node (lf 1368103) (lf 125352647884828) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 918836587021303866) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 138004279394366) (lf 2056437) (lf 2056437)) (node (lf 86870478651422) (lf 936845484885409818) (lf 86870478651422) (lf 86870478651422))))) (node (node (node (node (lf 548899) (lf 86870479323166) (lf 972891874627551258) (lf 548899)) (node (lf 3288670245) (lf 783713200205316126) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 1035930177198932026) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566517) (lf 124809335472216) (lf 8389566517) (lf 8389566517))) (node (node (lf 2885787659) (lf 8926511158) (lf 8560136023695180660784) (lf 2885787659)) (node (lf 11879702673) (lf 918833285130780716) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 8456732768) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293461) (lf 7969741114352389636108) (lf 3293461) (lf 3293461))) (node (node (lf 83417800140907063963435012) (lf 1035953267681312868) (lf 1044956073788506192) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 837765192095285294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134705812644037) (lf 1044959918052671508) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391821) (lf 120955809021966) (lf 3391821) (lf 3391821))) (node (node (lf 2080595991) (lf 8053506076) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 98964503003188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 124806381420592) (lf 7315693645) (lf 7315693645)) (node (lf 3441023) (lf 999889287296352278) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1089541) (lf 8926494764) (lf 828752495550857252) (lf 1089541)) (node (lf 8560118009301034123428) (lf 918821190502891550) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396644407632502259728) (lf 112158642536524) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 7305550241306580729868) (lf 16577781975) (lf 16577781975))) (node (node (lf 79174300680324) (lf 112159246368844) (lf 936849882932035640) (lf 79174300680324)) (node (lf 1482805) (lf 8321941548) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1130500272888872972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293473) (lf 7969840193544191967244) (lf 3293473) (lf 3293473))) (node (node (lf 118208171548823) (lf 8926511228) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570860061) (lf 918829987938271278) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108608413863) (lf 1130531059885998102) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293529) (lf 828743699054936084) (lf 3293529) (lf 3293529))) (node (node (lf 6509797401) (lf 112158508154908) (lf 6509797401) (lf 6509797401)) (node (lf 5973286981) (lf 8053702710) (lf 5973286981) (lf 5973286981)) (node (lf 1958063) (lf 1022425979412856888) (lf 1958063) (lf 1958063)) (node (lf 3624108039) (lf 846759197478977558) (lf 3624108039) (lf 3624108039)))) (node (node (node (lf 1368199) (lf 95666438127662) (lf 990888686185218086) (lf 1368199)) (node (lf 33538124849165) (lf 918821191845249054) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134467) (lf 125352379449422) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065690684) (lf 6124994649384040972300) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 783713206245908614) (lf 126452763508814) (lf 990906279847919676) (lf 783713206245908614)) (node (lf 134702591025317) (lf 112158239719468) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558312547386998810) (lf 1130531059214909452) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309873) (lf 6051198666989325418510) (lf 3309873) (lf 3309873))) (node (node (lf 729113) (lf 117653515894812) (lf 729113) (lf 729113)) (node (lf 69823216607263) (lf 95665968349230) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257833) (lf 16846143514) (lf 15638257833) (lf 15638257833)) (node (lf 3359079) (lf 6936768486617095995412) (lf 3359079) (lf 3359079))) (node (node (lf 55528357404707) (lf 119853210615836) (lf 55528357404707) (lf 55528357404707)) (node (lf 1663051) (lf 1035953265466703926) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 124809469460540) (lf 974965) (lf 974965)) (node (lf 125353386082332) (lf 120957285203994) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 1384583) (lf 98965107212340) (lf 999917875672842278) (lf 1384583)) (node (lf 97318524477583) (lf 86869740879902) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482261) (lf 117656200872022) (lf 16443482261) (lf 16443482261)) (node (lf 3260681) (lf 972854491231764492) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 119855693693018) (lf 14899970110) (lf 11879456909)) (node (lf 93696104703966975552176150) (lf 125351037239340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288977) (lf 138003474399246) (lf 6510288977) (lf 6510288977)) (node (lf 3244351) (lf 6936714440123032567822) (lf 3244351) (lf 3244351))) (node (node (lf 50031738740763) (lf 918833285130780700) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505150531) (lf 963869282075787316) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941731) (lf 1022413883576811558) (lf 1941731) (lf 1941731)) (node (lf 3408249) (lf 990910675210141716) (lf 3408249) (lf 3408249))) (node (node (lf 88859811084653856798556166) (lf 126452293746716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386380) (lf 102262635085882) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056439) (lf 124809335308356) (lf 2056439) (lf 2056439)) (node (lf 810734803405406238) (lf 846777889042399258) (lf 810734803405406238) (lf 810734803405406238))))) (node (node (node (node (lf 1335429) (lf 102263507337260) (lf 120960775290906) (lf 1335429)) (node (lf 7046832169) (lf 783713203023888414) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 102263038115898) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007221) (lf 1044959922616074328) (lf 2007221) (lf 2007221))) (node (node (lf 13624254603) (lf 102263507501114) (lf 120958090723376) (lf 13624254603)) (node (lf 1466419) (lf 1026919677798285356) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 126452159676518) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 7674638245168773726220) (lf 3227927) (lf 3227927))) (node (node (lf 10268876947) (lf 125353386279012) (lf 10268876947) (lf 10268876947)) (node (lf 103916399648939) (lf 95665833558062) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003074085041039229092) (lf 747680008159674390) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457359) (lf 8560181040999756775438) (lf 3457359) (lf 3457359))) (node (node (lf 4228112407) (lf 102259816349724) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 98964503232564) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315497005) (lf 1022435874480783408) (lf 7315497005) (lf 7315497005)) (node (lf 95666437472263) (lf 7674593214670058078230) (lf 95666437472263) (lf 95666437472263)))) (node (node (node (lf 565253) (lf 8456077319) (lf 8560118002699601379364) (lf 565253)) (node (lf 3959791659) (lf 86867861487646) (lf 3959791659) (lf 3959791659)) (node (lf 114912656949392) (lf 117654187327566) (lf 114912656949392) (lf 114912656949392)) (node (lf 13872496543863466164280) (lf 6051198665889813790732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1171471) (lf 1035940073541779532) (lf 999913478834225208) (lf 1171471)) (node (lf 33538661720085) (lf 963872580610506796) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 1130506869958737932) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309861) (lf 972854491232059404) (lf 3309861) (lf 3309861))) (node (node (lf 963853893275631750) (lf 837756396002066460) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570745373) (lf 95665833754670) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266394278) (lf 124806918242330) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 936830091722440724) (lf 3440987) (lf 3440987))) (node (node (lf 1297089471254298640) (lf 6443089948) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 7047159881) (lf 117655797940278) (lf 7047159881) (lf 7047159881)) (node (lf 1958065) (lf 1130522266074546232) (lf 1958065) (lf 1958065)) (node (lf 102258473926663) (lf 120956345892886) (lf 102258473926663) (lf 102258473926663)))) (node (node (node (lf 204807) (lf 918833288956182580) (lf 828753595062485030) (lf 204807)) (node (lf 90673421238059478307651596) (lf 86867861684254) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564352197) (lf 8456699982) (lf 14564352197) (lf 14564352197)) (node (lf 1720444884832141374) (lf 7969669056758351577100) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 139279) (lf 8926494798) (lf 122060556173372) (lf 139279)) (node (lf 9002857885867424759972) (lf 6443089964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245066955) (lf 1022407284896333838) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408183) (lf 999880490666328078) (lf 3408183) (lf 3408183))) (node (node (lf 14563877015) (lf 126450682658844) (lf 14563877015) (lf 14563877015)) (node (lf 1548473) (lf 98964100005940) (lf 1548473) (lf 1548473)) (node (lf 909421) (lf 1022413883442593828) (lf 909421) (lf 909421)) (node (lf 3309929) (lf 7969822183543728963604) (lf 3309929) (lf 3309929))) (node (node (lf 88255274414891845003001860) (lf 119855089664028) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107553867) (lf 8322482230) (lf 6107553867) (lf 6107553867)) (node (lf 974947) (lf 124808529051710) (lf 974947) (lf 974947)) (node (lf 8321728517) (lf 846767993437601818) (lf 8321728517) (lf 8321728517)))) (node (node (node (lf 1384581) (lf 112159112134710) (lf 7305739412282139934768) (lf 1384581)) (node (lf 792729753094504590) (lf 1026907584915603486) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1098999269854691476) (lf 119855089713242) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3195149) (lf 6789140486433576091660) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 119855693889626) (lf 7969885260326791331908) (lf 1204243)) (node (lf 66524279136281) (lf 8456503340) (lf 66524279136281) (lf 66524279136281)) (node (lf 843875) (lf 1022407285298987028) (lf 843875) (lf 843875)) (node (lf 3547567) (lf 7969741115451901263886) (lf 3547567) (lf 3547567))) (node (node (lf 1946378261) (lf 1026919677798285340) (lf 1946378261) (lf 1946378261)) (node (lf 11953940561512800755716) (lf 98964502855732) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958115) (lf 1022424878693253158) (lf 1958115) (lf 1958115)) (node (lf 3187075) (lf 747680004065935382) (lf 3187075) (lf 3187075))) (node (node (lf 127005338443943) (lf 783713199668428830) (lf 127005338443943) (lf 127005338443943)) (node (lf 121509793849541) (lf 963872582892437562) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056419) (lf 1022431477910601798) (lf 2056419) (lf 2056419)) (node (lf 918821190502694919) (lf 120958627545114) (lf 918821190502694919) (lf 918821190502694919)))))) (node (node (node (node (node (lf 155655) (lf 86867861291015) (lf 120958896013338) (lf 155655)) (node (lf 1035923583082487942) (lf 981871586225520670) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510062301325) (lf 981886981804605498) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 1044959921408114758) (lf 1728691) (lf 1728691))) (node (node (lf 1384601) (lf 119855693643830) (lf 846773491130138672) (lf 1384601)) (node (lf 1071952929991475342) (lf 95661135872044) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106587207) (lf 119855224160346) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211535) (lf 7969732107153134878732) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 8926494816) (lf 8560262135479863541828) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 126452293746732) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1859747) (lf 1022425976996937748) (lf 1859747) (lf 1859747)) (node (lf 3260741) (lf 7305703364793423233038) (lf 3260741) (lf 3260741))) (node (node (lf 33537051025421) (lf 102258474139676) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907840344261) (lf 8412697181293080428596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859755) (lf 124809469280294) (lf 1859755) (lf 1859755)) (node (lf 3441021) (lf 891795194289274902) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1204363) (lf 8926265388) (lf 8560036937906308562980) (lf 1204363)) (node (lf 15637749927) (lf 7527082316872943042590) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 963882476886474828) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 5460875833932270125068) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217674763) (lf 1026922976333217799) (lf 990910677089189936) (lf 42334217674763)) (node (lf 3959873587) (lf 112155286749228) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 1022398488668962828) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195163) (lf 828739301411323916) (lf 3195163) (lf 3195163))) (node (node (lf 47832447049751) (lf 126452897906790) (lf 47832447049751) (lf 47832447049751)) (node (lf 137451504287914) (lf 8043618181331607306286) (lf 137451504287914) (lf 137451504287914)) (node (lf 57731273252903) (lf 1022425977131155478) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260753) (lf 122060555796494) (lf 3260753) (lf 3260753))) (node (node (lf 122606218043535) (lf 102262634922012) (lf 122606218043535) (lf 122606218043535)) (node (lf 1035945575395639430) (lf 102263037575222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735143) (lf 138003608895536) (lf 8523735143) (lf 8523735143)) (node (lf 8925839388) (lf 7231916392896497319958) (lf 8925839388) (lf 8925839388)))) (node (node (node (lf 1105927) (lf 837765192095219719) (lf 999902482375606308) (lf 1105927)) (node (lf 12550758563) (lf 837756397344473118) (lf 12550758563) (lf 12550758563)) (node (lf 6107586627) (lf 117656200593486) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 666609714825691148) (lf 1007707) (lf 1007707))) (node (node (lf 81605370651179753903570950) (lf 112159246762060) (lf 936852081955291196) (lf 81605370651179753903570950)) (node (lf 101716973740197) (lf 102262903357484) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384969) (lf 1022435872064864268) (lf 14564384969) (lf 14564384969)) (node (lf 3375405) (lf 7969930265536739541004) (lf 3375405) (lf 3375405))) (node (node (lf 204823) (lf 86869874556956) (lf 204823) (lf 204823)) (node (lf 69823216705591) (lf 981880384600621102) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498697) (lf 124807857881114) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375457) (lf 6493992585651732906004) (lf 3375457) (lf 3375457))) (node (node (lf 12013838499) (lf 8456355868) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 119855089664054) (lf 14027399365) (lf 14027399365)) (node (lf 1941681) (lf 1022425979681292348) (lf 1941681) (lf 1941681)) (node (lf 117653515763719) (lf 990900779739562006) (lf 117653515763719) (lf 117653515763719)))) (node (node (node (lf 598033) (lf 98965106835508) (lf 846767993571999782) (lf 598033)) (node (lf 26941189316623) (lf 963857188119035934) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836805) (lf 981902374967394390) (lf 14832836805) (lf 14832836805)) (node (lf 3260675) (lf 747674506507796492) (lf 3260675) (lf 3260675))) (node (node (lf 5435957261) (lf 9060728910) (lf 972886377069330494) (lf 5435957261)) (node (lf 34638441930803) (lf 1026938369496236076) (lf 34638441930803) (lf 34638441930803)) (node (lf 14832853197) (lf 1022424877082640398) (lf 14832853197) (lf 14832853197)) (node (lf 3277113) (lf 7305586271203111387150) (lf 3277113) (lf 3277113))) (node (node (lf 32437673631771) (lf 95661135872028) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 837768495059386420) (lf 4765294659) (lf 4765294659)) (node (lf 1007727) (lf 1022425978070679588) (lf 1007727) (lf 1007727)) (node (lf 3285391) (lf 990895282047123476) (lf 3285391) (lf 3285391))) (node (node (lf 8412526037914533249156) (lf 8322285596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 918836585008037946) (lf 13758980235) (lf 13758980235)) (node (lf 679987) (lf 16846127166) (lf 679987) (lf 679987)) (node (lf 8926511132) (lf 828759092217905178) (lf 8926511132) (lf 8926511132))))) (node (node (node (node (lf 286731) (lf 86869740339205) (lf 14764458010) (lf 286731)) (node (lf 3288670247) (lf 86869740453918) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 102263037886522) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121131109) (lf 124809469624400) (lf 8121131109) (lf 8121131109))) (node (node (lf 1138699) (lf 8926494774) (lf 7969840213335401267248) (lf 1138699)) (node (lf 1369121227842846736) (lf 95665967710252) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12618104419557713690646) (lf 126452293746784) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3195157) (lf 6789149493632830849036) (lf 3195157) (lf 3195157))) (node (node (lf 945853788350218387) (lf 8456503303) (lf 999917878491414608) (lf 945853788350218387)) (node (lf 1531963) (lf 810743596881182766) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 138003474448404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211591) (lf 7305739393590442262542) (lf 3211591) (lf 3211591))) (node (node (lf 33537050976269) (lf 119852807667740) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 1026919677798645812) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 846773493613166640) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359103) (lf 122055857225750) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597587) (lf 126452763508780) (lf 999895885305741348) (lf 1597587)) (node (lf 12416589993) (lf 810734802667208734) (lf 12416589993) (lf 12416589993)) (node (lf 53331750395921) (lf 1026932871938179148) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986798679) (lf 6493893502061884063756) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017446539126980612) (lf 102263507894330) (lf 7674692312553558081592) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 6442893356) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 1022407284762116108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211553) (lf 999900281741705228) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279848181766) (lf 9060712568) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 68723570860085) (lf 837765196524503086) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563297027211302) (lf 124809469149206) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178841) (lf 8559964871516177481748) (lf 3178841) (lf 3178841))) (node (node (lf 122056462221454) (lf 112156629106716) (lf 122056462221454) (lf 122056462221454)) (node (lf 5973286983) (lf 112158642372662) (lf 5973286983) (lf 5973286983)) (node (lf 8523735087) (lf 138001057824824) (lf 8523735087) (lf 8523735087)) (node (lf 98964972404764) (lf 6936804516513626652694) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 581639) (lf 95666438111278) (lf 122060555976740) (lf 581639)) (node (lf 33538393350181) (lf 837756400431480862) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728707) (lf 8053850190) (lf 1728707) (lf 1728707)) (node (lf 1711436586065756268) (lf 999880490532110348) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6420178585566483398790) (lf 8926265422) (lf 999906882032795708) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 112156629106732) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033349713947) (lf 124809469067276) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 990910674673270796) (lf 3211569) (lf 3211569))) (node (node (lf 3825410069) (lf 102258474057756) (lf 3825410069) (lf 3825410069)) (node (lf 34638307647519) (lf 1026916381008625710) (lf 34638307647519) (lf 34638307647519)) (node (lf 108807751456828358694338600) (lf 138003205521434) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3514795) (lf 999889287162134548) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 117655797940252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 8053850166) (lf 15638077641) (lf 15638077641)) (node (lf 15638077617) (lf 1130522266342981692) (lf 15638077617) (lf 15638077617)) (node (lf 9060483100) (lf 999917874599100438) (lf 9060483100) (lf 9060483100)))) (node (node (node (lf 79791760605869320014184452) (lf 98964972961844) (lf 999907980068044838) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 981871588641816606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564237461) (lf 1026938371106963542) (lf 14564237461) (lf 14564237461)) (node (lf 3178761) (lf 76969974906892) (lf 3178761) (lf 3178761))) (node (node (lf 9731956877) (lf 117656804851798) (lf 122059749982270) (lf 9731956877)) (node (lf 34638307581975) (lf 119853210615852) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610177982622) (lf 1022435872199081998) (lf 122610177982622) (lf 122610177982622)) (node (lf 3473723) (lf 78069486534670) (lf 3473723) (lf 3473723))) (node (node (lf 32437539397643) (lf 95665967710236) (lf 32437539397643) (lf 32437539397643)) (node (lf 14161600707) (lf 918833288083767348) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 124809469263908) (lf 614443) (lf 614443)) (node (lf 3424627) (lf 999907978860085268) (lf 3424627) (lf 3424627))) (node (node (lf 56628540153895) (lf 125352782102556) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 963872580610670650) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1022425980218163268) (lf 2007267) (lf 2007267)) (node (lf 783713199668314117) (lf 972874282441244698) (lf 783713199668314117) (lf 783713199668314117))))) (node (node (node (node (lf 77978150488493595035746308) (lf 95666437472300) (lf 120960238354458) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 6862972508620426952734) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 1035930177333149754) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564533) (lf 138003475005528) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812062219) (lf 8456159239) (lf 882802288551772208) (lf 1812062219)) (node (lf 1450159) (lf 98961281417260) (lf 1450159) (lf 1450159)) (node (lf 135804653084887) (lf 1035953266674679908) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326229) (lf 999890386136907788) (lf 3326229) (lf 3326229))) (node (node (lf 10182728842672787832836) (lf 125353252028516) (lf 122060556402776) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 95662746550318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134705812644005) (lf 124804636295190) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440973) (lf 122055320649742) (lf 3440973) (lf 3440973))) (node (node (lf 2080595983) (lf 8321941532) (lf 2080595983) (lf 2080595983)) (node (lf 98531217821732469624815622) (lf 1035926878798266420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693613) (lf 1022424879364341808) (lf 7315693613) (lf 7315693613)) (node (lf 3473791) (lf 6936723451720333836310) (lf 3473791) (lf 3473791)))) (node (node (node (lf 106501) (lf 8321859591) (lf 7674674287159932289060) (lf 106501)) (node (lf 1400875) (lf 86866653528094) (lf 1400875) (lf 1400875)) (node (lf 12396644407632368042000) (lf 112158508515404) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577773782) (lf 7674485122781442850828) (lf 16577773782) (lf 16577773782))) (node (node (lf 918813498284261508) (lf 112159246516300) (lf 122058139222072) (lf 918813498284261508)) (node (lf 33538930286629) (lf 8456159276) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061472918) (lf 1022418279878557708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326241) (lf 990895281510252556) (lf 3326241) (lf 3326241))) (node (node (lf 118208171532435) (lf 9060728956) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661785629) (lf 963865983540903982) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407143297191) (lf 124805575901210) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 846758097832853524) (lf 3342681) (lf 3342681))) (node (node (lf 6509797393) (lf 112158642372636) (lf 6509797393) (lf 6509797393)) (node (lf 7047028805) (lf 8322138166) (lf 7047028805) (lf 7047028805)) (node (lf 16040911023) (lf 1022431476971077688) (lf 16040911023) (lf 16040911023)) (node (lf 9060139036) (lf 990895282181341206) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 1630343) (lf 95665967710215) (lf 999895885439959078) (lf 1630343)) (node (lf 59926403915789) (lf 918821193455861790) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 125352647884878) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675347516) (lf 6493929530858903093260) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 783713206178758790) (lf 8926462030) (lf 999913479102660668) (lf 783713206178758790)) (node (lf 103915996881045) (lf 112158508154924) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 1022398488803180558) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3391797) (lf 6124985643284297842702) (lf 3391797) (lf 3391797))) (node (node (lf 5973155865) (lf 119852807585820) (lf 5973155865) (lf 5973155865)) (node (lf 11732412989545260630046) (lf 837768490630168628) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15638241481) (lf 127558583386138) (lf 15638241481) (lf 15638241481)) (node (lf 3424615) (lf 999895884231999508) (lf 3424615) (lf 3424615))) (node (node (lf 55528894275619) (lf 1026940568519524380) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302231115) (lf 125352782102582) (lf 5302231115) (lf 5302231115)) (node (lf 958563) (lf 1044959920737026108) (lf 958563) (lf 958563)) (node (lf 126452897726492) (lf 122056796831770) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 1646727) (lf 98964973010996) (lf 6936804530807277813808) (lf 1646727)) (node (lf 131403519221903) (lf 86869875097630) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443285653) (lf 117656200904790) (lf 16443285653) (lf 16443285653)) (node (lf 3293449) (lf 120955674509324) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 1026940570734198874) (lf 127558113624126) (lf 14026940557)) (node (lf 1515577) (lf 126450683084844) (lf 1515577) (lf 1515577)) (node (lf 193520556769360) (lf 1044959917650018318) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277119) (lf 7305649321597894688782) (lf 3277119) (lf 3277119))) (node (node (lf 85231410240267290920763402) (lf 98961281417244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 98962489589812) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056429) (lf 1022418281623388198) (lf 2056429) (lf 2056429)) (node (lf 3424633) (lf 999917874464882708) (lf 3424633) (lf 3424633))) (node (node (lf 88859811120682653817520134) (lf 8322482204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124496039062568972) (lf 102262903521338) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023651) (lf 124809469526084) (lf 2023651) (lf 2023651)) (node (lf 86865042718727) (lf 101159230963738) (lf 86865042718727) (lf 86865042718727))))) (node (node (node (node (lf 1138823) (lf 112159112134700) (lf 122060286918682) (lf 1138823)) (node (lf 7046897705) (lf 783713204634501150) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 963882476215320652) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 15235530972) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 102259816349703) (lf 122057602351152) (lf 11476787339)) (node (lf 3691421747) (lf 98964099989548) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 126452293894246) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277079) (lf 7969786150348663422988) (lf 3277079) (lf 3277079))) (node (node (lf 12147925139) (lf 125353252077668) (lf 12147925139) (lf 12147925139)) (node (lf 1126003273486450858) (lf 95665967775790) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8707908163813707907236) (lf 1022408384944848918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490127) (lf 990906276760911886) (lf 3490127) (lf 3490127))) (node (node (lf 4228112399) (lf 963872580610506780) (lf 4228112399) (lf 4228112399)) (node (lf 963880284776317062) (lf 102259816349750) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941733) (lf 1130522265537675312) (lf 1941733) (lf 1941733)) (node (lf 8926117895) (lf 999890386807996438) (lf 8926117895) (lf 8926117895)))) (node (node (node (lf 1155205) (lf 810743599364210734) (lf 846766894060372004) (lf 1155205)) (node (lf 3959808043) (lf 86869472100382) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 1026938369496236110) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466033208) (lf 6124985642184786214924) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 25840603766799) (lf 112159112495180) (lf 999917876880801848) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 102261024309292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769417) (lf 124803965501452) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 120955674804236) (lf 3162407) (lf 3162407))) (node (node (lf 963857191877664902) (lf 86866653331484) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685107381) (lf 963865984212058158) (lf 12685107381) (lf 12685107381)) (node (lf 8781695141208057757862) (lf 138001057775642) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473755) (lf 972858889278275604) (lf 3473755) (lf 3473755))) (node (node (lf 1297089471120080912) (lf 125351037091868) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 13490512069) (lf 117656066375734) (lf 13490512069) (lf 13490512069)) (node (lf 1941737) (lf 124809335210040) (lf 1941737) (lf 1941737)) (node (lf 102263641554972) (lf 122055857520662) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 335879) (lf 918833289090400308) (lf 7674674288259443916838) (lf 335879)) (node (lf 90673421238057828838834188) (lf 1026907583170592798) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564352149) (lf 8456732750) (lf 14564352149) (lf 14564352149)) (node (lf 1720444884832075838) (lf 990874390789013516) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 3288473615) (lf 8322138119) (lf 1044956072446328892) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 125351037091884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126021967399051474) (lf 1022408384407977998) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3424567) (lf 675618011176157198) (lf 3424567) (lf 3424567))) (node (node (lf 12416393365) (lf 8053424156) (lf 12416393365) (lf 12416393365)) (node (lf 1548465) (lf 98964368441396) (lf 1548465) (lf 1548465)) (node (lf 893027) (lf 1022418281489170468) (lf 893027) (lf 893027)) (node (lf 3342697) (lf 990893083023835156) (lf 3342697) (lf 3342697))) (node (node (lf 125906229436579) (lf 119855223881756) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521091) (lf 8456699958) (lf 6107521091) (lf 6107521091)) (node (lf 974931) (lf 138002668585022) (lf 974931) (lf 974931)) (node (lf 8926494748) (lf 91263626166298) (lf 8926494748) (lf 8926494748)))) (node (node (node (lf 1646725) (lf 112155286749191) (lf 7674674293757002055728) (lf 1646725)) (node (lf 1071953480082866342) (lf 1035914784036143134) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1098997070428668052) (lf 119855223930970) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3244301) (lf 6936714439023520940044) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 119855693922394) (lf 8560181070686570725444) (lf 1543675923)) (node (lf 66524279119913) (lf 125352379449388) (lf 66524279119913) (lf 66524279119913)) (node (lf 811075) (lf 1022408384810631188) (lf 811075) (lf 811075)) (node (lf 3424579) (lf 990883187016384526) (lf 3424579) (lf 3424579))) (node (node (lf 1946378253) (lf 1035926877187244060) (lf 1946378253) (lf 1946378253)) (node (lf 13490495683) (lf 963869282746941492) (lf 13490495683) (lf 13490495683)) (node (lf 2056431) (lf 1022425978204897318) (lf 2056431) (lf 2056431)) (node (lf 3219847) (lf 792716001010728982) (lf 3219847) (lf 3219847))) (node (node (lf 127005338427555) (lf 810734797835304990) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713566560397) (lf 963872583160873018) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 1022435875957178438) (lf 2056403) (lf 2056403)) (node (lf 918821194462494750) (lf 122058139172890) (lf 918821194462494750) (lf 918821194462494750)))))))
set_option maxRecDepth 524288 in
private def p28419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44962c38585014646aa38fc5a70a55198632285ad084a1984892871ea31f03cc8c7524586da0e828c7c0a101a145860288055050109c62d780c322c2463c138524387ae10a42125241889611fa91fc17d031239da375c6430dd548f61a58343112948e627e85ab0c6248e291dc613047e48de1a59236a47307c429552378b5e196e321865aa323184c2c986518c861942364c7690d91194e32186529d03010401f80431d01459622084d28cb719448c8865aa18b4314866471d8ed21c72862c50b218939b60be81891cd91bae8b286eaa46b192411f834306253a067a481891d011b2e36586eea46707646b05231841a362a912d22500dd02c60379225016148be2d9853c8eaf0104022847f097613da38dc7570ef21c6a3a9c7690ea519ce3b8867300dd48b621a9207a40e01ba915c6130b2613ec17082df03a20ca4287865124531d443bc87868f0b056c046472f8e5e1a663be86988edb1e143b685e8a42b06ec90a869c8d1f1dfc347522795460cbc5645225a42219c2911c6b1037d488607f812aa43f057409c51878dca1b4233ed1870cf948365d2920d17c11b7e3bc86dea43b185c3b7c7790ede17a236bc7850dad1cc63b88730a4371ab4342c77d0d0948660dd92178e6248563b886b0a4270d0c5f052118efe19f2907c347241b0d2c58e520b898a19d603786750e65481e9038672a4130ee40aa84f5098a10dc39892078ee21c9235dc7710d75248e48f8923011948160b1808ca4070a6c14c808ca40316d414144838292055c246447b88f617c424151ff85620abc8d851fd8c920d1c3a6472b8ef21caa8fdc6fd0de51d663b48758a33319241a391988f1f192415383450625196e3c786eb0c8a196c2f08312a3f345743c051cb8c9205d426a47158e2a1e143a4519d89fa46725aed1cb16b947de31485a70cb12d763228b5ca3eb03c406851f38b0a180c27151f1872214a28d6c64f235947be2ce80a922ad47b61e5808ca3d70f9422684e709c5448e3269121064a448c15782b1236947a622084d08d4b1df435251e78d66479633a806ea24319342c6824704924482372c7710dc91cd639a86e98e8a1ba28d9c4410919466e29a855a8ecb19b432c45718eca15c23c1c5b504fd1cee3268607055e0ac48d984e4864f193426f8607064d19a633487828cdb191c3c787930cda19a43c0873b2336158432a51e38b3646f45bc51a58c8e0f6c2cc91a4a3c319341218322a3bf090c2c751dd8716104a8edc5f30c0e11f239cc7910e7146b632384d509a615a48d6465f8c8a197a8ecc64d04920c925aec74d16b9475e2d6865e8e9b18b432e464f8c861e3c3c9866d0cd21e0439d864e8cd719ac3a6464f89aa134c2b085d90c9d472e1a98b5c88a3166c8e58658889f113c2288032a3ab193419344b78c9a46a2258c4b70bf212c28e9c5af0c8a18b41a8865aa3a3191432791a1239f191431485a70cb54736118855a8a5f13f429751cba34219528e4c227044214728e3c5030a0e080a8e2d12f0cb11d8633687610ae1195e32b91c38ae21e043c88760a38314042f9912922d2089c28e47418cd61d028dfc599237b19148dc864f23771e0433687390f1e45328dcc3dd0b5a19142ea85d90cb2456426851b78f0a1cea8dac3eb23670fa401951b187ce0f8c0195159a2b21cea8d7d19f0f2946b62ef8658a35714142838032a353114c27584e4a34f18ac32c47198ed21c628d2c7930cd21cec3c7866d0f02193c2ec84d0a347191432d51a1a3221e3a8cfc7790ead1d8e3b18570a33b0e44297519b8c8e13442ec8652a3330a9c1895197847e0a9c18d51958c86193a32cc6450cb1464e39c91918f221e02365c7690d95463e36587690f2d463606b80d5004e020409d46758ece19d28c5c36b07410b9602182210386079a16dc2db0be60b928c4c68f230f1dfc357518588a6137a8c1c0e30371460608481070c1145fe0328063012602aa8bec005000e05da18fc2a9063d45ee2fd8607095d124624884970c1145e6020815f011945de28185370b1d45d60e181e4a2e7187416f51718392092a8b7c055044a02328b6c21b060545ae1f2858e8943129c2508608816b00fc05a46b98efe1ae28b4c22100aa070c102516780aa088c103470d8efa1c328b2c66d0f02195a8b1c6430dd61bc4336866b0f021d0426984d50bb2158432b51618c8a18b41a98660a2bf44e42b783f6a2bb1e44375515ba28e13da8acc6690f25455e21483d707e9447e88f84e4a2ab431475883f1218d1bb632286ed0de219a433587930e8219642b484d4a273167489c513789f6185c2cb9136a2a70aa4171451b8a02146a8a8c69d0ee21a228a7c64b07ca138a8a6c6450b5a0f7432c85df09a1452e322834d02ce0cc411e8316a29305d418d5147a24e1d1a8a2c5010716148a8a1c6150b360ce432851418c8a197432f85d50aba194289dc64502ce44ec33687810ca617542ed865d062a44fe3c9913d8f0a1bb289dc6450dd61e3c18a85e10cb944e6054825ea26f07642885135885213da899c6450e721cec33686690f021e4c327855d0cb11c86342877d0e4144c632285af0472196c897c5710f261d8e3c28762a25b18342cc8650a2570a9c18c5129855e0812893c7910f1d0c863268320a24b19ac3cc512389c6181c192512189c6447e22c845b006544761eb83910841) (ReplayFast.packedGroup 6 0x4c6e2d791a2a6331b6416053178432479298ac60d0ca54c4e3408692a623090c8ea530f8c421972986c5990ca94c2e2ef856909a14c2614f82f2a60f1e643c5865f0cba15742ea9194a60b07441b98522a607188497753018c3a182297fc1d90c2e143a97ec3530e994bee1aa85af0cbd4be6311876ea5ef05d418c52f583b20afa979c59925dd4bc630692efa32a468432e5247a48e0c92976c6350c114bae30d851a8adb15b426852e98b364652941c615250549a62cc9268a5cf185489991aca5cb056409c52e3a35e48e2970c6350a794b7e15483208c9f193c32e512b8b6244aa96ec24906454b6e05e8282a5b3090c18f52d786764b5630a8652a5a71cdc31f4fbb832a06647dd52d1866a458c329874f0f0215bc39c84d4a59f03ac8f3d1e703714b363398688a597030c2d89242a593183492e52c7824e18cc8d952c5854e0c52961c15d027d4b06225847ca57f0aa416f52bd86be09fa95dc5ad23ae067c92152b98d1e19ba95bc56123291dde1a68776a56b0aa430452078776087c9038432a5671d043cc865ca5631884306929aa55f164c3099194a55b027c06b52ab813602d218fc33f063d4a6e89984d10ac215a494d52a9a3421962953c7490e8e4a963349127254746542ae8658a543449c26885690cb14a7e3a9850ca53b1d04269529b8cb21e4c948c669232947268e4929104014a6625d863aa52f113423c5295a3421942949c5b70a75071e0e381e2a523070c28e528f86d60e7a92cc4e7089a499492c838b07a2132c0b08480a443497421492210f154a360ca848ca517112c23c40c9848a032414152898272009c06b5287844e0802942d1b709a14a0e19d8650a5030de437d806ea4ff1d143b943878b460e1c28d527d85ee0b7293dc6690ee9195e1eb8656a4f3056c09c52778c1e151431e527585060a141208204a4e7057c091527184860c9292cc5a324b149be8c08122a4db03a4935c6710d8a0a3a934d1930ca1499e2cd8650a4cb1134273838b08f1498e34c8666a4c3186428d51dd8b464772149c2950526023292fc4e709c149762cc9194a4b7168c30c92598716146a3b5c4290ed5495e2cc92092326465292ad1f9062d493e07980d4a457125426552218cd613da904c44123e30f6c26846578c8608fc19a8656a3d308a40f551c187ba13428cbc3db09a9463633886c50521459625884af08ae04e28a4c4bd0c7544ee07880d4a25708e42b8511f86d60e8a058c03701614476321922a88a3190c228479180a2493a3bfc64b223d09c61a782708efb03ac90447798c5e47c23bbc33522751dc632491488ed716a488e471f89fa1c7a3b4c18b1cd91d9e02592208ebf19148b2475d8c8e47a23adc05523811d56029918c8ea30d0c8cb474d8c8a1d32296c4fd0a590c5e32483168a1b13ec286411580720452294c4fd0a51077601d81dc83b700ec0ed4379807a0de21bdc03d06f502be01b80ae815700dc05540ad806e02b2096c04b025904ae025812a825f012c0974129809604a208cc0390231031602480c4818f012406341f5809a07d20fbc04d03ed07ce02681f2823700e408d437d807a0df20fcc04d03f1045e01c81168e9f19248954395809e0e521cbc04f072d0e4e02783928cbb191432e452b89fa14aa2f4c7910bd11d163c88754802f1d9c00b47078ece1c1a340c7670d011b4e3b386d28e4f1d9c39346658ee21992388c7710eb51c163b887048d871dc4361469d8ee21a72348c7710d211bf63b887108db71bf436d472d8e9e1cb2355c74f0d5515c63b4857086d31de41b447378ef21dda36cc7790db11c2e3bc87508df71bec38547298df61d7a389c6fb0e6d1c0e37d87288dff1bec38946f98e8a1d7236ac7450df11b163a286d48d7f1d1436246bd8e8a1af2331c77f0cc51a9e3bf87028cf31dfc35346778efa1afa2f4c76b0bd10da637f836880df19e403746718cee01ba337c67100dd199e337806e802f199c00b46658cca005a331c663002d1bce37986fd0f36468a8ebc64523ad0c4e32483128637192418d43158c920c5218cc649063119563218654a25b190c89644d58c8e1352268c64709a1134e32384d289af191c26b450f89f6143a288c4fb0a21491602b9244a43f014c90f51f580a247d2917c503245d494e07a80b4a39314048e4518b80ae462a928c5ad234d46a632591a8a30b192c8c2431f8c9a0c7a8bac22122e9080602a820084070154101420580aa0812104c05504110e8e02b83a2874f015c1d343a180ae0e821cfc057073d0e9602b83a4840f015410341e580860792894c0552251138632584e089bf192c26f44e58c961392271c64b09c502e601f80b8839f141c0e743718a0a0dc2091c0410245034e02880d281af014406b45418a06150209dc053027504f6029813c8283014c0a0413f80a604fa06ac05101a9033e02880ce81a3014406840b7807e02da05dc03f017504e602981388a3b140428e45218a02148229fc5030a7d14f6281853c8a77140c29d41e38086078a0f5c04303d5079e02181e683d3010c0f4438d808a0e32191c64d06450c963268324a287190c8a1451f8a02147a291c5010a45463e028918ea3d7192c8f551f38c9647ca8e3c055238d493e067809f249b02842c7524b874614141b78608a49318240879124a48f161c12482470c12115622a84570065)) (q (ReplayFast.packedGroup 6 0x515e9b59456a8e30f34a37c495073d51b60278367250151ae119855aa6bf05349af5469813602742c75467807206fc35786b10d1e19cc00381168e6b131439a8306a8cb14641c6546384424f02063c41f018d50e601c9438a8c300e40a883b92871517e4d2897d065e27b2a2ec0ef016909de306865084e709cc13b858ea8b7122409543fb81ee0fec04e80b6a857040415d8114815f09440574261842250aa12cc2590ac60982a2cc3c50a6a491290bd2170985145e28b82e4a8af057424c813aa8ab19c43748302a62f00ec0a5804b077a4c5aa29c21705d60c0a0eec20d038207729e3c0e9278d514621e85a10835513e04f827301a551360dd9189022d4a3e1df928ea89700f41da91e49c77025c06247698ed238ec0c08e449a8335040c68181195951262448d32a88f331427a8cc6a88b378427a8ddca887353427a8d489a07340c6af8dab057a3402a20c0dd19d550fe15c814f022950f60a280ff025150ae1748302a84f509c6fd83b31c2548c6a1592311ae5004e00981daa87705540a68d0aa8734794a1bc693022d35066a0817f197550d68f286390dce0c1aa19c0e3012602aa99ac5010a0e4cd2a18c0ed01be33aa681d4311a060adc67e543185720aec6b0542f9b9213d46e6542d880e02daa15c2190426356aa14c03d00763592a13c3bb076e37c2a12d4250316060467d54259a0605f46a0541fa83e19baa11c0e301d63312a10d3ff13c94d0e339866f0cfe1a3c9a1541f8d1e046aa08d41119760624681541183165042a0ec01f00e202daa0dc2d327a9506670984f51c39505e026804919bd505630185ef08fd504e04c80d2a82306346534e199c3236a41078d8a9c3308741098d748f670f0c3d94e0f9c1e13d470c540f9a1613d4684540d82fa3512a05c17d1a915026683848919f1501e0a3814d1a564f3468546ab8d561bc2397c12b0e5e130aa02c73309894f360ac93cca8071a1406254018d5a1a6409453d58a02141c9ea53ff8a02140c4f1854513c14ff66df86391c294fee6db8db107e232da9fcc027016d4fde0a3812aa7eb1c1c34f53f3809e012c69353f181d246329f7c5f70c06140c28283a109694fb6281850704094fae70584f51c294fa62808507045a079a9f3c44109a51ece2818505092a0e8a3d7c7af0f6602329f2c40327c70f1c1c653e19ae6345415d8dc0a7bf198c36753dd9996062468653db999605fc6a853d9840a09fa9e3c673278d4f5e07b843ca7ab08ac0f353d38c2e142c15f53d19c0638642448d2ea79f0f7426a519b878a466a33ac67509850ace33886e922d9072e0e582b2a68f05749a353cd820a048a8cdc2272335246631c850b12314f2e3838732a79312942568608a78f1ac40de53c5844a08129e1c10502b204f29e0c1c303c54cc62209330a77f1504943853aa77b148c116851a896f04e425b813ca7773ae4823825121254ee607a80f9082d4ede2e88362835f014c02881aea76b1cec9c191d48e77181c39d53838b1a091c124877ea6eb4b4c3ca496b8c5a468a4b4d3750ee525264b5896f12da4e0c4a486210f2625a20f5c22b03d5252633492e912914ece2818635260125a64b48658a76311fc206847ca603112c98052698c56110494d5209a4d248229d7d2950cb14eb622093a88ef313f43bc53ab8c0e136489091d4a75346548c991c0a74f189425e93a5a32a4e8e93d863aa743056c09f47458e8a1e029cfc4bb09651cee27283eb0e75488e3399222a73b0f5c210539b896e16348ea53998e6e18ea9cbc3e52351451630c9144a72b19fc055539381ca0a2c05592110d9d4e468d1856b06254e3e31a853a8bd30a7c2f4538d87960e329c5c39124a21e5c38e8420a71347043a0878b0ca94c1638c86c907e64c1412d5387847a0c4a9c1d38312d54e162a1925aa70718344b649698b5a25a29c0c6210cb14dfe1f283e9071949f63cb87950ea61cdc287863d03a249f29bec5fb05b94dee28c847ea53f112c265477ba53e1dea9bcd12723454dde19a8654a6eb449c32c53738c2a0cbc3285371805a009c0999328a6df0aec0ed536d827a4dae086810b0c111bfe37f868aa6d307fc2db827e883b03fc08c4415883a15e420a4401882210042c75367855e091c19253658a4e07d224dc53109360e8a9b1c0e3006e012c07f866f0d1e4d860c48116a6bf04040be8116a6bb0f442ad85230b3e156a9adc61b0a451a8e37f86a2a6b30d9c1bc4fc9809e012c7e4484790ae211c1a38842a6af021c26541f38252004c0f9525f87ca497a9aac5eb0bf211f29a9c3b10ce54d461848362a69f0fec204858ea69b054407f84890259117622e846d0c114d2e156830ca30303fc08b42d9845a00b48c082d92693145c0f3468384420802035c06b00ce01b40ed86bd0d2a1a0c9a1c115001a02aa007c06b00ce003c0099342a68f127409e53458a62156a9a1c0ab2626045a9a0c4a9073d4cfe9088686a67b0204265533b89ce13b299cc09901de034299bd1a3227f44fc18953358452079a999c22b03c947b602291eca663189425e848aa65f15748d145e18bc20c4a996c20f03f14cae1dc8e12a14f37fc6c185271c39428e85384f521454ca622a84b2a23f0efc88f53279a2a0af46b95325808a00fc20b427183e209c2991c33d2643166c32a41d38546074c161531f8d1e1a6a98ec0ef0175) (ReplayFast.packedGroup 6 0x3d54a2681311d3605ec126908f02a20b6407e8069005e095c0719439075e0b7e1cf908a85b301a407e83a9079e0b7ca1c42579d3651347aa817b049a423c2f985f104ae0b54099810e84af03f40a881170d2604c4034802f01b25184a25908d2112145421d838c849b11b4844824d1f460514034934521160eac9b1424d87a204c403480fd0042006c0ae808d01b20534a1c83ab21161274265417b9eaa36446c9817b028a05440a78fa3211e41dc16c936a82f73a6c0718e9b289a03f47aa81170d261a0434686a50d3204c4036902b007201a4016802f1b1e36446c99439075251bc1f6937b28c20ed41d7908921160e34289946526d63e8c7f494a30126414c05581c104ae093400b83d907e64c1438b86ef06d2110c223812b025a1e3c0bd537b9eaa513409880fd00d250e48479483005e0eac1d9937b211551be07e81170d261a0405680931fd1519629883a0a89b3d540be8fe885b3127ca4d4131805a5132060c04f287101b67aa806d1f463fa40be814d018201a407e8021003600b4a3782d9211a0f3c0468131289a50e407180dd28f23a6aa26c04f009a422ca51905285b351bc060806d1f463fa47aa80eb05b2423c0ae83d128c90b66075817d029a01a407e802709ea50e4a26804905b151be7aa806d1f463fa40be814d018201a407e802f010a0364a1c804f21164d0484954659eaa01b47d18fe902fa0534060806901fa50e4265804f093a422a9a4c499212503060368fa3005e36446c983a92692422c0609089076a423c201c49d073d01b60178d911b2601b484580c12112100c1da83b3211e4dee846947121254d161e28701805e51bc84944038806145e01681e2883b02041864403880614247aa8d931b2201b484580c121120514025803900d2009c15a841d0d261c1c8f2837d01b20fb405b80e31d35100e036908b024a00b40f382ad0a2e00b40f383c5005e36446c9855b0a620b1c22b839e81830f140138021003600b428c844f03ce0ab430e93450c1101b67aa8145009600e403480fd004e008400d802d005e4d24036908f018242241e5851928ca113c0f382b50c3a046423e93b10d26100c74d91e505bf039c84640c189120514025803900d203f4013802d06ce0b7c20e82b503ce14241bd87010d4e1c3434c80c10cdd0b7e244804b00d203f4013868d0d261c3434c91e501830e4ca2d80d901820b660c9949080db4d240368f55005a0f4416c908927ea4dec16f81e6a7eb008400d80d9011a058c83b82eb210d4dee2848367028a012c01c806900de1bec1bd5349875e0eac84782d9211101b67aa8145009600e4034806d211e0f4416c908906ce4dec03786fb269214241bd5349805a4d240f3537b81c603ac74d908d27ae4d2e2039090a6933d5403682df211d485e351839685bf0ab41e88d930c3a0b7ca4d93b30ab50b66016851903ce0ab49a5917280db051407e802d269a1a6c347806d211214640f382b5023101b69a6869b0d1e051490b841d0a120ad40f3406980d241dc10f9095042e40ac1089053041600b46c88d9300da52ac16c521786ce4d349fa837a8a2f0b7c2f8810e80db01a403682ad22e501b60168f5500d241dc10b902b0422414c10581e7040a01a483b82172056087c84a851921121424108905300da14d4845836706f63fa437d869726bd01a690b9095043240ac016820b03c6082c0169217212a084c8298205043240ac010801b004e113c036806901fa36446c982b5055a047c16393b31eaa14e408c908b0d1a1a4c3838517211e058c265808507920f34844908d06ce0de41f69485291d145e34c85171f4601a407e945b032613cc84952178042006c0168027089e082c0178d911b26527c7aa921721160f14a519053041a40ac9a4861d058e14c424d937b0ab54d26a5281e726924deaa4fc11f294d485e28b8fa30416527c15a94a5211e122410585171f4601b40348065294a423c90b84f50b964232a4fc1110a2e3e8c034820b01fa009c08c868d0d32527c844934b211e516c0c994af061a0204068948d1e0552be010801b005a009c22782ad021d4d2e1e58d9302c6526c23694a526960b8c9d994ad8a32156aa4fc0fd00d2046434987070a2e3e8c036820b1b260d9ca4f837b211e14240b1949b07a252942ad934b2765527e1b3806d00d2527c20e85090d261c1c1bd54ab8a660812a4fc48900da01a420e868d0d261a5c38687070e26527c26154a9881a4242a53c15f06194f2e9e584c2a94b058c18654a38a6a0812a3dc485073d485e90b947aa94313d484683c1073d51ee0df81bd031251ec74d549f80da082c1b38393072e0de429284290ab60f3c846549d878a0e8aa4dc16329330f442655493881a02daa00d4010371145e105851720ee056ca494517841600b46c88d930422085c10f905320564254102853326d6187428b5493a9260c32a4bc115292b46240dc5493856a04147aa8fe900d2019407e817d022a1a3c35781b90332421aa48c0d11e05523e05b8e9aa91b065c7f4548b880a10f2a44c093015948560a38195242a04aaa43c44d09c552161f89483a12252062339088a8ff1ba4350547d8d5e06faa3dc193033651e699c8f02a8ef041409e4813902a204c0465475879a132a9a9c04f26a50b5600d80210119006600c801f01190b1e16a82c70c1151ce025819523cd))) (q (q (ReplayFast.packedGroup 6 0x41497253658b5a4e2a9aec23326b9496630c9258a49b0a9c926502b877a40aa7aac14f1ea94d860a7942a87b3101c1ec437d81c20df2057c0e5015d031e07080c6a6b3052ca2d534b82aa501a9a4c14d26c14d161099364a683085c9b752778c4649da887c15d221d11de1168476a67b089ca51526582fe50ca3bcc5a90ef108a611481e48ecf1864932471f8c521c7a3a8c1450ecd1b36324875081bf037c14794030d994c1604c945ca5d703c4a2752cd81de504a922c3c12489462e1df918aa2eb010c8ba52b5868e1bcc8cc524d847a0d1c1894701855a1c021c3c557070d48560b984d4a40b13548ac91a2a33715742b19336a30308bc90251458452078a887c49f0279425607b80baa12718642904477879652b2232c46508ee1822847c1a7249d42360f192eb03c9422e07880d3289e4932844c24504f6493283bd1eb09e114ce11385330ab5414e0ab8672a057055c31c84c49f4700f4382867300d7002c1bc400f801e01aa7aac2bb02353c9633e81be9e071abc0dc4e3b832e38ea6c9c6d30d65363e07980d28e0f18640344701855600ca341c1c30d051bbe079843c8a2b4f2c1bc45138c9a4ad2139c2730a1303c43c843f387ae0fca236c3c107410a16042933c84fb0a142c1827c88131e6c32f440389c2138c22984f287b3192c20491f328d10b7e19989a285ab1e243a9851084af0a5c900424d8c1a4eba0a8cf25221e107c8854109828a4602034c59f0a39006e00d8069211604247d184a92125006e017801b011601a416f406d805e100a034c1091f46006c043808b1b22364c03483af0756423c844846d0996127c9b540698036020c01380691e0603440848fa3034e424a034c1091f4604147aa8fe902fa04247d18fe9009e05440828f550072006c034948d01ba19cc33f868900d905460848fa3020a3d5400d808701160544847934909950426084801b01161214043824d0996423a126c109090a006c045802f09120b7a098c091026105ee2d191448263036c05641099fd20424846813101c63a6c00d808301164d2c21e41318096051c07e819527ee1a7c34d868f0036022c034802f0262422401e91e507560edc84590950aaa0e82098d09108e64d7c7aa41098096051c07e819527ee1a7c084806901d6485427a908f2122520401e83b323c9042600d808300d2009c017817d02fe3d5474d9091020e042412b80b72112101c01e908d01d605ec8f2406d812e020c045837d211a10f41f680ad26963a6a00dc06d003604c4847401b85aa006c78180dd00da04147d181471fd20654025806901fa00bc1ec908b212211cc844944b0d3e09321ecc01b1e06037403681051f46051c7f48195009601a407e945b0d3e512c28942d580363c0c06e83d9211a01b40828fa3028e3fa40ca804b00d203f41e083cd078e422c847908928b6512c34f401b87b24234079801b1d364d2c98e401b80da0f64846801b211e142484481051f46051c7f48195009601a407e802f01c605fc16a81bb28961a7c095945b090a5284845401b8042006c0b083cd01190b562849089007a01b40828fa3028e012c03486b10d6619cca2583a9211e058416a43d987b200f4289d0890a1301b4239909087b300bc0368107021205ec07581051f46051c7f48195009601a407e866723ca1a64359812b090a0f64845839f0786423c27a81bc89370f0c04643d980da04147d180fd028e3fa40ca86990252516c8478161210e0bac83b811f06190df604b80c682f70ea41dd83ad212a05ec84541b3828e51ca0bdcd911b260ecc1dc9089211e11b424d8608826311ac848406d86fa3fa4036909502f6423c1de81311eaa01a40be81b3211a13d4a3341b39eaa06cc7f4817d06fa01b484a817b211e0ef4098806901fa0f641e394390042006c017804f0092422c78180f3073e04cc04643d986fa06cc086806d212a05ec84783bd02623d5403480fd0042006c0179439009e01248458f0308fe0f0407985eb011a4d049b8839e86fb06cc0718e9b21260b6406e8f0285b3069c99c41b380da42540bd908f077a04c47aa806901fa00bc7d1804b289a50e40d984850912422c1cf83c101d642320d9c1170d2e1c4c3468699077a1d9c0d984c284af524c848424da8f604aa0bdc17b21160f0c380417b826201b484a8f5500d203f4013804f0762093484683cd06fa095c7d1815d02f60b5212bc0271eaa0934846837d079a04c407e8021003600b416c825701b24fd4046812902c61a6c83b868f022a0ad415d81e32055095e126908d05b2009c7aa837d04ad0b660c982d886fb062474d909106d303dca1642d9804e523478180f301a1095e027806900da42541d881311eaa00e48f3424d809e01a40369095076204c47aa803901d64794349935f1fd105ee06c9438826305347aa406d9eaa05340bd8131289a01b48158f55007201a407e80210036093484783d104ae023426580d901de03dc2428f03211a523416c87671f4612747f4908b012e0eb496680c685b31a6c347811684af03f40ae81631f4641dc15d81150d2a1ba4a299086849b05ec098944d1eaa01a407e81170d1a1a4c33b8707049a095c1f694a921120ed4a25935906fa0de48458509002a0f148cd855b20a614940fa826301ba504c78142579eaa5134098817b27f2093603480fd01b203dca30908c82f7) (ReplayFast.packedGroup 6 0x2a340c0933695af47f456b83e50c920a9c3ca94ef09f6189c307876f087e541a56bc2a7068e0e1c9c592050c920a9ca7784fb0f2644f43cb8719070e4e2c1a3831b23322b5ca6b89b525e6271256bc96115ae061c2ca939ca9df1134a7783e52a0f139c27154ef870e4e2c1a382a729de48162b1823d12c22b5c9028ae2a9df1e4c89e83870f2e1c641a382a70c920c6c8cc94ef29ae4e1c4f689b52a0e15444f984fd0b4e3fe44e25507870e26d42ce859f0c360a5c2da851b0ba60dcc21383f3138953be0c08960a73b455c571532f8b3e315a979c5ad1ff148163cb871922ae1e4c89e9507031a0c52640cc810dda27b2579c96d0dda2d1a3d2cb3d2345193e2d689c48abf10a49ce4387868e189c30694ef240a0cd41c389570abe4bcc4a8455f8c1a189c1f284e70abd0e1e90294ef066a1ea43d587a50f4e0cbc4a5860d27162bcc1a386270c9e4bcc0ba92ef12a24a6c953932f0b2610fc30e950d12b60e1c25d817b071611fc09082d324060d8aa33c5b328cd5436313863b2a1a18fa2afc3470abd26c62cc85931361157e153855eaa1b18e427b80eb07760bea2afc55f087e138a997c7750ee619a4893932e9b27364c0dc52998c32496c1c58543253211e2a85c43901191cbe0a5872eaa0b187423c847d070a54129c5d38b29de0cd49028958a99749744d7538b95f6279c19894caa40b0ccca7742fd8c224e2a17dc2fd05f6479a376c1730dda4812a84c373097611e28a5c5ad252a45648a58796a2b3456494a5205863615ac2b79204a297178c8a546cd854e0c6c366823d15195416090808caa070dcc24052c587ba4852579d5050652189ca778af32a0a0ca41a382a70c4e540ca77919b15c616b48d187970f261c6489e92c523d62b5c4b0950782fe455aa82c3290f35540e19494ef06522beca65c23d29964ad2579c34715c616b48d18793227a0ca49268af312c1540631a918aa9ff032c21e54ef8c4e18347fa479ba49a47ec3cd91fc95e70d1c962924d02e62bca94ac5ad23452cf62d78b3c9feb0a9c1a3919b0ca253bc94a4ea59d4a05fc7fa4b11865a2c42a7ec6350b6e14f220ec08308390e6e31a839b095d2cf62d68b3ca9f716cc29f54f9a51e14faa7bc5530c6a16cc1cd853aa9eb2bcca6b89dca70f0d1ca6b9387130553ce368828aa9e3162c141530985f24c2294ad19b252953be3c0856b22ba4662a76c4eb0c9646d4976c50325d94e3e2db938ea9d716cc31a85510a7553a63c98669255d4de68cd92950ad61baa3c7c10b02811bae37583128d570ccc3c7455f8d56157c2b293792329539e36c82bea9cb168499254e380a601440d45319a6321e1aa70cb9529bf0cfc96f54dd8c0a4752a6dc64d24e21814a4f54d9a9421962976c45325d9535e198924ca9ab076481a54d3847a4ad2a68c083019649d2a67d36b028153362cd93ae8de71bcc18d54cb8b5a3142a64c27d044e49d2a63d2910ee909c611c8270a98b056c09e539b85620c828a5c649047a3fe61eb8ff88edb13ac39d939a8d57190c3b6876f0f261e1c997456d8c8e19643ca856d0f25064615082c282cf059c8a586ab03214cde1a585af047e4cdaa61c76f0e7a1342a60c58d05051d862d883d70ec151ce1ee9472a97f166c2d7824ca97b167c28d54bb8b5a52e62cd824ca65f4cbc8ca54b78b5a1962a5ac5450e3d513e27e944ea967151497f452f8b4e14ba91bc333047a166c91b5255a4aa194a159c21b056552c62f7850122ea0b72a57c0b9013a138aa56c4eb23091e3e11e878ea9530b2c304548189d6114c32594812351529e0be8f64a73f04949cf541382b2504a923c635248d15b63b791b70ad94ace2a8851c8ebf4acc3af445ba3e6116c27154a18b5e52829bcd3790f01528e4f392af13c145668ac91c0a4ff151493b927f0e3d52862d68b38a93f16d48ef54678aa2174a22dc45908b6519c2c7532580fe011401f807928a24c92a4dc39d277d17a631385e8a8bb5174095549187ca1062a47c4fd0b520f742b852f989fa4be2a46c6db0f19521602b84552792043aa41d469017152068da947b8b0a18228dac2ab236951e63808608a89705d40b389de855f090c8ea82af0562512c2c083eb07d250cc02a80328caf16642d88656a8e716c42b8547180aa015c2a0546f8116080aa36d21b0375519e12282410065518630d838681f7032c07d545d802e1a7aa2dc4fd0b5215c2a29c4530c11513e2d48760862f135c2b7831694df05cc5375383848207fc0e7516b8b4245aa7fec635245d0976054859d04b93fe62ce8570881f4e0c39d832487ff0ffc207858e9d533fe40bf8ea89d5b3ff40bf8eaca89b189c4cc4fe981ea02ea74dce9b02fe3fa2270c54303a214721cec057073a00ca193c3270b1a1382a25c60709c550ce13f91f5050d50b68bd921f097150ae15791d4a77b148c9de81e2a50b469c22092850f254df62f5937ca827041409d54078b26184c28751b58c0e0ab48da84e48f1f19448fc878ea80705a48d646c78b2a13ec0ec8239066e1d843639138a7f3151491c53f5a286468497d4e7f81520cdc73f53cb8172026c1915295a52a468a9c3c2a106564e1a9c5c2f90c4e18f29bdc14d28cd1cd60ab8734a48f19349234515876a14529b8c3ab28d9492e02b924aa56b18b495a536f828e514a126c62104994d8e0a39362a5cb)) (q (ReplayFast.packedGroup 6 0x4c14acd55a786660cc44fd55a587a25682ad1c18902fe33eaad0c23115f155ee28085032af62c0aabfc50b2afd567e6b48caf07e23592913d22706720ccc5b455998a02140c1199598ab3b4ec41c6559b997637141f88dc8ab330f2c2ad5277a4f649daacbcd170336336aacacd371a760944656559387a22be2ac8c08501062be2ac7cd611b22094465d558d9b4235b41288ccaab1736346af8251196d562610b821b1ab9561e27a84c2ab0b10141c655838a06141424e83a2ab03356c2858d7caaff0944660557d867248caabdcb0b0a8a2c1aabcc4bb08fd55de01d8217244555d6077808caae70a8419782beaae3089c8e355418a061414aa0556f820a4492ab6c5010a0e08a2ab5cd6d0a1637d2ab4c3c908f94d260069348aacf359c703850b1bdd411615c82bb208955961e78af8aac727e44f7854513e955863ef833710e5557e19c833d0f5d5576124876b81a606a238dc76b0e361de2aa8c441256144368898f27083e4432a9dc07700e6132a9b2c3d726c952362d69380a68f0cec96b948d05851d8e2cd876280db0f0c03693468973014c02b84b8a85b17eca16449b80ae126a992c58d0af64c92a90c41d06c5546ea8d835306a2287aa8dcb1b06aa28faa3dc21b27e151e622684e4a8e7191c9c485e328e509be2d5826ea4af0ccc11e834b239f16bc2ea51c38b360cf4328513f8c2a495a067d2dd019d3c5e0cb8f169923473c8d7871e8cb7196c6484c4f8c56468a317c62f189d324e30e864b0b0a0faca3c4c0b8c9651ec2724bcf89f6164c8e1919096931e0432a4af98a0614042ad465b8cb6166c57c465b9692302ca90865a93cb54ec3c0465b99262d24605951b19262d24605865b0ad62f3c8cc91fb0f1a195232dcc9313ca1e0489395512345175632d85d50bb644fa2ead1a30baa196a4f2c9e516924ddc605524d866649329c8c62d27212e462ed86508d971b243c4865484df0d0c32081f10d9609ba5a4cb9125be2d22aadc2330619556630e86830402089416e519d845a07925c8c33f16932e446488af922861e048938b49233a324aaabc17f1d4d55561f19510a99b07646b1519d8e9a2f3a627c5a923392d266278b9125b22d245e783511925313e6498c4f0b5a2f3c3168c910c2a2be419c94ccaaa7166494155518c5a2f3aa29c64b28a55536aa68650aa9f1874021804105c155368fc8318aa971a44332805d0229552610a828b0da21aec339800903b54bde0ba92f70bce134aaa3d1f9232155160e89406a29318948a455438b664efaaa0c3c5074154be27d952eaa7f071412554678b26519c286553d8b1a104a5dfcbff03c22efa5d8c1e117612f665ec8ac2a96b1e243c387590e6e52d41749276aa77449c8e955398b5a53a432c553784be039412d4bd983c22f62950c739254154d65fb81e1176d54ce1ed9284aa6307845d6552f8b2e44aaa96c35506a224eaa95c5ad0b5e2c8aa94c3311569549e0f08996aa4b07845205523a5b2252250cca1925b2291a8d6c17323593fd61998ff4aa430cd44f2551f96360d1c596476384721d8a2f0c65f0cba15ac2f0551d847e51ca862d0c5207d546e1a38bceaa33474c5de55178202525e0a69496aa2b18b47fa55138b6a45aaa88c5a127f1543e2da82970ba554361a98ba2982f49ac10d821d0c7930568d293070cba1d042ef91f098270f745f9c5ad25092b0e60a8c13182e2fcc31086590f2619a430691950b362b0aa83c6190a392fce60b85ad17e507ce34e86c303e553d604880c48ef749dc2a2877aa9cb0f94a7254efa3b202e2a73c0270102048aa6bc5bd28d1534625e9220a9671684988860523fe4fe2a58d14306720764a7387868c3715bc1fa451b8152167c30d85510a3614741b981d122bd527e22091c0a80f501ca33d229255d51862cb94b2a8571814a5853f98c9a527a123c247285545ae325916aa73b167ca33538b8c564a52976c64b25d914be314852ea5ff165c97f527d8c1e49f29c3c55124b548d61a28a22a40b0f3421e46ab8b361aaa8fec32b161947260e48208a297140c2d985d3190351a49294af3a36e1d7238ac71509ed2b5e5088a6523de296a28fc5510a3d1e96040843c8ee302e41f591a88e8b10a41f946eda3f21902366c3431625193e957874527f119061539234870f08fc189431b86d60e320f0d1fd0d9a0e1c1a38627054e19243cb87950f2644f4a7a86ed12c208f418d81e1190213ec30785970ede133c327857083c3189c1a3938b070e1b343c9913d29ea0a9c37689610f4a1e5439b872b0f2e1d6492d854315ae07844e884bd23661904176871f0ee12b5e3c9913d070e1b34a7a8627068e0a9c37689610f4a496c2a187970eb22bcc91c87718aa227ca0f0c793227a0e1c36694f50896189c1a382a70dda07848dc89c483c30a9c3138347070e1b343c9913d29ea1bb44b0823d0ee225143d2925b0a864e1c0bd81e1071618743f187df0f2a1cdc31d84bb08fe04842da829728c21544a68808c8f4b26d48a589c48d9b0e1c1a3862715ae1e9456b83870c4e19243cb8793227a472427d86cd047a535c4e292f3151b47ac4da46cd868e1b341538a8ca39347ac1a3838715ae1e4c89e86cd054e189c3cb938b0c922a3411e94d7270e27b430d896d0b5e26d438e89c525e610a41eb859f09fa10844f9838f0aa24724a7d4a8d92c2) (ReplayFast.packedGroup 6 0x2c4c13f46cd8a0e151c28081e90a5a2c1c281820910ae356c449830f068656cc36648578a0e151c28081e90a5a2c1c32782e91abe215c281852d160e161c30291d52b5d224e28185070412151c28081e90a5a2c1c2c386051ab64754366889303b22b22589c35f1af1224e6088343169d16ae58385470b5614b432785010a062da45618c112b6a2e9a42cc58729b9215ead98b1290a715f42c395b1257916ae2be85870a0645a499a827e8a8f140c2838b610412193c2968b070b0e140418f85ab10b20bac1748d1f2ada35d44498b5110a62d3c42b8b550a8e2d8428185070412161c583831f0a5a216417482eb1a3e16acab688931a6635e22a3c21b0c0a17bc16b8cff223a053c2a3926c912735d42968b0706860d3c1348a5119be069c6c3485996c214042818587160e0c7c29685070412193c6bb95af169e2d4442c95b91125216628385ab0a0246722d5c50316c2141c104864f182e35dc42c86052a9e17bc1708b070a5a0bbc69081052356023c16e8587063e56b41a295af151e2f5c2a185ab041a0d7c6c6958b01be4c146714c178c9e2c1c2968bd70a8616ac01d85ef0c0a0b84281850716c2082417582e9042e347c9728193182e360c2358d84982f14b458382e902ae17342e58d751b0213d41dc890f278d2f5e2c3831f16c22f5c3278b070a5a140c2838209112614046bb95af2b752f5e2f7864f0c0a0b7417085030a0e2d84104954f0a5a2c1c2be857505d60ba468f8d5b00a605641af82350ba62f5c658909501ee542a5ebc64f160e14b44498d7504a255ea5b0c52d160e193c2be85870c0a15d428185070bde098c5b0827f050608148b495b104160b8498285d3182e2f5c6d44c178c9e140428195632af65654ac5817f182e32cc6578ccb198e4f9431c957f1935305e0bf846b19952f5e2d58d5719a6024c128817f27252d86327835f16c12e9e6e093e105d656a25cbcac90a023044327850703d22e5c5b44b618afa161c30285ef28560b74ab6827e912737041748d8a8b57357c6b982e92b62356a296c64f0c0a17bc2968ab72ada0d7cad582dd0b562e9c1958b608b5714045eb864f0c0a17bc16e92328a5b16ac2818bdb1126225c2808bd70c9e141c5f0861317be15143118dc11b5237740f6820922d2098c6bd832923221e243c3815301d21d6439b8c170a5a0ebc31d4ddd8b5636a4583857d0b0e09fc6c58265163d16ae5f085431bba14045eb86130afa2c1c2c395b104fe2c7c2818bdb0b56150c19491910f121e1c3ac87370b962f4c5ef86230c7614ac13292b989ea36626eed3b91af52c1e2808b0717ae2f84309850317b62f7c2a286232572172c5e993b91af60ca48c88ddd0f0e13d49cc4d7b8a022f5c32786050bde35ea919d23316c14ee6280954517ad4ae62818b0717b614045eb85451bd535ee16e8ab72afa2d82583cd7b06be2c1a00cc5850aea4ee420b801924a5376e2818507044608126cac6052621358e08d804f07624ae2583d44b2b6e2c1c327857d0b0e140c2838505299a36b41418d952b7e08148b4808b1ac60e8401d8ddb0762054c0749549260a140ca668d95197e45a41288d62a89756f432785870c0a36b48ea82f9183529bea258a6f128d56fe2be858704fe56c46f555bd861e35ec15a8340ab6f56f458385012b6e2c4cad98d62ab6f2c1c5478b550a022d3c2c986131af60ca4adb55bd960e2a3c5aa8501169e164c3098d7b0652141c0f495b7867e2cc4153823d0dd556ce5a781d9151d56c62818507044e08126bdcd7b1b85551e30285010a0e17bc11482dc9af735ec58392278c0a47f49388a8f12920cdc58951fda44e30748fe8b9c9af72c1c699cd331af62a3c19e8b549af717bc327860505ba55b42819169299934ce3028d7b135649c44b74d279a3e34cc2938d26a99b15f42c3827e9af727ec1998962972f07646af4b078a06141c13182091af6551c2818ac30a06140464c85870a0e0c7c5cb8b0703d25332ad5c5870c0a0d7c1925547aa8e140c2838263041235ee0f88d7aaa8f0a9c281850119323284ad59547070d56ae28195b28c9f3394ad895b70c9e0d0cad58d7a8c9f193c2be83610b0e339413f85010a0656ee5a88b4f2b7315145a955b78c9e18141ae8587064a14042818c11158656d62a28c1aab5756c4302835d0b0e0c942be836119ca09fc28195ab2b5e370c281857d06c2161c672827f0c0a0d7419295ab2b6207c4ad68ca12b670ccc58355b18c9e14042818bd717b615145ef55af868656b2ad5c64f0afa0d842c38ce504fe14042818b51169e1514ad555ad958607c4598464f8c0a0d742c383250afa0d84672827f0c9e362c6eb8da91bd6099459883111aad371e6e38962ab57327c5ef81f116a556a69e68d32a6574cac1de83bb1c114cae9958e1cab4f0ec41d78e1ca7cb140428293e485ab164c30982d5255d48b61db83bd1be533962818507278924ae2818505074122666f7850b1acd216644c892b03e22162366c6cd16d1193e2818507046608142be85870c0a14042ad95652b320ea41e283d106ba0d84192827f19ca1404281864e99cb1404283919d19ca371ca17464f961a2c2c5818b07151e193c55b4ce599ca37266e38b0d12c60cd45644dc7ab4e307419e89aa99cb50a46e68dc91ac235e46e3815501d60134106806f245a1c0c20f843719ca)))) (q (q (q (ReplayFast.packedGroup 6 0x25c40f0897296c31efc3ed81e10f6d27062cb8333247526fe4e089bf0a8a270a5a7d18b1bf92c4e2be85750ba527ae1d79052925738542448d2c920b0ccc328477b8c06140428285ef2ad20e32390c5010a0a0f1cac246958c26519a327c3bf12550f3e30185010a0a17bc1e5959c87474cfc055435b8bee180c0298057096902fe98b9404802b005468280bf0cb60f3c05f865b0a5a193c0d883a31b620d6c6fa8d4502fe17446608d97080e0da498e8dd9011e339c06fc26901bd193e28189f123ee1e4c33485010c9e27aa1e7c3cf1be10e8e05f852d0a02140c1d189f113d647dc3c986690c9f4abc4fb43a38c9e351205fc0151a0a1c846f7804f0d2a064c05f877b1be60ebc4828db1283635941d18d4506ba0d846e28d970302093c4ac49058746055428086391bf617346cb821b278e00ec48282d512050e8e0aa80151a0a13d46f883a30ba2172c6d88d971bf6506c1ae80e9043a3594a148dc5049e46323bdc5850c0611ac27146958d2a1c866fb857d0aea24ac3d983c5078237cc6fd86390ba60d846d8469b82c251d234acdf7002a3414279869525ca349234ac0151a0a17dc30181250d3612d21e7c4f50d3637ca05fcdf7002a34146fa846b09d237cc1e78df109ea2c4c05f85010a0627844f18b6113ce183c2c9877a817f37d46fb80151a0a11ac2748df3079e37c427a80151a0a37d42358df31bee13a41e78df1077216142ba841707da2d3c05f85010a062d846d8946b00ee0f146f78d4502e605a434a8ce701c20df439084368d2b0054682804101321a545b4c10523552d8600a8d051bea11ac6f98df709d20f3c6f883b907da2d3c0ab85cd1b2e03b421b87250e62130c24284ec969f37d400a8d0508d637ec5898df7002a34142be85751be618e46d884e9079e0d842e94b138cb637dc00a8d051bea11ac2748df3079e13d46f843cf8082140c2828439080e13b41d083cf27de014cab7464f8302193a34dc46b1be91a566f784bb0bee180c2c386051a4a12d424491d517f50f3e2fb860309e213b4096c1a7096902fe00a8d051bea13a42358df3025a02fc27a8df1080e33040bf8d44874718e42e58dfa817f14042818c7918f631f43098593017e4aba096c9dd0a02275c2c986130a06276495787890ea614342a289da822b101c84a40bf8f121d4c28685450cb5005600a940d017d005600a8db10436085c6cb956d1ac902fe34a80151b62053c34d8d2501fe0e8c08a80bf02590e8e00a8db10a02141c15a83ce825b03fc0258df1002a36c40a780390a06141434686930d3247941d49427075a37bc1d18485025a0bb4ad88d7c8d371a6c34980151b62053c2808507162635946a28101022a0ad40f44b138d361a4c00a8db126c2351234dc695017e1a6a387c22304ea471a34dc0390d2a37c434d80151b62053c8f2804d1afa00546d885010e1e0b946b282bb0f611c3e08886050a0617bc8b482e08d370ea41dc83ad162637ca34acd45020200546d8814f0d360ad408a86950dd2044430285ef05c2140c8b48d7d04c2376234dcd45020200546d8835b029e1a6c08a86930d1e1b4c35785d11b2e03a40dc8195032e37dc6928ce7211e098c14746c181260394055469b802a36c42808507079f0aec0f48d6486b7087c10d870e85b31abc3478f54828b08749a940159a8a051466080152422053493286c10d360d6c6e241459a8a04041e78145002a1a3ca06814d022a0ad49ea8d65174e0b6410a82190e1f365c2e78dfa879f01341e746c1820200543478185022a0ad415e93d51ac90b666a28101002a1a3ca06814d022a0ad49ea8d65057a371416c835b86b6365a16cc14d1a8a00e407486730d120b646738e3b04ce0f3e6728d7c85b300fc08886030c0a141c2828051013200cc08782d91bed051601c814519ca35f405f83cf1b2e05346ec820f009a0994935469b8a02141c12893331ac90f3e1ad85070a0208a46b280150d1e371415e8d45020206140a6811482c7140428381e4828b0ea45b4401599ca00e46be804d169e34940a28b61174e19bc00a80bf81d637c200ac0151afa2d3c692814516c200e40268ba70cde03fc0b1826301b21a6c1e683c11be637bc9ac8193017e035467340159afa2d3c692814516c200e40268ba70cde03ac6f88b4f174e34946be86c10e1e058c1e683c1079e37cc6f78dfb09124d142938015072d058e6be8b4f1a4a1a6c2fb86050bfa140c2f781631be64fbc9258def17ae4d320b1cd7d169e349434d8163182212142654c1181fe05140968bd785de37625d3c5030a0a0ea45b48b971bf60ec41d08dee972f08ccab24b698a02140c5b44b4f969e37625b4d46b284d2d3e6be8b4f04ca0d846cb4b4f9afa1b3c1b08d97041e2d3c6f880ed051d2d3e6be83611b2e083c02680390b9637ec5a7814d01d219ba5b0c20f0426365c2e68dfa96a30134109866e969f0ea491683b11627560c6f74b0787525684a1348578132494a366c2871bb60a0a327c35d1b890a2e0748d93051516ae06e80e919c1151eacb8195032e3362296c6cd0c9e14b42a388572b6236542d545478d9a098c2a38329244d14b632785470a5a2c1c2c3860505d247545cb464f8d9a151c2968b070c9e15f42c3830f23fa2c4c0f682e904fe0d7c6d54b138a8e0c3c32791fd10ae376c449c34106c5215e366857d0b0e) (ReplayFast.packedGroup 6 0x3e47098cd301d611cc2068d15071a00e41df8e07009e04c6337868f26be355a07cc0150162030405f8d3327ca4cac280850508e603e46db8cb71a0203ac2068039071a0efc6da804f0cde1a3c9af8d3c81f3005405893e508e6152406080bf1a664cac098804901f20f3c27a8cc5182e33aa098c0b1002a11cc9f2867b1c12342c07581310cde510c347935e8cf702c400a847327ca18e432d84f5281e3314206931d2816510c67f864f820250e22a4c57d0aea339cab685d281f3005405880c1017e012407c83cf998e305c67741318cde01bc34787132056342c9af8d4c81831404283820b0182087c10c81e51abd030610585030a0e370410882051b1502fe05f80e3002a02c49f2932b018204c4239937b1a2904c60bf8d5681830304098817f1a7904c605f9420818302fc00a80b1018203e42398d0a81f318e432d40c1817e0624a1040bf9a66005405893e52656140c7079419017e503c0608dbb043e03e46ff911f09524d8c69540f9843e062407180370a02141c027866f0d1e046c7aa82b503d235aa060c01501624f94a0c80bf281e34cc99584f51b6e087c0c4801501624f94071850328862d3c08080c0817f005423980b1817e4f6c1e785cb079e02fc28185070262020c07c8205016104c632781550a02141400a83cf078e0e341f680bf0a06141c2a48d7b026208141058ccb1b4219ec9f7911f1ace4fcc39a467b817e0f3c2808505002a0f1c1c6864f0bde04c4665850322d2349428382050416021c10485491af605541f6860308fa011408286b70272023c06680ad0e6619ea098c549017e02c66658e19017e35ec32781550a02141400a83cf078e0e341f686030bde11f402285030a0e00dc5a893ef223e359c6a2866f016248440568131011e024c49591ab023e07a4aca492b80a233ca2a4c64f017e14042818ddb1256014c02b835b0fae1f543e48d27198212242a48b69198524ae6ed8015079e0f1c2808505071a02fc022892b19962da66ed864f02aa14042828015079e0f1c1c683ed0c0617bc23e8503006e038c5a893ef223e359c6a2866f242202b40498d5096a3038c01b8155002a011435b808f015a48447118d85077a2d4233dc67b244924ae30185010a0e082c918950503cd1cd601b8501016219cc128867f22ea522469b47338a06013c024918b19d119ee00a85032316359a327c5010a0a00541e783c7071a0fb430185ef08fa02fc66380e30e6a19ec342864f0b9e36744958cef01c656c46c1826729ea064c0cd873292570f3c00a83c70c9e180c2f7847d0a0214141c683ed017e331c071873524221abc02880f31a9a24ac8c181431a6608cc8f6492b83260654399d2e51a55193e30185ef002a0f3c1e3847d0a0214141c683ed017e331c07187352422106401b8e1d0c9e359c8538d830e662d4239ac0ad01263532399ccc70a064d2c69982d1283637346b5825512b9193e1e780bf198e10646b38e1d1bfe013c07180370a02141400a83c7071a0fb430185ef08fa011402a873319de03cc3878d4d1b3a024c10e80ad1af219fc9e6864f2a091cce07180370a06141c098867f040a193e10582251a664d4a20cc64f00290f3e70a8e0b002a14042828575017e161420c838d07524fac0aa83cf09861cc435893db01d606fa1e7ce0b002a14042828575017e161420c838d077e0f2c1d4808b01121dec71183cf043e36fc2818507283608149184477995e506c65b43cf890a11dc9f585010a0e0f3c01b8d252836079c65b82b50c721cd223bd47727e50f3e0aa80eb27d6479439984c5079e35041ae93fc879f4fac9ff40bf802a1c8405f822f81d6382a05fc6030bde02fc23e411d9aa205f468640bf817e00541e7822f023a048a117c47705a208bc3becd5103023742117c57508ee506c00a8721079e4cac9f5857d0ba624ac11781551c2908be2be8575002a1c842e9941b1a0a08bc918930519ba1df466f422f845e4fb2495c22f0a06141c6ab8d4d1a6e055410c877d040a34e23bec03b009a488a35bc05316d111de1e780150e4215f42ba85d31fd2388c1f693fd1c161df470a411d8e42009c2be857524a6174a05fc0150e420f3c99593eb008a180c28085070a0a17bc044808700e602040a1838d2a0a11f408e93cd24e6079c71193fd1c2a35b405f8d2c879f0054281918b1c02385400a83cb079e1c849f5847715f20ebc0278155041608b41188d3b1a6e00ec9e386750326121424494131a2d11de70a83af009e055400a83cb079e1c849f58477030237445fd8d6d00762be410591e50cea1acc242892b037a064ca094477875e013c0aa801507961c8423b8af9041608b46bf8d6888ef0ebc02781550a02141400a83cb071a0fb428184370e4a1c0c39886b70ab611dc26181bb0416121424481930ce6504c01d8d1a9aff00ec9114d7d832e0df26bac20d1ae935ee07480e3196535e66b2866f242202b46654d67ab4e37fc1de8e069acb05540a38d2a9a8b013c0268d7e9a6705540a98dba9a4b00ec01b8cae9a0b012400a8503032e34140dd82630d5a1acc342918b1a4a479401d8d6906fa359a692c20b238e48c2682c19728da38ea67fc0eb2881339e01c803b19f9330670e94491c0d326e6a68d570c7234f263cc98d03c2267a60bc40d26393046119917897f70b5c9f44bd79c26107c7034ba79302)) (q (ReplayFast.packedGroup 6 0x19ca1180dd194a00343878cb10b9e334c0588cc30a4e32b40ca80c700060d9c02880d90c0a140c2f78ca701fa122466383cd230255b465b82e1195e0aec1768b5a81fb485c3a840c78006140428180431226142c657409981c60194656800d2ada0194071800d01ba32943878cb1195e000ca1185cf19a6142c0588cc30a4e14042818cbf033229e40d38cce80cb0194006885719fd01960068ddb01ba026403280b119d2000c00685cf19ee141c280822919ba142c66f852706c233bc67b85010a06338c31c8c9680cb037404c80b119d2000c00685cf19ee141c280822919ba142c01f80d90a060f340328cd91bb6337c29389152302338c1768bd480cb0f3400180dd013202c46748367001a173c67b85070a0208a466e850b007e019c06c805302ba46040468ce30446337c29380650e120dea032c1c100ce019435f86bd0df207dc0ee82f90a9d030600183731132149cac040b18a061414236409990ae003200ac3670725003607480eb0b5635ec6cc809906d23682001c015001a000c0638d7a80070054001846708de1dec1f680c1016203f205fc20b043a086405f40b1802a000c0608721016204749af869302761a1c23383c92b063804027815d00a6053401c80451c160eb46be91e519e6082caba40b1802a1c84060814d00720034001846701621a4c7058da11a5a012c70f87b31c020eb48f2821d0436388cacc8dbe8163046c060814d0072003400a800308ce14047058da11a5a012c07f81091c3e046405881b10f660ad470083ad028a479434f943d06ba36fc15d82ed1ada0b946c241458a02141c105821503ce35b209dc0c10d1e4d7c08ec0150006119c6a8411b8182053401c800d002a000c233846f0ef60fb408e87211af64f7408d841902761abc358822f19660514661413b802a000c2378467023a1c849ee800d1af603040a681be82370054001846f08ce047439093dd001a35ec060814d027608c4a3e8015000611bc23393dd001a35ec060814d0ef60fb4347822f023632dc15a82bb27d232ba118c015000611bc233811d0e424f740068d7b018205343bd83ed19a608bca3e413b823a2e5c09d422fa4221a3c9a480ac823b15f42ba800d023a174a0ddc5030a0e082c1028e188277005400184671c45047608e80c1029a00e400a800308ce0f2428085030ab6082c113918b1a8a04ec33981bb075a382a0ddc0150006119c700413b823a0054001846708de1dec1f68725027610dc1d68e00823b003407580e91b31003600680150006119c237877b07da030407ecccb01c635449af931308ed003600a800308ce11bc68680150006119c00681bb19e6354470f935f0f661a3470086851af900360a680f5002a1c84006800308ce0f2423780450c06181402880990e1e46ac07e810f02ba560c0468d451c02082c118811d28720eb41d88e128277005409d80028377005400187210277119c705411d802a031e390800308ce08ba060c015000611bc2338d0c81630054001846703163742006c0150006119c237811c8007005400183cb0a0614048e6801500065664060801501624f94280850500060f2c1c6840d28460fb423985430a06031c7048d0b198e36ec6c18d9d0072062410d804d027600341d6918b1bfd04ee4f0869513cd031e00a80b100060f2c2808505071a103423985870c0a17bc063941115f208b417080f9a3aa0d02063c01501624f9400185430a0203e434a89e1018e4ae207cc01501624f944f380f92571031e00a80b127ca1404282800307960e34206942307da140c3e989e10fa2031a07cc01501624f94280850500060f2c1c6840d28460fb428187e10fba279c063c4f51b6e331410d800d075e2d3a060d5b1000502fe280850703ca3572001c003041602fc280850703ca33949184003802a02c423980031a1650ec05f84190262005405893e51c1203ac99583cf1a99003600a80b127ca11cca1d940f0cde062490880ad001a50e2001c01501624f9407c8003017e005405893e526561064098815501820f3ca2140c18006005405893e508e6503a001c0bf002a02c49f2932b083204c4060815505ee000c1f68473098a031c21886730cea1ac4242813b194e5024ad181bb03264e8209dc13102aa0bdc218920b079e32b4ad193fe818f02c400a93e5265602fc20c85050a02000c1f68473098a15241c68089010a04c40aa931d016e009c047843500720f3c33986751a8e336c34484850912031c68b8193027510d66838cfb19ae107c6be868b0e0610d2262c01527ca33fc98e94228007005405893e501f202c400a93e5265602fc0608419000604c40aa82f70cf61ccc21884c50cde01bc908870308ee4f9421b8d48898b04c40aa82f7086201bc38184c48e6700549f28473081a3424683841f263a335a33dc0b1002a4f9499580bf083204c40aa803900de1c0c21b8548898b00549f28437198911de0bf9488886300e401d803708ee329a098cce51a89000e0aa80150a0204c42a484310e4a1a4439884c5000611cc683935f1a8d000e37e935300060e542a289028a93055400a93e51bfa013c6a483cf08e634221e7c17d0c9d04c600a93e501f3036467f94230132524a060c0150a06462c703804f002a02c49f28e1301d6055499584731a2a00e409840bf802a02c49f2932b0a02141469980c1017e) (ReplayFast.packedGroup 6 0x10c41981e10902454c40e4481867e20721e4c29f079111c68ae9127069a178221fc62d1fe910d602180450b46148a1edd143245244da1e7d48d11010f2e19d87a6847722ac0f0888e812b0f3c04a8471086a0f2c43e81e111364b6442e88c1053e0be430794b1103d08c623f844d09d1036e17c829f057d025621a847107b608ec1e7807900fe10f406d8471047602541e5861d04624b243c09127291a220496c81e1113908c6020804511fe237422695790a5d036e1e5807b008601f421f8231106a23740ec8429061a036c81b423187964b243c487870f021d4c36c9127291a208c19c9137110208c414f93d2887f218c4398425a91a468496443db847602541e584710c4210d41ed948d1046237421f94070c3a0764431442183b2501a1edc60f0f2a53a439b914907b62094474844b09890f6ea74844d098a20d211dc43508e2233c1e589070c4254e204ac0950796233c8df8906812b0f6c21a859508e213ec1e5864504c600d42408537097e130446e85ad085252343cb87930e321c742b891b722ae0fcc2108425012a47c426a817f01c60dd40278e3b08921a2434386650ce6484411d917e8a6f0f2c238848111ba14be89a9147291913163cb87950ea61cdc3078041008a4bfc31d84bb08fe18744394481879646fc41183cb08e24ac42f391bf090222740f08880890311c496487870db21e243a984350796090c98883230be60aa4194843f10c608c49e9913688e30f3c32d88bf08e210a446b447187960f3c21a865b106624b445f847111fa1134957878b0cd61e2436487190b2a1d5c30e886f03b20ce43ec91390152186a238d1bf11ad10d621a845f8862245a21ac431086910fe3108041008a183496487870f021cdc39c863b229212ec23f843f089a112c8f888e8886b0f3c45c891b25921e0489383cb291a234a1e7c3cb00f200fc021804500fe05ec14b85b50b42105421a85430ba60f3c48d845f11ee139c1f29450879f150c2d0804302f60f2c2a28471051a0f3c46a882f0b5a46f412688fb06520ccc1f294db15850f3e021817b0a861514238828d0b420a5c2da85d3084e0f2c28183cf0902078444391bd110112061e58481119a209445185ad25b2093419c886889030f2c24091bd119d120630783cb0c424a6c8de92a709ee179c411889d0c7252c496c886288e3168414b85b50ba6109c1e588dd124a16b4a4685030f2e0f3c447871d11fe07841ee88ab084a090c96d446d8b5a4eba22fc3cb11a60a348de4415925a010c0bd89170b2601e401f804500fe235c8de88fd09ce0f94a288414886b010c0bd8435051a11b446788270b5a11c422f861d10d60ce4126447189ce46f447a446d808605ec0228435051a1834310804108e218ec25d847b08da139c47b91bd11a511c630694c688db010c0bd828d0c1a01040229195280e1e1c3c08737224e4524a4688c91046112c0ec847f0c3a218a21ac62100820114483891b106a2374307948d0f2e1e543a9873725fe18ec8a48873097623c430e9240879724c4218891f0c1e20ec2da852d079623141e788e3120224d421a87e710ee4ba43c08739258a4b64457445f80f60104022807f08f64a7c2404435926210c448f860f1076225414f82f9296110c602180450847186420cc59f0a450f3e273932522d50f2e49a883b1262243496487890e32238c8f787e6879313ec90e43a383b239fa1c9c253205d0dee8e5856f25ed0db6303847e863739140bf8f3685cb054c7ae428d8b26166c41442878c1a4e9a118c88111ae0be443140db911e21cc17c892c8123024406d83a329e907de0548e7c83bb0154028858d0b020a1a0edc1dd0b4207747e4859f03ee08c47e6804d1f3e07742cf91751f2a076c73083f1104222ec128850b1f5a170c7e94231809a3e7c0ee859f22ea3e540ed8e611f920f042e485c106363eb47e98fc104a2142c41541db83b601249668eea845f139427441db809a3e7c11791691f2a012477582751f5a098c0ee8009000a016c02f804f0b424c74730825110620a3441b88210da21b3c35d921103b602acaa987890eb214bc41e422f809a3e7c0248eeb04ea3eb40ee8fc90a6a3f4c2d0859f22ea4c747ca8e6104a220ac28581f79f82079e1df831a83bb0124775804d1f3e3f246988d2f03ba03c407981e704f209ec2c794590ba5079e0248eeb03ba03cc0788083009a3e7c7e482070a6e14d42e941dd80923bac0268f9f1f9234c40ee81e680b301640058009000e001402d82bd031e552c9ca41e781a600ac014809f014245dca3783a083bb0124775804d1f3e3f24023804f1a6234bc13c827504f642247df858f07aa51641b685d3084e0f04922839f0a7207fc0ee88e50f42108c994871d09761d2c27b890e83bb3f240ee88830f3e0d1c1ce8145113d0776024804f084616b438e87970cb25234316888a828b0ac4988413b813e163a08ec3bb24d5046e0ca8147280103fe22f84710c110386a9389f6818f26744d389ab0b5a188432c87930c3219a44d292af13510266a188ce101c23662033c00306e65052032c5f70c0612d41e093ee801b019c06c800301c603740068065284632942e7870f19a632c40588cc306ce149c04c8ca9195a040c0ca80c701fe0e5c35193f681ff02c4661800306e616142448cc7079a03f62359450818f019407180991952))) (q (q (ReplayFast.packedGroup 6 0x117e334913d05424dcc2b18312834b279492e4151a02e0fc473b4127832e3ba2061c63528e1009601280c3024e231a061c02511ce205428f8910804b030c26b8477004a01dc0d28151024e1ffc1c6845f09e6120425d852f1019054623b85370b2a054426b459589ae069428fc42900a216aa0d2c4d7100606c43e241278a6e11da061c4770186049c0d2880310ce18542ca87930cd2497428f88b48b2b4bf444241a5834a049c061847708be13cc2298595229e217a2cac057079e53ac45e91f70f2619a496b87c0879f114c8a741a589ae049c061805108523c7c0d287f50c2a49743c09127291a2032093c127079e1fec3fc81e110190f3e06183cf09ae049c0288595085216ae0d28f1e879f049c06183cf1006165645087770f890f3e23b83cf0ffe14de1f28402879f135c23b853708a616520d2c05700a2014c1e7841f034a3f1a1e7c05700a2014c7e581a5834a0f3a2cad14f02a1049e26b8595024e1ffc0a8c1b10f81049e15480c30a0211dc029859902a2200c2d584f311963f4409388848b571874a2988850c3e0d4c977860d11b1054626b859500a2014c2148fcb1e3e507419f819b1d9243540c687a28187140426b847700a2054430e88e11022153c1548595118610a41eb92d910a20d540618f210cc213cc30f94528b2b11dc038801f0b4602d4a48454f915a22440f0892e82a324bc470881109ae52343ca87370dbe188423b807300ae014c03a887502a2114c2a784b50c6a2244186892706a60be417e829f05e2149c85c454f8c2212ec31f82f911210546039805700a201dc27988f3099612f40a8453789e6117a28fc3e523b9135e23b88d123d6196c31094b70f2619a432d88b725922422262c15502a618fa240c45300ae014c94b85eb096911de278845f00a2014c4018f271fa2069487a445f80ae014488641f381d2067413281f329e510fe0c2943e83e7099410781f285c318741704435a432130a218c15b027204fc255936a882b47ac276418784a6061c360412b832a04aa057c3f1015d0fbe32682a927650f3e8748f15083e43b21bbc0e308ed0c161d983bb21fd0b0e18282bfa8fe04ba13bc26904ce41aa12dcf0b1dfe099478a414f865608f415081d90c2e165c3c487870f021d4c36486d922ba44dc12d953704be55cc1618319076e086c0c1814f0c9d09be00e860123fe477a0fbc29f05f2010204aca77147a0d1c525404382fe010a03fc17f1e4a499203ec6f123f61d043c684d70ac2195203dc24304fd011600e80530f09010e01b80e3036500d601e83f107664a0200ec035112a010c03d804506660072022c01d00860ddc03d401d8086007403d91910f02457432082be808701f401a88ae803b01f404a8045003a2294021807e812b025403d801d008601140fb826f26b620a419988890c8247ec3c6891704ee01ea137c09500f6007430e826f105210d440d881f10660a341bbc3350f4d0a3632091f9225909be0fb807b06660254137864123f61e34328860d08bd09be2cf8888812b007404a8043008a01fc42541f780f6007402180450b224d6c146407f8b3e4d6a03ec51f003901ee01a893480f3163420b403f9e1a099c82e401d84de0074194807b00fa0c342188035012a01ec03c803f008601f403f88551262225441d87e712460ddc17c81d903ee23121bbc035107608e449a859b23d6240401a893511c6450ca398788857f00d404a8854803b00d4498803504de20ec01a89350672025442a807b00f20074021807d00fe080444a830d05f240cc82d81d903e2248c262892884df00d443b4259831205f4734423b847e09ba020c61725e900d601a82bf00820ddc439823b006a09643ef8e8106a2223a11dc1d90862246a020c035057e01040218329125a0f3c439861d22a608ea1e7c035056a55821e5c2a1266d0dde12c82bf047216bc01a851f111e4ad445542bf806a20d212cc095006a213a089c32f0696120201ac431079e0afc04a83cb107e205c425914303b21e243a9913725fe0ddc04a8817107e450c3c486c90e320ce43ce8599008200fc01a80430f5a02a489c8e3d04b215bc089821d07ea2124217926a87970f3c1f7882910320f2c8c88781224e474c40d43ef879e0fbc29b91430f02449c8e9888887df01ec03c807d00fe557c11c85af057e191403d807900fa01fc8c88bcf0f121d4c20a80a907de44dc3d74415a3221e0489391d30f121b2415f82390b32097c0ec885a879f0254218851f079e105440b43cf857e10c428f85990b5e0f3c41488a504720ccc21f43cf8a3e0f3c30992370a9e0cf43dd454f8c2648dc8c88781224e474c43c42bf857e207c41184310b2a0a342a7459589ce53922a7d1bd1049120611f91ce879f120440d42bf879e0afa21fc34b0ba90f3e21880950a3e0f3c20ac84b108a2104309843e879f10c42cd85af04720f3c8f58415247a152619985d4882b22748de88a2879f22e44e0889a857f0f3c04a8043008a152420a854f22860a7c17c83390f0e1e0436c8737224e0afc17e91d303b2150c849884a882b105445f43cf8a9e450c3c09127079e22fca4688b2879f450c3c09127079e10522a7c59b012a01ec03c807d00fe20fc43785af2abe09322a4c60d0c2a21ba29bc43110d913162cf84c48a3f0104021861d067e454a262c043008a147a240c61d0082) (ReplayFast.packedGroup 6 0x64c95384f701d62674a46842b0f2a0bec9694125915a0aac15686070be622cc1a183470fd625bc4f482c706520b34165896313f6166c4fc86270c1a19443c487870ea61b7c3958737024a0334019850d0a8618ec8a488b90976274c23f836b22f514363f582ab055a00cc4fc86270c0e17ec2f985210a1a11fc25d863f0c760bacab19293071e0e7424789d28a1b27bc1b9836b116a1432290c3830a4104964fc86270be606b445c8543024a01a4ab141258a8606a409286270bf60a742db853d252607b41c7888905ea274c31c848e917327ec30689e90c0e17cc31d91490976274c23e847f09d60dcc274850d02f627ba45bc3730e8a271a163c8b3068e0d0c4b787eb05560ab430386050c0217cc4fc8627058e1be44fd89630c1a166c19986510f0e1cdc14b85b50b420d8c2c782f70592091431f803309760e0423f42c791660d1c16389fa90f304f40d442c7855221e4459834713f2189c1a1896f0c0e18142fd86010be6183496487870e6e0a5c1b182f705920b1c31f863d0976150c23f806903ce22d694995629167265c4cc88b31312262c4a685378b5a1664199823d08a219542ee85370f1122ce4cc89970f6e22b415582ad05521be44a683330b3619543c09127116622bc43448b3a3522634928898a915f46f44c548ad915a22bc1a68345868a2662457c947068e24ea456c2a9127a261c1a989aa91570ccc11e859b17220c4a137c60504dd152611e8548914b457489382a7068e4e42451c7890ea6053c97f48a18ca6183432d489f8c3a52a244ec59b24ad226e11e83332569226697191d2912b07140f1488f80724d0a445c0f7078e522a444c1ad110f12a40d44885898a13da440c633133121f679c81891cdd20f67b5817d201d20ee41d883c90f326244db8347133521de1a1899890e706540cd8ef090df29bc528486d805a048a41ec83d1591217e02a8227011900d60a980348d1b1a3442f4393a7760e4c12782551d450e4e1c98e8a90d70d444a448559d7206247b44095812a0d3442a486993be26841a3898e90cf0954431c50b1059217e82082511d651a8e3518ef504a238c242ecbb3068e314a42dcbcd068e323a42bd0d30622404a42acbd3068a303a41eca8906a22a9241dc83b1079213e01e803b006e3a0a425c84b181e2f4c1a18b4c9097212c59483511741212e1a58347163121265988a1706a62c52422c34724690d261a583430692290a178c62d05e120560b9881490833e3c0cd8ef2907f439487c850b209120f655b8343151d20ee1a58347150d20de91c895c906b15842ec84d090671854197951487970cb41e5482fa07e42b415d8f60905b2c0457a882d15e220bc57f482d96062ac43168aff0c1a20b4505835325de16648f58ad090630aac0f2482f95622c0c0f08ac10c5a537c54e895b067619b4a5b8ade905b2ac458181e1158218b4416876d29be2b9c54e8adf097a184417c9375291920ae06b80d50052020c10047a787d21e9a294c60908f20dcc00144878c4a467c39b92f90a52121c31d470b83ca0b72287c60f0e161cdc287863d03a20bdc16e4829856a0be4414818d1d4e0bbc0c58e59279a390a414c18d1d1d209e96e8032904b0be4313863e904748e44a44821a2ea207c8b44233845a08cc170481f8aa252f240ec25124c9206e16e82ab0401117e197845e898b03ac31f863b098a481a40cc5690aca530a40bc9a5066627b240ad29d0e99197e3a6865d0cbe1d04985411d843a0472401c2eb025d1d36983874c8fff0f04377474d8f32197c3cc85ad0e9a2eda18ac5e7062911de0b984768d97166419e86cb22711fd62ce86c90e3202a48af47e78706047c01947df87c60dc228bc51702451f6622783708fa318549a341918c2a0642288c03b007a164c28847bb83be4dfa3bcc779235e494233ac3510ce9064601d8039065e06423d7c593232248a401d803d0a23184c28841a183420524175866528fe45b23d6c2690b911ade074811a803b007435b47a7803a324a24dc01d09351e8600e94b28f3f0074a82479d803a526a3c2c01d29d91dfe00e93b4881f0074207476d803a1db23bdc01d248d1d8e00e948088b7007422d4757803a5212157c01d055d0e7600e839c8e9700748da4701803a1c0239dc01d27551cd600e873a88ab007422a4293803a0a4a399c01d24911c9600e91248e4300748ff470f803a4482384c01d24051c0e00e91228df300748d8444f803a113a378c01d23551b0600e877e8d7f00748b74033803a00ca046c01d011919d60f886748d7b094c8c646a384a6093c715468d84a6093c742468b95762b8c19a89528d13547c1a8834b17451a1e30195030005147e17e851f0ee519ee2c9860f255e52d48e846758c5e46bc9c545f98c0617e42ff85f1299d19960a481288cc303c4a90407f81c601fa08dc1030235193e02789ea8c37190c3b146178c0e50b22f4c6472a39178630a94b08bab1854ab942958b36241207dc29501f510fe080843e802b0eac00a45cf844e52aa02cc25500b1172606e8e3a8b871414aaa45c18c3a4afa289c61d0a250b7630e82dc85c7187417141db8096076a2d5c61d24f9059e19881668b2b18ac94645378c8a4bca28fc6110bd1135e01e9370806b086c9e3401187e23e8c33f80ad000a004401a437787e20dda240c33d0672261223bc33524a9)) (q (ReplayFast.packedGroup 6 0x2cf460694d317a133ee11e954c99ef33dc0ce8195201d33de7c681991f7933a607480e31d45339e07480e31d41338e1e686ee99c3000c1db83ab1c0d337e2be85010aea141cab6919d0ba52eb62978bac99bb2fac2978bf699b707845e84cd98b0a46a2204d1fb0811335e2d38c7a906b195441a86528bd346442c985e90f1133168dc91bb0ca5330e2c9882c997f0f9c0694849908a0d444244cb38aee162420b4b1983c22c62658c9c7138626740f0898a91d346a41f580d2839b0734019484191d2395a1cbc70d072d15c62b88840994f135c762412b820604aa652c2eb0ff1326680c819921dd039e4a18947127a078449d401181ce0042172c14d05c9325e323948e908b0d0c422412b828e04aa5b4c09f16d11b362be86cc91ef086c47b451b8b3a146a3abc02d0ead324e01d9548823b03b408e479d8c6a1e723b1c61d0ec5116e325845a8f0b18743c24c179e9e09447274bd79bd206646aa4b4f969e343a5ead46901692f3e98288fa94f3013c53c4ba392be253c0f0894c91f706a424c81ac843323ec10c4b9784ce3a4a5c8d4c108b52da613c91708d131a245b48c1b06862f7a5b4c68916a52d865b087ea83cb02d404181e496b74ce457f4b518ae615ec13f4b4f82fa354a594d0dd0302408258acb15165206047a04b2983162c567b3817d200d2c0e0a981471f652c06810817d1ef12bfe769817f20412bd66e981811aa528967b38f5f056e3d32495c7010682091c4954185830a2bd2509ca3113fe28bc512889d14252bd67bd88732186437c15c897295e3368c6d080fe830b3dec0c290de95cf4aac1914adfa8f213a20c2c1852045234e07488d2942f285c0bf817d1c852aee56f8abb1e792b7e55d817f1c9107ae16981ea912b22542c741c98392080247ec2ed05de41e2439d0df20460c4487b427782fe3b22136d3c30351049e47e8873024d096e13b825b04da4272568d017032a3f2a564c68305c101e62bd80789383270475b817f200d27060c089c0958324b40684a7980963f1a4f5c9eb15823d1212cca7904b205fc7204ac1831239ea55dc17d031239ca558c5750b0a104a54ec5750b0a106a286c6f90a1a1f62413d3672736209a418c83105b51b362c386cc84db09b482a46f18c0a180c37848c18096230247fc2ab05c123f64398f8c843323f447f902904324212547d23f1e8205fc7264a8797ae33da53cc2591e65285e73581891e69282e045935693d705f40bf8e5093cb568c653817d195927060c68e76934b27dc4d3832f130109de13b825a933f3d8c0be900292b7256c80b492382fa248a4adc17d1ee124d627d84fd193124c613e828300aa163412082450fb124b6014809f27b124ae158803292533ebc85682ef20b52496584832f15891f663ec8032924723248c4935e923f248c48f8f6305764102491c91f05720adc7a5491fa06e3d6c15e90ae9183013c460491b923606640ca8fa492373fac0ce8f7e922f013c0258fc2922b082c10388ac91fb23fc47e48dd81d22372489c039007600dc71e490d800632cc6c88da910ce3572484c22b06190f0e1e1922a860b0eb418246878bde1a1a483c907216a3ee41769068920f241c7d882e91f39241e17582ef20bd241617582ef20c5240e2bd953c8de3043c37848f1809623c247ac04b11e9235607488d4920306540ce901091af053446b48ff843a085410d88fb207923f647b88fb84164f0445648f7842e087c81848f5809e01347cd48f1809a012477148e99f4e0fc47d548e789ea42a2472c039283d238e10f88ba85cb0554172463b9f160674806419b8c76066c0cf819d1dbd237607180eb1d39236607180eb01ba38da46bc153028e3caa077c05101de023246ac0dd01d63c22469c0e301ba38ba468c2ab055a1c041ce8370919f0144065808c889f071422743bf80ae0efc04648cd804e04f2464c14d0371231e01c821d01d205346b148c5a22a13d488c48c384a220b2460c0491dcd22fe1288862917b141c2ba8605211a0b82371c677265901ae01e83070dc61b9c353806b23c922ee1de94349173484400280aa8ea309941348ed68df712a40a041a18206068234bc7510c96384427a8e1b1c4213a423383ed1bf20ecc45c8e0506ce0de437d869726be355245cc06d1c2203ac6aa8d31029a05f49af819529291d467088d1309ea386c2358e2082131d4498f8108916b057426546ff8c9613ba1bec5750b0a105a00ac41f06fa1bfc00a48b39166420c10a90389167085c10d902c915b2224456821d041e4192456c88920a2084c84248898422087c10d90588f7b0ae415e9034818b06e490d80c48f531ea43de83330fc117e625185f881c303844d4486982a655da35cc2750d33088c1004013842e0bac9b786e10dc61a6435c801302511efe25e92c68ed30ac430b431b863606343b447b98c6a12d218dce6d0635066e7c2819b1ddd18ee0cc8197032a3b922b8c197032a3baa290cef71e0e094471a401187660042215c2a913520aa40928987135618b4215450d870200ca215c94f0b364bc44d3436b8b3608e432183dd0b620dac2b8873f0f1247042ec92e886d7178c2eb93a8858f04d40b24125855204944d38125055226ac4a789a9058e21a42cd82fba37a2672163c125055222b44c389ab1352268c163899f0f7e13ac3a542c78c1a12f431687b90f7a) (ReplayFast.packedGroup 6 0x235c6b3828f0d8a1ad635a81bc9adb47ac14292050cb610fc25d85d30a86336c30693a3262910fe310843e99bb16d44254cc3835651e40ae8abc98f30fe46864c1189da2c02606c4ed18112ffe0b08d0509952f9e36986f6912b167ca5e84190b7222523e1c7c318fd2eaea6f817884ef09dc80b476b82ba1daa5c8c5fb26d92ca66888189199d21f643e817f02fa391a588c6030bee2c4242ac855031a062c72740b7a4be02dc04e9478962318146054abda932199235ec6bd210d2a4e63f8173181d104605d841117a926c630e94ce86fb000c1b9837c934b0924051473b8e76138a294c5ef0c0a180c294491f8456078a480c6052ada0b8a461c4f5123d222e56284bd1579033e8f080ce8d7b431481f88c31d61156610d86bc8aaf15642ab808c8d0b066487941a3812e068c06f46658af216042e9463b880e1a5c200419f833e066478b419fa022067c779421d843a24047c745c98af6160c2e944df8c96136c975858e85730ae40cc81951f710ae6805819d1f1108760cc81951f7d038e1758664818f3eec31d40938126031c2768e1e818f47cc049c0e30126031c8f08b2913d226444a4835121e905e610e888b0571038e063809316521a4a049c0c701261c0c276409385be401c86c81550b924c144e08eb701c6024c0df86ad0d4a13b480384cd09be064c0d3817902063eda2e4c2df21b205548038f11032e03740de86ad0d0a1724131884b219126363d489c0927b336c32d48e3aaa22752445c21d06760cf454d42df85be1f2e3e5833d066a2afa3e5cafb066230323e3d53318651f0e0f08bc28d6f2f9c61a81e117551a4e697865a85bf279c16f89588d03171c1b14095812a303c5258353174110fe3128c6a857325ec19c8958843b2bec4f383371725061e5258a7714ea282444e8a1c820303dc49e9094818f238c6b685d111c635b486e80c70202064c59490ab2042445c074815503721abc3599211030e3b4c44585cb2212446c01e83b5043a47943e387e90fc21f2c6b587c28203238c35b93a11652504c86e90ab20423de486080e9020210fc15c8693292e1a040cb81871e4e4ce4769496d824a45ca439c8731e451ade35b88e306c243d40d58b2919ee3f4486082eb127525a64b48e0c927b4aac9a746b791c6437487a81ab165233dc85590211fa2251c18886b7127a0d448f08948823703ac08d496989ea385a471c0c709d921ce27a8f1e8f5311348f594ae87b30f6405a467da30619f493247a7a11606a23d2c353069a261a31ecc79139d0d3e4a4952d069d183e315862d1319182e4fd848112c515767558e5d05da3a520abc15711c50d3e4a3834f1331031e38180c684af090c12b453ba9ae494a28ed3511af1145e2cd8cc285ab163ca34953e830b08940e440c7889a453c06341518c1e25a20a7c33d152503ee1998ba2818f1134325851709be521c2bc858101f60a5c1b085cd211606a4063861924c211f41c481590e11031ea438581089a52bc0a88d7b1382031c30e87a7252e4df41b981d105aa205c41640c78f524f340c2945f134a11ec23e93550a8a4abc94780c70a7625fc0a7895c82a352bc66e40fb81f64e74a4385810af2174c2a1844d295e0d8c17b8cdd1af627040a886370f4d05468fe89a50c1a188431e89690eea157494840fba90e16042bc85d307d2163422684df295e364c94b847b0c1618740a880fb04fe0d8c60881ed05ee154c6bd89c11b5247f406389b1062213d480e4151a90e15e42c083e91b264a5c30e85d30a861134a57851d1af627046d4945f018e0c4434a81511621147630e8d7b1b5225b48fe834b17fd145e2e88427089a52bc32594870af216342c085170b962e441b1827f0dde1ffc17b81ed078e498494b85eb0c164a4c4e080c71362558c4394517889a137ca4383eb0f4a15e46d58619252e11f41e3843d0106145c3d387e70c6e077c95945178a2e172c28e4daba90e0fac6c783e927c64a5c23d861d279a06a266ec9c113992ffe5ff8c19097a33726a3cbeb2a6230da4e6c9a91a8e27da4d8cdab136246543c0878b224e19ac8fb84f713e212f44e64dab93da27dc93f89f29b5343c427a90ec9b2f18349814b11865e0ccc54a49698c4225a431e496d92da2c445974c1d983a2a026c9d38d27c6174a5f0c737104a2f826c3c62b0c5a2eea455d13d0cd222aa6bfc599049935f613e824a9af7436427a90d49af310ec21c808c8f4b02243d24d6da22613d488b44df889a13cc26f4d6ba37249a266dccdb1819044e2cc81129a1b16ec6864d6784b2086c50b4c1daa4a293a5aacb55242630726b1c0f307f254440694d5795fa303c63f8c9517a608f42cd81730c1a0a9caa64d4982fe3332604cd0f08d62bfa5e5cc8b181207845e54d47aa4e27ea66dccdb192935166068c0f15862e8433d8c089a7330d40548afc9a6f18d4aa14d3183c228f2697c9e91a4f26440f089a29a37346c5cb4d25843a08541079026972f2e5c13282691c592e5e5cb8e329a371d440c18d179a2e09941348eec9a2f3bbc1338fde8ea31d447a882671db1343e6878f4302fe393a687c18902fa39e2481cbd105f22e4a20dc5a10b1a0924481841b087602d2686c5c50b1d342e0f3939d231533ee2cd8cfa9a13303455f94bb17e1341e64a8b9515fa2f4c306914324f62092682c3d1079a174a67fcafb192a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f4586816f23d630ea0b7c4290e2a47ba0b5c0ed0c86185419d84090c5649a495392d70f0e1e0436c8737224e457492891f70cb219742b585af088a144425e91490c7e209427b82ff060206dc1dd8b9f0542064418c842302d605bc0be87d1110601bc33787290cc6075c2a6451197ea54545da44458c2a4b5c3c387370f121d4c0c9830f088a12f48a4863f104a13dc17f830106ae06dc1dd86f50e22153428888830ce511166248b3b10b205142228ae1048e10fc61086cb03b24fe42cf8c54881303b4204861525ae1e1c3c087370e72527c49e8c85097a20945e4493da5ae1e1c39b87890e32185449e84bd104a48848f58bae927b2c2c8f591ef1871102630a92d70f0e1cdc62e84bd104a2ee21c3c34b08120e1a487c42926c9242e3088824910b19142d78239238905c63a387731109053e19a814e82db05b40b8945c8ed716bc22843cb968e0f2c60246518ed619422d1c32d0b462d9a196c337065a0cec56347658eca120419d8aa29207350c6e7817f09ea32f42038dca91434f3454745c38b86196244ac0b929ce02ea43ccff102fe3a823e5c181031a39a23e3ce9902fe3f9a2e1c62b0b85147e5bd851f176d1dbe11c83dd0c8e1dbc2ef85e3225e4a523b7c3dd0c8e47048ac873f0bba44aa3b3caa30ece2e6a3b5c33b067a2a623b3c60d2385190659b8adb0c8252fc6214765973a0cdc586474f96f60cdc57146c7817202ec98286b5804e020443c465197060cdc5754641988a0cf456d46338b6e0a0a2f0cad503c22a9a2e1c6210c5a2ef22d8d20f16a9168e1968331154116460ad936c8ae72ec462145298b26093227fc4ff2919146e310931a89ff1e4c334931489f730a40f08ba8890f0d1c316848689a754d462d4487854e0cd423bc8a523362d2214ed15d0e720a7418bc173062b0c5418b438b8b460e2a221c6510f021ce40b984d509a615bc2f3954c884713fc221876e853b2d143208bc284bb496c4f040ed84ba537c07689e712f609745d589590b3627a44e586150c5611b44de425d8d2603b607694df04ba325457e859b053a31ac5ca91eb18fe4a0c3c08739293e314a14ec25d192a2bf461a8c6b01da0a7463f94e1067a1854904429d992a2bf419e8d39186a166432194df18a62e541eb95530f121e1c38c86c90db20fdc1b982470a5a196c14e8b4d028a10fc5e993f903ee167c645429d87ae08e42d886c72272322c0e88422851b090c2da829722c21e8212ec0ed29be09720eecd95028a54449b381dd0df10976076829d02f2097435a8c6884bb03b414e828d04ba16840bc84771b2a090c0a285b504ae0a5c2e1951122c209bc13f80cd00660f54a3193830cb6121c63e8bf318a1121e2cd955119ae093223bc0ed053a121c146438b871611da243c179090e1e049908b4b18fa16bc94283dd18a1121e31591270cb216bc5a2844125410a3657d8aef15ca0a3454d425d81da0a74274848704ba090c2da8257052e09fc98284ed28c642ac7698251209d0976076829d04ba31a45bf8c27167e18540d28bba84bb121c0bc825d0b5e2d145878b4b227e2cd2243cafb15de2b9454d913f159d0976315865904ba1e4c63e866926410a765d5829d18d22dfc5728c3d0b3618542d68d87275d0a768f5829c888b36541219512853b18ac1238bab0c9a11146ca8243028a16d4988843f0b1e0a742c8859f090e196c27d85ad24a209343ca8b931206322436c804089f731445bb8bb3189a0be42f0448795f62b742b9846c888b53643cb87930cd2111438c86450cb64c546288c3316960f5ca97859d01520fdc64483730b3e11de30c93bc888b2bec96b8a9a887f0fac1f481dd00650a3630a926884bf06bc3bf425d8eca1f1a0eac5f70a5103b63e580ed181e342432d40ed927a1dac5e982a718d60cd4324843f0cb61834146829701da322c30c88a10f121e1c3c087190d921b6439b915d03aa2e546ab8afd0ece08f461a83130a36121c42d41d585f20bf42ea854303a201a2076c60d0c660a9c19a864909f6164c8c887890f0e1e0438c86c90ede45742218445088231fc8f58c5304c6243c4858c3507ae2bf469c823d04ba097c1fa874f042a0754076816f27be0a3a146c60d17a60cd45a6884b047e0a3423b86b718fe22543b38c8a890f314c2d486190b3e16d43c487870eb2121c317854303da496ca5e85d304fa0e24a7f489589f647ac629865718691dae6c383350cb607843068bb30b5a4ebc2cd8aae8d6b30f46628c608c27150c44c45738c2a184c5c743ff817602d4080840107fe168404e8412887f10fc32d89e7139627a42b988e323d626f44d785ad1afd15ce32d8bab1a5d11a62d98636887f10fc606930509da06b221fc285087e47ac05d831b08d6270221fc35f19860a148f59205157a0ca4325865b087e54ec50584bb0326216419f80bb0efe091c46e8a8f04b2136c1ae846908ce22546b3876b0ae615ec2c885bf23aa341c2fd8c8d04c6095c14781a70d8a235c35a4c8d84025364a50853d0f2e09343a98c8c8ed72164325865b087e0a1425d93f919ba34142c784cb04921daa66ec5b31a0e53643cb87930ea619a498a8c8d97262bec64494611919330e8f58285017647ac1429205157a0ca41ae8cc2957b05842358abd290d330e8f58285240a330c46e819304b221f466e8d6d0af6212c1319201034e) (ReplayFast.packedGroup 6 0x7ae0af955a8037051401d93cd035613ac27481a9025a11d42358473297a1c3421c843b07f2019400d83410c9a358c04f8d0c80374f340a28065035206aca71836307ea49cc0af917903d6053c013810700361afc105884f085a10fc6c784a1070a098c47a80e902aa49aa1c5c84f11a623c433986d11d360a4414786a304ce3a440bf8fdc870b0ef41da90d084bf3a740bf8fec839313d47f7817f1d3d05c60b890da831713d40c08d4e825b1b2401dc145007613ac12f812d06820c6a096c03b0316051201dc03b0b9613a41c2812d09d200ec2e581c9070b096418d88dd06ba285c1a0821b10fa064c1878247051a4a1c2b082650aca2f9c14741c9828a062c01d85b9028a13a42258067081a4ec42f585ed0c3210040a285b9260a4aac04280830ab606b40d484a9026e24c40e48540858f09942b0403b828a00ec163831b13ca0d741a094e30eda091c274838b03d2119c264828d091e1c32163c03b025b2f3c0a2403b828a00ec18d89e506ba0d04a7182c70eda091c274838b03d2112c2d0828d091e199438685c90ba60e141c080f90b660e842fd892b025a2692247c2470c9a538c2dd83f91a1a35e412482351ac647240d481370f3900ee0a2803b03174e5c3b8403b828a13a422585a1080e4ec42e4950f0be603e40c58325029e123c26284f51095000601c803b00023d1c7a480df1da91ca602482688e2b083c10d90608e2313d41d983ad21f91c362d08665082d16c63a487470cd2449c329920d0b622d548e98b2e84d309a493546f5807200dc0008e471c4e037c72046d786be06ac9e6831a8d97494c1b1445788ae0ac408745f18bd617c4259412d825a12ba161c2eb05851b269e6930503511b1e807817f1d7d198e80e817f1d9d147e4ad84f51eea05f480e425b84fa096c5a58b39168a33145a644d38a3e134c88883b722011946027804906023c6c77b8f1912323c72324ce6303123cba057c04d009600147c88e551f3a02bc7cc4641873a08222e1c6b30b471b4c14745738ae6392c0bf8f3e8ae706240be8e748acb099417483568ac3158471f817f1e6115860c4817d1ccd062e0c5899e8a3f0ee428f455d8412081c014808301a50cb698281ac829f168c196814e885b10b4802454d997e105a297c6392199147e1d983bb220d0ebe1d783b521f514469a08ef689a70ed41de9102898b40040be8f60891f529c802447d8cb62e545ac81e116c511162ae817f201a3f841778f8a887f350c0bf8cbc885f0524401442d82fe3ad2211ceb302fe400a15bc7bd1e920adc7ac44098302063473942ff85fe42c21fec0b106f9062e0c0818b1e790fd68f0955d06450f2e9e68b148603013c0248f0e85ff3d9415d904285cf11f41fe847e850f08f4324944e83af12f4412417189ea435a0b5d149050e1dd42b08af2828b05140b58b75170a2e0c32884ff170105ae0a2816b16f605c45ce92510f2646dca4f91eb171505c60a2816b173a03b45bd8b7124a21e643359135097a2e620b5c14501da05ac0b881d71ad649443ca87930e6e19a495791eb17122e1c30693852291075e076814502d605c43b387810e72527c8f58b8c82e30fb45be886110ca18ac5bc860d097a4a9c27b84c50eea4a943b9416b81da05140b881d724a21e5c3c987190cd205ac5b7860d23862a520ebcb731736064630694d082e3190c5be886110ca2dac5bc862b0b324b2430684bd1b2e1e1c3c092a709ee1cac39b9127085e10b40da91490c7e47dc10f94550cce0b9c175870d08460e54247416b8b32455c0c6930c828b05ac0a28c7718e62efc0768c4502e231dc639948d0f2e19144798aeb23d631941ee824707161e84637952f168505c663b8c73291a1e5c38c8c2b23de2baa0a2c16b028a05c496b8781224e0bfc2b98bee82e34b5c3c087391802311c9628c6723d603b496b8c470f121c640b88c2c828b03b496b8781224e06440eb814505ff16b42e14145a3ee232c6218c4110b2188432c85af0b422cdc9fc8243028a0a5c9b486f883af03b40c892d70f02449c3c4871903ae523461491ef15d1075e076819125ae1e0489391f70f121b2438c833b1886307c62086210b32196456d86410ad615a4054829722720fd40ec8427273a30fa0c8cc4725ae31d43c387370322150c17e8bc08323064461692d718ea1e1c36c833b24b631c45e081f715d9064696b87890e3205c68f78aec82d703b40c8816b02e2134c92887950f261cdc8db949f03ae0bfc30884bd2292150c2d080ed24a21e4c8db949f0f3219ac31584f7084e543c8f583ca83af49443cb8719060212f42978d4682e303b40c8816b02e249443c991b7293e075c17f861124a21e5439b84bd104a1e4c8db949f23d62f1a0ebd2510f2a1cdc3cb871903ae0c0661b91ef16110bfe8f58c8283af184425e8825175905c6076862b18b6237c46d8611097a075c2a182ff07da47ac6258441254205c217fcc230d8e0c0412382fe86032b8c3a7859f0602541c9308c5903a20dcc8fb87f50f2d0c062cf8619103e541c947946329f50bfe57180a918ae07a40ec8e891d0e3994235817d1c79075e30888590c5619148a487750ee61b5c89391f70cb231642b28b3d052e090c0a29369176e147c14f82f90882312c21f874f15c64fe4020932e832305ac65180ed18be12f43088191190e527c5f0873c8323)) (q (ReplayFast.packedGroup 6 0x18c037864d00361a8c1c780250172027439d84f0871f13c41e784f2863b34f40bf8cb680df01bc30280630b0e4752174c4f51d7605fc80542afa01a05fc75e421984320bac1748e5502fe3df210cc43b05da3a4c0bf8fde840f1f2c74d41eb8fa23fea0ceca3f097a28e2037c06f00c647849b3801b063627049e6846b033a112c278881f09b6269410c820703360c849cd86270bf647ac9398143096a05e43b281eb071e16b432c87970e3a157c51a8a271052295a10cc64d0b661e7431a82b108e9067600d84f282870f2c2f5411d8b3e4ef2063c5ed1d4901be00d80630c9a0c3c1af835d023a4f3427884f3090a0c7413185b504860abca89827f23aa11ac26d94630be617ec9fc8d0d08e649bc2df88dd109e050c2698219088a031c754819d06ae01bc93587132b0e42021abc801100e10a43fe419d833a06647c040c7888a006c06384a723ca49ac37b835705d63dfc0bf8e56894f1fdc3f982f91015031e063891b051e1b4439881b10985111621d804b23ca49ac34f812b1fd510ee72d817f1f090c76031811d279a006c27984f108a6091c1ae835f0652193440f819b100611ac26d89a50c4e14242f588630ece10ec25a8475063a0ac468686411d5213d4222443b88ae4f340cd88d3003618d42538207118211140da84bf09ea3aa42e588ad0aca10ec82888fd1f41159601b85650fdd10ee134843b24d5189e43986270c5a2a0a439ca3f0c42290a431c5090bd60be45188a2909fe28ba401c4e31d5a16341f583e923aa24ac3638ca50e791b5e747817f1fb517ae50a8a4314821dac5004457aaae3fda08ec063048e0d741af801b06522a3c43e8259142e13c427984db023a12a421785b5048609fc9fc91d50b7e0ac49c78139010e44a2217c2c71a6e08242b0411d80c6006c54784f109e6136c26c835d142e0d7c12c887d048e0ca432688d708ae1b5c13185b50486544413f93f923aa3434a3185bf0be62aec48989eb023a013c025842f092a17aa36bc2c70ac220ac10489a50dad0b1e13282e9162e2c6c58f84ff163902be12c8a8f1416119c10082c7015d1fd668288b48ecf29d453b84ff14b9142650f8a83141a1dac540447588ea14223a7c20f10051426226860883d71d3c19d833d152d065619d833d13fd053e06f88728227218c0ca4015a1c6439c80680151e25018e3b38063111a07ac9e6801b11261fd4216864b0ba20a5c2de85c7029e350421185090336284c8f584f514ea292c50e8a55022629da449c46b131922363b3806303d60c6c3258fe90b42509429d41eb86be018e0f588930ece10748f580ba8003018c00048658112022c1864861944227f451194b9143d1d4608a83fb08051af668b817d0ea111761b9800308ba0a120f5c893003621841ae89c108d610b4239876709b611d49398027005a47ac0af864b061a07ac0a7891f01160894a5e86bd1a820254432886d89ea108a432c6ef1afa3432431c19d03323e0a0cacfb5032a4002430c35d0635216641286391d9a05fc80d48259d8e05fc80a481f81ae539c06a480f87560ed46ff48098f7213ca15dc2bb1925200e10a9024892f351c61d445d892e1172288c291231a1b4435d80088603134c38885b9075e38245ea4009809e012400483010a223b6a057c84f11ba0a3c93586cf242202ba3d7c8090f5e203a3fad1eb112910b6216818d030239d23e8c17f1d551ef66a6817f198d1e865018a1114020784506440180ce100201ac3b909ea201c01a4771849610023b3c01b09e1126e24d84b283e70bbc0f943f98c4e0fe23a4c24324011b5e2d9879c87970f2c4948fb505da419a36ace7103123cea103c2070412021c43646a18d4241fa364d09921363fac7828015212d1a8683e8fe71e02005483d45f1905a2abc57e8afb0cf62bda052c447014a094406f8ee0888f38a40d18e52828b212c0a2442f9e5a05f47c3429d82fe3ca20a2c65b087e1e04893829d261e303a096cd4f02fe332200dc01b025a06b498286d6825b0514096801b06be27021e5c92905d60ba47cb4145828a13ac274801b05360a5c1af812d0b8e174418d93cd08e615340d4412d825a006c1af8297259a0f2c0d4412d828a13ac00d85c70b7a13a4206844b052e4b3492988fb03524f34096412f831a0604729401b80360514a56812e86b3112c25885f10966540423c42c3899205920e9c639058505b62ab925a825f04bc00d81ab035a4c14450412f8d920c3c0a2801b090a064c3a48a8f13824f341ae8ead10f2086c4e08329151e044467386c70e7a10bc02582eb02920b0c09786a10d8a1ba436a828f06060d642d786110c4219643ca87930db246dc33481d326422f1c4468bb7279e4704223816c8e931b2442c82470c9a051400d93050352095c9e684a91a6e0824351825b962a0ca447d851f04b51d1e95592008d931b2400d834116291b26364801b06822702217c8790436339c36382910da21a74217873d9cbe05fc7c646a38b7604022f6c181031a39aa2f5cd0b08fd15965cb8e98839b014c25184ab09521f7c0e68608891f438482390cf0726218a21fc65b262a336a1fcc62317b504ee1fc813b1b1d10ee1328ef887eb4c1413e412d80ce11fc2f6946880773e9c26b8fa88037051401d8473279a04b4a7181ab09d613a42d0801b0b96105c03c83e307ce07ac1b1892b01f1) (ReplayFast.packedGroup 6 0xaac1dd8639015e15ca052c0a5021f192c27840a580020cfc547887d00120ca430e82b506ba0d7c50b8259043613c426d80a51a1a237455d810f04c616d413f9513051e163c36886c50b3e16fc372917513d6244c17085fb012a0624a2b83c283130eec50b821b11ae19c40d88356821f096450b887d058e20ac2b040a580022a3c1af8009240209641ae8a1710fa0ca426c80a5057e12ac27940a580020d7c4698009240209641ae8a1710fa0ad40cd8189014a346c2fd8ac882031a0c47f92868013000430e858b021e002498281c5059a04042318609038206a2080c001038a0b3400492ab0102160c2c5857b29060404982810f0b1a104c23281a9020a12ac09e41c58012043c00081c50b06162c2bd9483081a4aac0409305190251a419f861d06ba06a40fa82ad039a07920fac5830b1615eca41840d260a187414282e083cb18745c841c58b1615ec2c18009190204042c6948308264aaca3480010b920d7413991db05c2071428c81e480130d7c00441c189564f0a0abc15328a9027e10f8211042e409a004c305021e16342c1858b0af6000419f861d00120b4416682d708c611ac30494e302ae13ac25084ab09d2047c23981a906e201e404f8033048204ea0abc001056a03b413681a716d218dc292815708ae1f1c3a780e90dae099414786d10d864cb40fa82ef03823e4a0abc52516d2027c2c1857b02a608640ab824b0a62174c4448d8f0606098c370867703f23f640bf8e8c849714fc2e581c98392097a0abcb690432054c04f858302ae098c069824b010a00c41cf8473109e08640a9853f11ea172c46e806304c20acc1328711075e41c2157c3b9075d018e17482ae80130004087830504b2002427584e906ba21f4a71833f0652187450b806305560ab41658245125614341c0849524810b2e43e824b085e027c4434063942e112c2c5861d05c2128498081c5085e12ac122806280130d7408780ed00020cfc12c82b5142e0b5415582cb0012069c04f8b6911ae092c10c826302af06dc21d40099226096450b821b01da21f42c1857b11a606a43fa857305ca055c131827d051e1b4436286e50d76193c1838639097e27ac3948671267a148400442d584b2285c10d94e300020ad417083cb034e027c5b488d705aa54fc10c856104c618dc18185250dc61b821e5c00105c2071412c8a17043603b443e94e30326160c2bd82b511a606a437a87f50ae6055c131824504fa0a3c16a86d10dca0f2a0abc4f51576172c4f581570c7222a4426834b12650c161af8001151e0b34168810f0b160cfc30e82b510f20c142228ce7088e113e2559300888f1b1c75681a90e7a2da448281a104c209947f14445a78603b42c685830af606a404f844504ef09dc27a8662888b06a4a718d8f08b613b2182c58b0922160c2bd8bfe84c3054c21d410f8b06162c2bd80010c3a043c64081012556520c13082cd05ae4b941c78463081a11ac3048523010602142e4855b0a62202216ac58b0c3a0b84227860884c3098408780010b06162c2bd9483081a4aac0388083010a04049828c8128d2163419f861d06ba172414282e10a46181c155892b0ab6092c1b8853504f90a162c685830b1615ec16a882104f90986130810e84e701c422e8381125509862bd85830b160e3ca414189942e086c1828188821f16342c1858b0af6000430e810f04c20b3416b828504e6027c27884f301a24bb4042808301e617242ad847326b50a16000861d0b16043c13082cd08c6182430f92e505a20cfc194819b06be111413e85eb04320a1422b44458b0615ec27986352392532493a84f12a1e022c04184e7087910ee10d828f230e0c0a1e7c5eb050b21244228a5084c3000419f82b510fa0d741af8a1704b2086c142809f16d2158413280d9051e1b44372815304c10cde24c87f481b3036406842858002043c1af825906ba285c10d887d0b160ad4469828504c60904122827d051e015436886e503120f2c19b84d908aa13ba1e5c259142e086c2c1857b00020ad425585cf0fea27ac1e1c57305ca18e41834337856a0964372818911a6285c10d833f0c3a227c4d8945712260254254857305ca193c18386d5097e068c29085108313285c10d88d722da0bac223817f03123ca2142c4f100020cfc087835f04b20d7450b887d0b160ca426c8285057e17ec25582e12a7e009c0a043058b461b9a15fc61d0c1226c415584a9085d0a1608784d900020d7c12c835d142e21f42c583290c3a066c05285fb05c2071427984a1085d029610d833f0652227c313883b0bd60bac052410f80020ad454782d125ca3ab408784ef090a1cf4581835f19ee1b1c43c82eb057e45b2087c58d290d018e087850c8003018c00086050b0e0c94000806f8b0e181407c4001800201bc0318ae707964f2a0f1c337145d00962dc85bf28d1000600d90770652009403780630c9a006c99c84e91fd2136c1ae82470e92225405d80b9212a021404180810056009c12481e301f2080425b85f30336189c000948309e616942dc85b3090a0e84431886100d20e3435e86a0800301bc84a8063048e006c99c87490176020c05c8201004a13a426d8081004e12dc0cd86270bd6241c44a81e30002235c478802b01b2021426c859f0b7e0e34456847f050a0f0c242830510c61a8435e926a879702cc20e86ca804b))) (q (q (ReplayFast.packedGroup 6 0x13b41ae8003007a0dcc2be85850a0e0ad42e58ce1007606a4a71930501e606d420a811f087a1f64045892d27da245418e821928a900ee00183730afa22f40458083087a0f644f2403584fa015430e86350c6607fc12284550f721824156839c80271a0c47f820080130ca4000833f0012027416882d7006a00ec2bf864b002611ac1af9077007e069c1418063022a051406b80d909ea36e410d8d9a81b3367c10d8dbc81af035c27a8d9b1bbe352c0d18cec81af367c6a78de3034633c2031c1a729c6192c0bd84730002048423582b511a632cc42785cb1af213b410584a9028a04b432881b501ae22ec03140d799aa05fc6ac403fa9c6064c000835f05ae192c0bd8473024211ac2ff85f507da0b4419f8329056a06a49828cb3109e109c2e584391af213b41058235090a12d40f6803f03fa0e841b2812d02aa035c0db810100c603640bf8cb5034232aa06ccd1903a6356206bc64b0cb6052428a86391b6500fe3258145036e06d40808689025a00fc031ccb902fe34fa01fc1190c720bac69a40138c9617fc2c4857f0aee000416b82d1067e0ca430e82b506be0e3c00981a7050600fc031841308de25a40a24063880a036423c403f9a92354a009c35f002500ee01a8001013a0b5c16682d100120cfc194861d06be00fc2318609007612ac99d403b80021874231860918f241dca7185a108d60fb415a81a9260a035c27584a10f72047c239817b082e1c3437c8543039e07b42ae853304c60ea40a48063038a053c46e884f02a6072417581570076086c27a825e807749ac01d41579cba05fc7c541498cb610fc66d8d450be218343c4859b08861d6463f871f18f5035e276846922d500fe1af80350002027416b82cd05a200fc00080d723d6052206bc001056a004e0d49305002500fe1c780358002027416b82d106be00d432584e91aa6368c4598de7034605fc67a931d199900d61af8001013a0b5c16682d100120cfc194861d01ae118c274846b09b618240908473006a13ac076803f260a02940d4403f89d64f0c01f40498092213c0ab4049809a012477d84f51df900fe68681c51a1a00fc42782b502a6018c31b85b30b1e16fc0b7853916a20864344920d03921834026804b10f6210c43f88831a3a195a0b7c8f702a6213c46e814f28aa19c417586e9060e21640e6926b231a0d0c1a884f517f205bc5f641c991ba0acc0e4414f809e012c48b84f51f8900fe1d484d3031214c41d240358002187430484191a1a187c08892e5029e4c1405d80b92402066c46a8083005200943d784d3030e00d4279848525da12843508203122a23040e081b5007e49aa01ac61d0832066c3d786090c3e4804279848525da128410181c10bd6241c00a80350d91053e000861d0832343415a84f325da12840b3814f038b3aa427a81ea829f34340c4884f11ba054c03181b1038a053c0e441cd908200ea0a7c21b029d07161ab8916838348040cd83ce83131c441d78824829f5154935834906a22942009c8791d5a1b1c67b80130e79035e1af8001013a0b5c16682d10c3a035c45984f10326062498286a3017602e406c80850056023c0128069071a4a2c07690a3029e36a20c4c19300020ad443c8ead0d8e004c39e8149889e13b206cc8fb09d9004e0a481a11cee3f54128801281af02743d480d709d64f0c04e87a901ae13ac076800105a23ab41af887904360b5c0d4948707d603640a9827710f21ffc3778d8f07520f1c131884f19ce29e493540d98b0215e45ff40d7813a4b94000835f059a0b44004833f0652187415a88791d5a100c26e83eb09e61824248861f02a607040c480d701b2098c21d81c51b520bac39e41c5812a1b1a0e0d20103361b1c39e82eb0bd5059e32d8cdb0be235143b386b70c1a1aac054816717a506268c784028233483430685b109ee12fca2a8639009634d2080cd231b5e378c6f6804b117502be14c8d78814b13a405c84eb11990276057809d014a4c14000861d0202103408c813b91f6490208cc0af082a04060529305013a13a405d80b909d61ad2057c35f0012029404e80af260a000419f92010202046441e884b182223ec28f411987ca521a080cb4f0d4502be98280bb0172425401480270102020c0d49201027a0804275825a813b0d7c1ae80a5260a0024000833f0652480404e9077022a4c1405d80b9010602040148027040204e40cd86270bd614244838767015e10a452281e114b502be52381e114c902761c780a501720274a4384f0814b0d741af8001015e285c43e80a500120ca412c8101034e480409d860102320b8209dc0010c3a13b425584a309521824155842e820309640008a8f015e13a450b80a529c621f40048329035204042bf860105c213b41618119019609fc0b6917482330b1c34185608203000400480a5015e2a3c27481a90b42538c43e83290c3a13b422581010b6a03342c783e305ce24ac248410184b2168450b82c70ac204042ae85b30276174a057ca8f014a0024000833f06520d7c27584db0c96285c43e800104b202bc0d39201058e158434182e1055607940438200815f192c46b8d0d1576237450b8259043621f415a80af04c616d413f843b051e163c17586d10b3e16fc324869122ea0eec489926b000e046414e8e38815f235c55d8a1704b2086c34482c70ac21a0c08082e113d6) (ReplayFast.packedGroup 6 0x239209ec24f04a632ba09dc14d028e33e2060c5010a0601543eb80c10fa904de00183730a02013cab387d2825f0b5c0f4412d9c4a369470188c71a2104663c987990cd219ac27b94a2822705340a98d0080d7000c26b80c900d636d2087c00d2445010e052944300864f34080cd2909ea34aa07ec95905be563a07ac00306e616142ba8417135e0b7cacd40d98006140465d8d61117e375a06bcceb09ea33ba069c00306e615d4283822b211903264078002817305546e64087810e562410a8d5e814b000c1d983b51c11027e001803d0ce21ba41838d8d2b16463204ecd91030234ea04cc5f70c060264a09809baa8212ba04cce0f0bee180c2818505096652749e893390ae2299a043d5891b190126026804b1a3d00d66c0820d1ad100a610a820f1ab50096004800125be005401280530012000401a80490c02192c57a84e9010e0d8401440878012192c57a84e9080e162c0d39201010e11ac03c8903031606046a54087881a069c000861d02764cea024c03500923fa42d0853a8093005402480090002026425580872601026600a93c3009300d400a8025034e00240008b150092103420385a10c3a0d8c09d815b0b22079409e863705c600b49ce919d2295012601a8009002a009458a836302b6029201ac01500a60024000831b1382056423980350c9613a465980af0a3900d600a800913820c6c231847300a6000430e8049006a16848f584ed095212ac3ef86090e020f9c2e884168093005400489c10636118c000861d009212ac304808785920d8a01ac0250012270401a8015001201269e1831a804b005400480010c3a009432692e508621702012c10f0012005402480010c3a4b942189173055a04e404080bb0012000430e801508624b948b982ad0272021c37d82ab0bf2012458a8053081a1f7c418803309e252f404d951300490126972831a805303d416e91730242494c0b68029045100962dc80250ee100d627584e8802b012498281a9009200240008015055241dca774015802a012483b8fe8802b043c02493390132002400084f308964d4400a85b507ea1d1c93a8283019201549d980350b1a119c46840158092026400480012672066c279862726a21e840c380b309e2045499c819b090a47ac05c80bb005600a404d8025010a08040e08ffd098a431c1d0847308d613d400a409980921ea4278407985be0512024c07906c20122045d13b0335012600480010116270423194df00f20a5c14c93b70d02031c2de85cd08d610b404c809d00920b3c3418219013e13ac3d38473196613a204fc00900021874278913b28a6066c30f87a114820cf40a14049818e0ad416e937d1036180429e84b50432027c845918b11b2134c024409d8cb6212c16f852e81330024000808b138211ac21680790b7a031c34094df052e0a6c04e86830432034c04c81a909be13b204cc6ff0131034e07682df0226061a04ec009000201e42de8681052e0b7430087a709e502663c8819b033901e6004800101160d8c16982c905ee537c4e082070222187415a811f08e611ac20c842d0132237406b80d90352538c27584e90b4232cc03c870d082e4ecc250854328d6028437c82af010a034c0e7826303da03f4436812f013a052c4168c93280e2c24582927f161903f616f814881b30024000861d09e241dc97680d910da02743d0868b057210a455c85e115b1036616f816681af0264004800101160d8c16994df040e13cc00489c108d610b4076886d013a222c19a8b09097a2baa04ec4f50d19026600489c1011611ac216847300020d8c169815f05924d44a6f861d0b7617142e5809d01ae13c432592ed28a6187c04c40d7a9c613ac6bc84e8813300244e084f109b6163c04c80f31582493a04cc207033649d43d08187030a3494059850909820262059c331067a293a04ec09d0c9613b204ec0090b9617142dd800101160d8c0af82c926a2537c30e89c108c6182431b84f30352538c6bc84ed0ffe136ca7d8b690b1d02661c2838a8117002418d4065834e4b92031c57d0aea0cda01fc07700ea2be201dc14702a63482004c001067e00242fe85070a0a00ec03184eb00ca014c0d38137093212a4019872503aa13a408a80b306be141c28186cd04120d74296800306e617f42808575065200fca2283010132505c001803d036a022c27a8d991b6e33ac10d82688117505c001803d1b3a33bc38a826880cb0d7c00485f7000200ec302835d0afa180c2ba832900ca337c2e982e12a82214cad884b508d62bc46f28d85058e36fa032c0090076018c00183730b0a01941e681a9260a03cc07e89e480c700241ae80010c0a018c0458cdf25ca0b82045c063001213c43a892e513c9018e00484f100760d74000860500c6337c170835f19be0d742fb857d0c0618142ba85d32a8256c425a8d0515f211ac8f5820b295e34b45788de51b0a563458181f280c70024278803b00ca47cc3a8846b13c900fe32d94a1179614a467f403b8012000427684f3007e069c1ae86050076337c9e182e0807747cc2c285870b96045401d80a3003900fe1af80090a0614141d393f3000213cc07684ed06ba0cfc001803d06e615f43028575056a00fc66f85d305c256c442981a923e64c1423581890f7a51140aa883b2b1608640e4403f8012140c28283a727e6000400684f301da)) (q (ReplayFast.packedGroup 6 0xc1b3800f1c16388c1db800d06f21a9c38287230cfe10cc20f8cf3263a35441bb8cca803f003c7058e23000615f42ba85d3003e0fc47f48cca803f196c2808503185e1514618401d801e0034001803d0a02140cad2959107a2564c6d0946b10be082c1168dbf1b0a054c026801d231a49acac68263259a052a00ec00f00060eac1d98e010162382a00cc00f00121df2008c5fd03aa003e0078011007e015c02985f70c06140428184b92a764f4447788eb11da151471240118032003c00f801106d2007200cc00f0a02140c3f187db0faa1f5c00c860d255e188c2a284bb274500760048d4080330d6c01f805700a6140428187c90fb61f543eb854519810046007803f0afa15d400c846b0022002402185d28023014402b803f0a02140c3ed87d50fae00443e24019801e00fc039802100ea15f42ba835b0ba6006403381230c0a140428383610e15006602b807300ea01dc00183730a06002400c956d0f921f5c3e787c50f82030438d40118a8a2a1a007c01d0ba200a4007801d0022383cad5829705be212c6e1402986be0072007c46b001d00760078029283600d4283857500060dcc846846b1a6614040f482b504160034008857d0ba6012427483ed0162135c00e8e06805300a401d80350022055a01dc00f0a02141c097800f0aea15f401a80110ba611ac1ae8d33001a000c043803b0093161430184e4806b00a401a403b89d20fb405884d71c0500a6007846b005215f42ba85d30022383c00785f70c06026404d80ec806b172c01d400f801e012402c8035282255b448083611a061404281897d12fe26044a581490a8a01aa02cd5a500cd012600785010a0e08a401a85cd0c0a0b8c00183730a060454a128b07009100d61af800f800600f4280803500ca01bca08800d00c6243406c813d105a003c1db80bf0a1632bc67e8291029a1b3c45c93f0801f04f46b98d1519a64c9c10a8059029a003c447406f806a15f42ba81150ba501962ba857d006a00442e985010a0e17bc014806503d20ad40378b1109d20ff4096406f806a15f400885750ba600a459440658b0e18141ae8184805303dc01440358b9600d401dc37d00221614301822e806b14042818035045a156c1e88066806b01bc00885f70c0618142f78c0b284a161c3029591064a02ec98282e300060dcc2be84f90bfa140428185ef08020f449ae8af91a06089c4a5898312fa25e44b9897705020ccc2f489648053004420380b709d1004600885d100f2019401d80350022023c235956d1a66161c302832500060dcca1382dd1bb605140b7809d005203d204ed3cd001a000c01e93050a8e479a047c361002101e6000803b02ce0042035cd7304aa334a032c0650ba20042032c011007600d4ab6800306e6509c02186050a02140c171804986c2340c3d8898112fa25fc2a2800d022634546b981431b81010e30285010a0e000411482e280770d7c00840358b9a0042014c043288d007600184d700d636d431c8dfe802300ec235803506c6004401a803b0a02140c17b941b1626045448680d9027a20b46a0896112be257493b92ae802300d401d8003007a181428085070b96029400680111a6600748ce82dd010e4f34ad88049021e04040d99442803b140430285070002467416e40118a06140429685cb014a150c01a803b0afa16142c38605283651ac04283c5064a04c4032807906fa03f42749447285e023c8fb87970eb21c7c0f6802904fe00446b2801d2786028c66c80d4811f2b0c4ae833313e50046001803d0022366434693f080f30194280850328d60f1409880350c0a161c19280850076506c17b852d0b96003405285430afa4c1405d82832ae241dc0148193174632c42d6807901720b7c40b944502a21a2203cc003007a479a032c0351a82161c2be95b104fe00eca0d8029006a181419285010a0651ac04285cb260a02d405d809d011e139c83b80790326511406f80d6806b00ec235803b001215f42ba80350ba602c41ae8115001a34cc0648003007a161c30280f9056a0b5c09b8087013e326c8f381991bd6378431c8dac806b00ec0048bfb0b9602941ae8d33010e14b4056930500ca161c30291d506ba021c69985cb001a0294001803d2b622e8c0249595006a51140cc91e6815b161c0068003007a15f41419571282e02b4972819323cd02b62c3860523aa151c0d480e680c71814280850702da07a201dc03b06c6019c01d80ad0f66338425d813100c6339470c80d3001a15d42be85d3084e000c01e86050a020b8c00081150232243409d926b23ce4bec29640ad8076019c30285010a060f4457c946b046608b40008d030a02140c4c1898112fa25fc4b8867b0a5900ee033806f06ba1ecc6708009000600f42fb857d0c0618142fe85750bde174c0318115001a00ec9f986f10e66023c67181bb07da19bc90880ad195a06cc654418585c203e2037c06707a22be4302823300dd00d62808507233a00d2014c0291aea357201ac00306e6003401a959f10d24fea0b7c0030a0201346c58d771ab624646c1416d81a645ca087c003007a043a0b3c3612a8d00d60b381bf0d661c9c21b803482cf000c01e922282af375400185011c4a333c4338d6e829f1404ac6882c829736846c2826719e505260018d610a16375a0a2c145043e084c6bb41459b8208446c54143842e) (ReplayFast.packedGroup 6 0x7ae49d8945128e07ac3c091270c5a19642d6893e83d7250c30692e91271065e153831282d718340b540038006065a08ec003023907a600187628057000c01541e58006209a057c003015d078e00185568053000c01440938006024a0eac0031af1074e00187e6839b000c13741c980061dfa0e2c0030f3d07060018784837f000c20741bb80061db20d9c0030ef5068e001874a8337000c380414b80061cd2061c00308a90236001829280ef000c390407580061c3a039c0030e1101c600187028067000c01940578006023202ac8e72149014e0a590bc80a343cc27a90ee804705cc3c0873922ba0c52001c00300aa2442001c05100a6538c01185710006030a011c7f90046030c02887ed067a4c8c3c09127114a474c3fd82570fe10156a71805100a6066c3fc807300ea01c403b88130186015c001880d03c21fec02a8769096247549558c0880ab2034039805500a601dc40284cb097a068c7e782ef20e906be1948cc4833b03b40b64023818606bc02c893700a206bc12b885110220d5449786210b5e20e402b8055004606cca7d819d1a6e550c2a1891d11e617ec2cb8c4f0f2e1d4c97f8875067e16aa0d9c891102220e4428892704e223820d7c54f126d069e8ad86588347015c02990eb1f7e122487941a18c561d7a0cec05700aa1544a7d40c38fc6030c0d780c300a2014c2b887a2818706743d187cf0fd6030c3eb91f70f8a1f6c30687950e6e1e5c3ac86290f6e068427587cd237a166c3d541a18fb61f3c039805700a601dc3e484cb097a0e44317863f05da3f12061c7eb00ae0154a7d85b30a82150c5b087db018617ec30687b70f9245243b99311224e474c4a4419d80a2014c0cd41978c3a1c0404f4195866a1bb49bb40918b3216b4321925d0f121e0438c871d224e455c92191d725761964048826b0bba1d820c7ca9106662d7a0c5ca9f03162e245cc91e31735062e5cd818b0f02063c5cc418b831626020c7c98110e2000492f8b6f0b324c349bb8329081e2d920c5c01b224e2d745164189a4720bf44bf41878e7e1e5c8a64185889654220b7c3531321044e2b892e5022504f609e849f258505b653b8941141205b4525865b14ea0cf430692670f0e1b640b78a71030a287451e81f725b228aa0c2ca0912820cf4306818524cd05be504894114ea0cf432d860d24ce1e04893818702de28720c3ca09128229d419e865b0c1a499c3c4875902da292c2cf80c10b6a090c12b8297231e09fca87939d03da150c38f8a72830b1e04893816fa3a628f20b6cd310cb5047630c8033070604720b4c0ed1281059e33c8f0282cb0b3404f41638d1e1abc46441578c3a24220a8c3ed2639053e5d18962829b443c249809e829713d485f414982e620543a685df0bce1d0490a856f0ad21bca0a2c62d25dd050e4cb89fb13a2271433a89f28283094c0c79392827f16dc8c5413d814a487a095c223025504ee19c8040826f1544917946300d104be09784eb026e27a45e98c7f192a0c3c54992d0826f07845d981e109d60c3ca468bd11786349c19a866c825f0c3c3068cda825b04bc4d6801b29be04b45f2413180124082097ca53025e30944d68c2b185a019c614412f94a604bc5b68c2d185626b496b8781224e4bf45d4412f959a294c615812f17ca2ea4355860d185104be22692d9166626b4615833d016a187c3b58c2c825b13ec616411b869a0cbc238845f0f021e4c8a040798e8219ac39693e709ee046c8d9406380f2018a095c6831035046630a914306724c6208ac60f1102274a089cedd032e3d0a087c21d2512067a080c60d2749011e53789ab008e301a07fc0ff12de21dc4d540ff90d6261c1a58966811f16b43b7403d807a0d34a868a4c802b023c4cd400380060052012c003004903f6001841081ef000c1ff40f5800618ea073c00309bd037e001951281bb000c29d40d980064db206bc003113d034e00195108193000c07f40c58006514a060c00327f102fe00187568177000c8b540b98006422a05ac0030a2502c600193c8815b000c98040a580064daa051c0030b1d027e0018608813b04d4090830b02c9026e4b191431309026630e81df0831023e4c481e11365021e310862d132902060a0813f004e02040684079866a0cf456240318062078c507403180360652015c02b00620fa4360406f867e1702032c33d00c901ae2cd859912a1019e310860d2266500a032c3351405018e60c833116110166a6f801a80972f646504049a5b2208a023c16910dd010e0f7852a807f1e9496c834e807b29341a38a3e80770d144d540358b5e0e1a014c73b064d00860be9516803f18841fc401d82aa10d2008c0110ad9006606e80c48023159c40c400f8b361522006cd270cb5000e00885fd001e0754a9d8485007e015c6708053001a0154023800f000600f46968d851c02388c0a3821306ce149c1cb8666802300440078003007a0dcc006868702c2007471183b700322ac454e83cd0d3603dc242808d1aa2082c00f8d2d0096051c931812a803f003c24c8e1e8033004400c83cd0ba24f5c0078ccb000600443438161003a388c1db800d007a14042838da1003e506c6df815302c608846c2804d0ab204bc6e8401f801e000c1b9956b029d006600780110d0e003c7058161003a388c2808503003e387c3d98e01004210a400c89be8043)))) (q (q (q (ReplayFast.packedGroup 6 0x11ac0b6829705320a6c090811f08c601cc1cd805309d202bc34b92e506be0d8406e813122ce0c8406380b782e208640f84053824201cc1cd811f052e0a6c05b84e50056068c972858d07d600cc8b384b1039e491416982d702e2014c190821903c502e60ba85d1004a0a5c14d80dd035a11cc0c38adf0af2160405c41878b4215320bac0250b122b7c2398121015e0cb4659415586be21520a2c025033e064c14b913a802b00544db4129830207aa070c71707ed028e4b18961011e028c416895312be18849c3895d24b6150c306948d0ef21e544aa873708964a62051c9530b5a257c9c087930cd24abc4b04097a3d627744ab859b1376277c2d6809700ee0ce412689da812f276c4dd89df0b5a255c104859b0c8a16840478621012e2724928824d0f2e1e5419483331342193496c93671292263caac867513b216cc9c389d70a1e54bc2a183d50a7e028c947841a812f277c04b89a11136263a04bd2d907de25244c789d91132151404b408f89ce010c04789de812f150c92d89d6811f023ca6f804301c201dc4b18481013627e43c387370db2025c075c9ef03ee266204bd25b0a860bf44cc4019812e055400c408f811e038602189fa811f191c021800d01c21fa46e4896313f2271c047859b047a183498a83dd01d64e241b581eb0f12516c4e985e7129227d437586350b6e07bc9c394f713de228c03b8125015a162c14b809d119e0a0a075c60d02d64eb42a1925b0a2d038602189aa81a708f4199817522c60dec18c87410bb61e2c14a408f82ea4c548b187810e720dea021c04309ce023c4a6898f0b3622ba047c04309ce023c5d1895712be18342d080d3048616d40e68953035e0c92069c94910d6474c0a287970a2e1d6492d93870a8620da047c62d0086139c2cd808f129221ac8e987930cd24ba42eb860d2262276c1ee89c2811f139c06980430b360a3417d89a08087034c4d4828d1292034c4b080e113ee16bc4d484e713ba00343ee87e1008627444cb84e713ba197c3ca87370f2e1d64047923905fa27cc1f78076811f139c4ee854324b627b42cb808f1389010e310865f0f2e1d643a6872d0882304c0d09285097a4cc41f083df091a069c1d68147020603ac2ca81770d521bf434e8673072a04a42a5804281c30384069828d13510386435899681a70c3c070830f01a6061c0c483330d1506261a382a70c5a11da0c3c98b01a7139c069898f061e078c66240d38b5a0c3c44d8ba280ef085c0c48187129225dc1098979130a260c0698077035e49c20c4c97512ee084c4bc8985237e260a0c3c977042625e44c28983030e46fc4ba4187842625e44bb89851306061c8de87590b2625f40c5948d0f2a496c9c387370a860622109c98323d6084a10bcba71309084e0c5898512ee16b4310860d255249744ba4189831225c2038c09500e1084622c837083c707740f1420d8eca182a105c409084503762e380dc83bf18640ef4031803600c206dc61101b5010e3188042813b132404e40bf804e02fa0c7c20b031e0ce41978aa484172ad45d2832b16bd07c65208a33066628020c7c18f16ad078e4c38997066625320efc38903c652f20eec1dd066a54a20eecaa5067a2e92025c04b1939072e08581ca81ef4aac07b41d38be60db20b7c2b7105d04c630385fb0936185a07dc9cd01f6371a059c0b3141d00269828009026227020b1c275227500264e0817f00123b4a08bc163022d003e4c98999129a169c007409b813627ea03fc25100fd05a60cc81ea80e301c40b6819f02da05a4006933910f905a6972821c80e30094006c9e902d205bc006897b00e2475c4de407193ce1e4c334914312b1003632d800d1346279c96c89491322474c3c9866903a60fbc4e588e313ce196c306807109ce532a0e9c1f1132105e630e94bd03be074a006c30f001905a610689d502da05a40bc89bd07ba27a424289e70c86196c310812f291a46944d187950f2626bc36f87370cd22644108897b05fa242c2a183bd041646441e4832908920774397886b261108464de89e913ce196ca468793025e268c2d683ef13c6256427e861b2a4505e64c889e902f22524435821103e3278c0f889e70cb6183428d8c910f26150c2a2866924ba082a108c1690d2626444f4817910d6112c316863507de25ec10887950dbe1cdc32d9309273e242a108c99113d221ac3169295137905e634989e925b226f42d689e712b205e42cd824d0cb508364f4816d02d206ec0064071801a0cfc038420b84ba26ba104c125001e10aa103c23108f5080e419898a807f00fc0f541918c1a064410491490a86081c10142098c1a1dd48db86690412277c95b875c84131dd433492c923d626da0c8c4410322277a103c5990b2626dc92d89ee840718348ca8625097a1e1c395848b0c1a465431284bd02021e1c39b863f043e1e2c335872b0fd21f941d884bd0c4a120c96784f6832347ac4db8191138d080631e89d2802f005ca1b41f9a3c24efc2c18322822725245978b2d02262c9431281f90f02449c598952b0cb107e6596860d23862a22089cb2f166225240898b2703f219b419e8a8882272cb4310860d08a607e43ca87930e6e19a49648b2109ce4a6408941f9965a52345914113a55e2caa088cb5b16020444089401d89ea00720fac5df09a107ce1a992ee83df16cc2aa81fd25c1) (ReplayFast.packedGroup 6 0x33402780071a263dbc017861d01ca45a40e18539014a0e74019800306de035c05540e5856a0154026826300b601740308f4f19264c1460b402f800e3db47a1801b02ce0c3c18883411ed1000e0ed822502b65314017810d074e14e4001830c800f016c0c9801d009a032c072805504f6001c10940e592463552055c27506c5001e0c9800700b6017407e8d0f022d02368c581fd077d015600e81db009a09d4065819300b60174030804f2142369c7f9806d00aa02ac25284ad06c6023408193cc81574f0c046c9231ead0156854815b0d7e0f0402a81bd0d621cc426184850339013696681db003a1a0c2ae804d0a6a023400d8d0f15fe537c9e18473212608b40e0883f1242229c0a488f8811b4b3400e86830326001402d805d03721abc908808d1cf240447eb80ab045a094412386b91fe5023602d805d03721abc90886ad0d4a001c0028177061e08b47609049042a20740ee404d809e404c875808d1d890076026801d259a3a5c7f2906d011b08d4187822c803b01340ed805b02d2064c7f2801d01ca0ad404640e5809a00740b4906d1fca006c1148166811b00849e18f52803b076c0b48135019a007404680e4803b01340ed804f20de127483a84a5095a12140c98d8900b601841cc83c1000641cc00d801c81cb05a40268fe50326098c02e805f20ae16d413f82411d2e05fc8c186b30da60392120c16901964aaa0b4c04d20da4ce474b8fe502fe05a211ac17f02cd06666aa817f19a1059e02d805d0332059c8be4231a60a3b12117c1eb0fd20d4c3da422d908e08b443d834b112d08b64238351068622c2115c24d132908a618781fe828b11f40b8865b052e077c425814523d22f2c17c94d4803f336c3068ac3003e323c42d9378844f069c19a849684470ccc67d410794c6299408381ea8443121c0f5410794c2183431081070e6e1b6451b81e104422864514833b01b60bf40e88543140a1c1c0fb8a5e84431834310835125de166c502406580ca07aa10fc7430f1a20d210cc173235a01f68c9807c842f18649308461013d08068fe81e1031d07fe0ff8200828b196c0a28cdb02e22e8444e8bd2842b060412a867c842703a47bc9021124640840cc90f48413496c30989f283ff07fc4af81f301f607cc0ff89f90f3626520ffc1f3139a053c07d860d0b3607fc00681270d5626620ffc60d0c4a0784236898a83e726ac4d489a70c4226740f98425133507ce4d4899d0b5a19643c9866903e626848dc92e9129d07ce266809683c7321492f8c3883bb427c1af90ca838b0ce41958c188323187409e412d939e06445348c73025a2ff43bb8c74825b07145a081dd0f26078c09641c594d207143c0912725f631d20f1d2d918e6062c19d89ce825b19a48db8c73232220d46368c6324b24c3409641dd94d2077463a419198e631d40c88bfd066a06245de4191803631cc0f187930cd206420f1cc752a324b645a041dda5fa2ef20e2cc7303234c8c57441378c3204da0bad1b70cd220d208cc5510321042614f914302321e1c084817483630d4408941af8c1a18b40f941a793362fac0d3833d1571069e5f68be317d613fc5f441918b66167c30c94bd2a0e1a0c7fe94f8824f27ec0c889f88167090c956406580ca02ca078c3c528c901d60c992e5024d00a603a8247005247541f483eb056200ca067c9fb13de0f6c4b1403b833e064c99c821d25ca0c6c0d380f123ea033c013803b243e01c42e88050834f067c0c99339043a4b9418d8bd706c649e4013810b01a20c8433080f30076187409e805100e1037610d82152075019e06e8a2480b328c419c8a1080872abc02c804303c5016655b8aa9156a13fc5594043834e2aac0218aad00b206ec500405983622532021cab70086280455a8ab300ce2532021cab7156a069c555844b1566183431081070e6e2aa466291bd237e145c5539299008601640f141a7890a253455b8ab515562aa492887930cd24b5c0d38a9129be07720d3d321262a2aca0d1c1a312aa258c4ae890f12a5068e0968acb15162b4c553867515b1068680f8f7703063b420aec0a312a103660ae80d882fb53f49c781ff0739059639b86d905fa138406d414d867607aa03ec6530caa17642ed856300fa0c62094c1050299040e30e816481c732648779019020604a40f5817f25ca3b2c7e693391e420d7c1ae90a5217a1eb48a880e28253326480c812921ad040e64c90191ee605f40f540e38206038a0a6c14d2785061e04784e88023178c2f2801082eb1b7c17a417195fa058632d8aaf03c22afa0aac57f29e1030e06184ae828b044c58c8b4c826300aca3c83eb0065024629b809081ab463c07980c101a90396072828e81270584049403b8f4a00ea095c17f1d45041e3c38795254503d600d807681bb411481c82bd2165031e08383208173168420b405380a60d7c58a80250172024c06393cd06b1031e14d805306be02e4049844b053207147f489c0817302e4012805306be2c5405780ed033a504c10e40b9804a014c1af85d10d2e03744e040af8992131c0394053815e014c0128154815f02bc98280b7804a06b2057c29b25563fa40a280250b7a03d40b64053828a014c00d846b02da009401885d106be05c2029c145017205b42358053282617440a28025052e1a5c1af836101ba031c96f812b016d014e01281450172)) (q (ReplayFast.packedGroup 6 0x27bc02080a2805f3314419898e801f003c5218031146200bc02c8a1122861e1c36c80470062003c521804d005e003c5188a1122861e1c36c805902f629f40fb8a82809b07ac0178031001e28c450891430f121c6456b816c808f074406d8a82807b150c3834031801e00c4a6f8a50806300bc0078a830c1a0c3c52182a70062011c1118a10806300bc0f5800f15060cd498a87890e3205b400791eb15ad003e018800f005e189c51f860d061e00bc0f880430b3600f2018c00f044200ba007c03129be003c52681eb009a069c012925e809b00bc2128106801f013c0268031005e003c028404f805e013c1108a3a809f0134027802e80a3292451d8a6d005e4b6450d91d30f2619a430692e9140d013601894df00c900f62368106806300bc018861500a2194c3c09127009a041c27f803d23ad0146017814d0061013e10c81ea809b013c018804d1476041c017814d1989013e017803102da07ac96b8781224e1e2438e804f0486095c06f80bd020e16b4a46924314ad013e017803103d64b5c3c09127020e475ca46951a809b00bc01881eb25ae1e04893804e8063013401881ea809b062c01784ff020d00be017804d29be28ba026ca41009a296402887950e6e1b7c54085a1000a2a1414f861105f20bf42a1925b14f605b42a281d714fe29ac2d98ffd0ba607b406a82f104ae0d445104051950a013e31694b7020d01365428a410c5a05b40268a2106a24c6c3cb8719141e07ac8f78106809b07ac507859d048616d4002827f25b2518c12b83ed263a29045408a2f05f202a4018804d14f6167c30c8523018205941b983d501c1013605481d907460d7473e404583da45a438f854300d100ee3068615031500462ee8010807305e4383400b868e002a017cc1d1509005e01c8016804f054ca3d40218326043a00ac3dd066a05cc03e921480274b540ba87810f261ce40fa8658801f3314083400b8dba1b7c89e8795233215ac4b540078b5a1142002c35f000e004c00a800b10ca002c00a80890536077c8f48007001e02bc0298297276e01dc4a4800d03d64f3400288c306aa083417f401585320a6c00a80450b9a1a049db807302b2003c00380af0016014c14b800d03d60d3c6d4803b000a061c25581c723d2192c10b4015800e004e0298297011607aa003c00f015e002c02982970536004c47492eb06460d849db80070019004e00780af0016014c14b829b035206b409a84a909d601cc43293b70b9a0f4c1bf81e5028a001e0c38d7b1b52001c8fe82010362063a007c00f00a607fc190801523b6023c009401580a607fc19185830af60c842fd85f3001e002c9b391450c9a01dc14b8299294a0364002834f035606a403380e7030d004e02981ff26ce0c8415883230492002c08e85fb001e045414b894900ee074c006837303ce033c0fc85af0cb21e4c33489490286450c0d1400f80a607fc0638053001607fc14b93670d32173409180890126061c23992dd00660fa410883210bf648bc1d2400b80a6002ca6f81fe8017537c14b80531292003405785cd0b7a17441b08299051207cc005801522e6004c4b689cd01f617ec29e800f031208ec4fa4015852e014c4a480af0536048403981df29ee11cc4628da90696558a005c1f30c3a4a2c0478fe9002a03fc07d9154800f002c003401d861e03ea005c1c50315001e492818a800b05bc16d807680070074001882b003a098c003800302c64ce40ed800500be013c9728081004243ac6f490b7213e3b047b684a5095a050400590cb2092035ca3140218006076c97293391a1e08ba003c0070976007400181632672076c02e815b24f24e84972882b005a009c0858279278a03448ea863501e64594071802109ea0252010cde9213e3b048088051017e01fc0ab90488017016c02e806104a20aea003c007003a000c0b1933903b6001402f804f25ca20ac131800b00da42a47688021209a09440d0939280430074003946280174b948508f6f1d8a404c0c1939304a2518c82540078006076c027861d25ca001c702813d2215001e15a81db00b601b47bb901f0d0a0082001c01d03b6016c0278193009a000c00382b50c3a002c9e1805500da12942568e1b013e040c0174055809a076c027805b032600740018007056a002c30e8e05221604a4166802f859202aa005c00b00da404c0108f6e8017407c0108f76800f000c00e81db0326016c02e801b0372518c003800b00da407c8268f7700420af416c90db06ba42fa005c04f202643ac7b7904b02ce0b6442b835d2175001e00d8003003a076c0278105000e381480990eb2216059c88780c9061e072a003c1db02b2007402682630326017402a805f00360a2ca31805b03721abc35380030196002c030806d011a4134882825106f20544768400380aa0134131819300b6017402f80030036170c0dc4003803a013406684bb03b6000c08293c3000e0154131819300b60174030805f056a00bc0528c9305163f5c0c09046814b00bc0ed80032786007402680cd097604140038275260a0e4a017c1db00064f0c15a802f095a129400e804d019a12ec082800700aa098c02d805d00c2040c6b88c9304a24c14668402f803a013406684bb03b6000c08293c3000e0154131805b00ba0184027904b192609441184007a2d2070c31a839d0185000e00e81db009a) (ReplayFast.packedGroup 6 0x7e32d8cdb066a1f0c0119314803b196c66d833500e203b4097925f262a1e0439c915d003a0c5c3e1401d8cb6336c19a80ed025e4c543c0873924be183442e801703c200661538a93044605c200bd2c51785004e66d8013066a2b0a009c01f179a0a9c5614011801a1a2c19e833117ed003600989fb0022003c00c8011003a003400989fb13ee188400789c50b5a468c3cb871d002e25249658a8c802f004c4fd89f70c4227142d691a30f2e1c7400e80170486095c06f80bd248626d200ec011006100661a989968023004c4e6801313ee004c4fd89970c5a064c00e89d1037627744e283dd296e1e5c0088019051a252200cc013138a265c4fd864512c2098ca9789ed02320822008c01313ba27eca5b87990cd61e4c8db87970e3a0f742d6800d12c226d42ce9243232e46e489a8011110a006200ec013132e003425e801d0f2a1cdc485802c803b004c4fd948d1389005e4e68013802607fc00e8955002e0ce40164017802600744aa859b025a183400b860f08da26e200ec01303fe005c006801d234e49442d7894925b201dc01d89c312a6450c3c3898b0e6e075a00ec01d002607fca6f803a803b1e4c33492e90f2619a401540138052004c00b8087003a52dc658401d83e61e4c00e8174802700a42668013006313c40054013802600b6a6f8076802700a400b801306520ce48f0804302ba21ac60a40138052005c043861525364b9c2678193000a121466280130b4a16bc4a4807b03da262c4a989c305f20422014c029005a06ec4c794df00ee276c4ab914306721e1c36c873703ee036c17e89d703a200f2016c01703e600740a7859b196216b444d822a8053003400b800f0052263c01681f30f4a021c32e87931156053a016c043002e003c2cd802d00ee450c9fa87890f02252438e91270b6a090c05d89892576262a016c017007e365c4ca4029802e003c97e8793227a00a40f9802d00ee4b644a4809707de00c44af89f104e2270a018c06b035e005a016c017001e4bf43c986690c2a450c015d25d02b900a600b81e1249a257a00bc01713f2183401489f50056258c97487870f161b64395802d0c6a00c403b820d026e03aa018c30f0c3a10ac19f81b2805b00344fc89df13a6045409384bd0f7e01e2015c02913ea27e4306801713be001400081f303fe53dc4b18dc925d208f40698781001e45744cc8197013a03fc09281ef2766015c0658154805327e43118525002e277c4b1859b005227bcab1842100ee1874006818702d61a54080818513a500a6014809b0f120834000859f0a4a0014015894904861e0c3ad91d48057005c4b1859b13be08e4a3989c68053258c2cd89f90c1a005c4ef802b25b225248ca8239005100ae4b1859b13f2183400b89df03e608f414a80298f12325c4e340178052003400289f90c1a139c4db92c90f0e1e2c39b866b002e07fc4e984bd2292150c27b84270b920c7c0154017802e053c00b81f3000226644fc802909ce26dc96487810b321834355800f038246a44fa83d5050e271a00bc9f90052003427389b725921e1c39b87890eb21c642cc844d12c6005c01689ef006226642a882fd13ea012403b402d884201dc154833f016a187c2874017805200344fc802d0982258c27389b725921e1c36c87890e32166430687e90a8618e401889ef2ac60fbc4e38077041a455c3a2813b03b20b140538375054a0a8c00b40318b3e22dc930402d93f200a427389b725921e1c39b85990c1a00b42a1944d0c7e0bdc4cc890b00ee0aa419f83ef00de476401c9562805b5134080402b805601da014c029230a00a4275800f13f218344e3800d005a15e41f289b70b32497421492210f1212ec38c83f306e64a2c23d861d279a01d400080d515a100b6014845309c500a601481fe8057242c4cc40218aaa154c02b400b801e067c018802d00021874005802b25ca00840ff8187258100c699c800b25ca343a015c02d00021874005802b027900b6007819f005a002c3aa878f262100b6016844b00164b94010800f048647540cf80350be6127423f91db027e13a420581cc805b002c9728021001e00b40c380311a1d00b60078111069e43d2015cbd7001d0086a3c800b0042003c040819e804300ac1f581c90002066c30e8047008216042c6864b001e4ecc06280050cca03c425892e5006608cc0168133040a50cc01040478016192c0e48191000101068c78040806700ac1f5803325ca163493c8139243e02240238001037e052c07c404787ca0fac30e819b05c21eec1034041833e003a01ac76901664752017c0a11b1d002e10e81ab001d0006005800f005e0004018402f805e002c0078001006a343a000c001005d00d69e6821c80634ce40cf402f80ee002c00781f3139a046c30a81f3001e2664355896280170d04017801b000a002c006402f803603d40f9832f1399002e00d89cd0016006c658803106c6006c005802f1962219420e925f136e10f421490d6806303d430a801b03e620cc048801b03fe4e5c4c4400b803607cc00580f4805f006c0f980f503fe13ac005c00b138e080c4e2400b83e60a840c9802f13f60d8c17b8035132e0d1c316800b05e60bc43cd9087028e083c145402f832600bc4ef83dd0c2a0a841b182f7043e4b5436d878105821ce426a803109d242440748922806317540e882a102f6))) (q (q (ReplayFast.packedGroup 4 0x98c06581fb00ae0ea49828005000633a40da801502563fca00ac0dd24d5004e8d4813111d207040178099010a020c2ad8664800f02dc012801b29be0014004861d0242047c2398019002e007400980cb019a06ac1b193c306520b5c20c85170caa1e240038015004205f2003cc1b17ea2b143168006802b190c2438c5d126a327c58580150b5208f47fc81e28027004c089401d800a0d8c1948ca318321e6c584401997ba009400d800503560d8c5da93c306522f7c66285ad00862f14228861f03d1005e00b80191836474c3c9866926462b1200cc195090e166c5854017994630642d7823f00c64ad2009cb53090e2c6a004c029004a00240d6400f823e04c2000c023033a003c00e865b0002336c35b860d002e166492e8c0f0f02006462983d702e20a1c0e080128033196c66d860d002e303c00c8bd2802f00b432d802b066a4c543c0873903c2007c00b885c805b008c0ce80010cb600ac0f0800f066a4c543c08bb3003a1adc2cc81c1003a196c35b83d700260a1c0b0402b8cb60074011819d0c1a069c92e87890f0200ac0008ba1034a003c0898bf107ae1d642cc861d000a07045d086451586513c33d8237179601143c1402b803a069c60191bf17e100a6012800a8047064c038401d8cb6336c00e8c0f23d6300c5f882df1989) (ReplayFast.packedGroup 3 0x4ecc007946b0b72021407b820b09ea10b2007c66507a62b7c07780b8800f006c00194df004a0c2400282d30c3a0024239841905920b440af82f703aa13a456f800f0b1a0fec0e7839303da172c41681ab27860704003848f044e3724008842524fe012a003c063091d000e05b93050036537c0038001016e0024012846b002605fc0c68fff201205fc16b8037000a000c80f8fd71fe612fc1288026802700940098e7903023ae2009c01b29be00240128001036a06dc05b80050c3a0b5c16681ab278605640828473002613a41f681991d5e3b0c75180b10436329a009c84f0036537c0008005235204c4009858d039e)) (q (ReplayFast.packedGroup 1 0xc2400081ab278607a405684e903aa1a5a002c01b00060b2416982d102be0024012846b0c3a17d42398419000a537c1848001000e06ac0d693c3095a) (ReplayFast.packedGroup 0 0x3401280011a1e0cb400540018052001400d80030592057c012800929be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28419 : (runProg 6 (evenMask 217) (s28419,get4 s28419 0) p28419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h46 h47 h56 h64 h77 h78 h86 h91 h95 h96 h103 h106 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s28419 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4079 u103 103),(R (R Z7353 u77 77) u95 95),(R u1 Z4 1)⟩,⟨(R Z964 u91 91),(R (R Z4906 u86 86) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1959,(R Z5558 u127 127),Z1959,Z1959⟩,⟨(R u121 Z2941 121),(R Z6638 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4326 u91 91) u103 103),Z7638,(R u68 Z168 68)⟩,⟨Z1178,(R (R Z5054 u124 124) u126 126),Z1178,Z1178⟩,⟨(R u106 Z2187 106),(R Z5826 u126 126),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3376,(R Z6797 u95 95),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z392 1),(R Z4646 u127 127),Z7803,(R u1 Z392 1)⟩,⟨Z1410,(R (R Z5181 u86 86) u126 126),Z1410,Z1410⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6126,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3632,Z6971,Z3632,Z3632⟩⟩,⟨⟨(R u16 Z655 16),(R (R Z4796 u78 78) u124 124),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u106 Z1743 106),(R Z5387 u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2744 117),Z6426,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3873,(R Z7177 u77 77),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4143 u86 86),(R (R (R Z7392 u46 46) u47 47) u77 77),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z4935 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1998 u47 47),(R (R Z5660 u103 103) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3000 57),(R (R Z6692 u46 46) u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4380 u103 103),(R Z7670 u47 47),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),(R (R Z5086 u86 86) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R (R Z5868 u126 126) u127 127),Z2226,Z2226⟩,⟨Z3428,(R Z6825 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u106 Z482 106),(R Z4691 u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1496 u77 77) u95 95),Z5223,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨Z2610,Z6190,Z2610,Z2610⟩,⟨Z3689,(R Z7024 u47 47),Z3689,Z3689⟩⟩,⟨⟨Z717,(R Z4818 u78 78),Z717,Z717⟩,⟨(R Z1814 u103 103),(R (R Z5424 u91 91) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6478 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨(R Z3971 u127 127),Z7227,(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4194 u91 91),Z7525,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4964 u91 91) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2095 57),(R Z5720 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3077 u64 64),Z6736,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z290,(R Z4506 u126 126),(R (R Z7727 u46 46) u47 47),Z290⟩,⟨Z1311,(R Z5109 u86 86),Z1311,Z1311⟩,⟨Z2261,Z5998,Z2261,Z2261⟩,⟨Z3500,(R (R Z6853 u47 47) u95 95),Z3500,Z3500⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4744 u78 78) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R Z5282 u124 124),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2665,(R Z6254 u77 77),Z2665,Z2665⟩,⟨Z3739,(R (R Z7064 u46 46) u77 77),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4854 u78 78) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R (R Z5480 u91 91) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2897 120),Z6526,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨(R Z4004 u78 78),(R Z7269 u47 47),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4269 u103 103),Z7583,(R u4 Z147 4)⟩,⟨Z1102,(R (R Z5009 u103 103) u124 124),Z1102,Z1102⟩,⟨(R u106 Z2167 106),(R Z5789 u112 112),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3237 u47 47),(R Z6761 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4548 u103 103) u126 126),(R Z7766 u47 47),(R u4 Z341 4)⟩,⟨Z1338,(R (R (R Z5145 u86 86) u103 103) u124 124),Z1338,Z1338⟩,⟨(R Z2345 u77 77),Z6054,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3581,Z6903,Z3581,Z3581⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4766 u78 78) u86 86) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5326 u91 91) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2724 53),Z6362,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3801,(R Z7128 u95 95),Z3801,Z3801⟩⟩,⟨⟨Z905,(R (R Z4883 u78 78) u112 112),Z905,Z905⟩,⟨(R u53 Z1891 53),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2922 57),(R Z6582 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R (R Z4043 u78 78) u126 126),(R Z7327 u77 77),(R (R Z4043 u78 78) u126 126),(R (R Z4043 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4097,(R (R Z7359 u47 47) u77 77),(R u1 Z10 1)⟩,⟨(R Z969 u91 91),(R (R Z4914 u86 86) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1966,(R Z5566 u112 112),Z1966,Z1966⟩,⟨(R u121 Z2945 121),Z6654,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4346 u91 91),Z7644,(R u68 Z172 68)⟩,⟨Z1182,(R Z5059 u86 86),Z1182,Z1182⟩,⟨Z2198,(R (R Z5841 u112 112) u126 126),Z2198,Z2198⟩,⟨Z3385,(R Z6802 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4668 u112 112) u126 126),(R (R Z7812 u46 46) u47 47),(R u65 Z422 65)⟩,⟨(R u96 Z1431 96),(R (R (R Z5190 u86 86) u124 124) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2560,Z6146,Z2560,Z2560⟩,⟨Z3639,Z6976,Z3639,Z3639⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4801 u78 78) u91 91),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u106 Z1752 106),(R Z5394 u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2749 117),(R Z6440 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3877,(R Z7182 u77 77),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4166 u86 86),Z7501,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z4941 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2032,(R Z5677 u124 124),Z2032,Z2032⟩,⟨(R u57 Z3010 57),Z6714,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z248,(R Z4411 u124 124),(R Z7679 u47 47),Z248⟩,⟨(R u121 Z1268 121),(R (R (R Z5091 u86 86) u91 91) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,Z5962,Z2233,Z2233⟩,⟨Z3445,Z6833,Z3445,Z3445⟩⟩,⟨⟨Z514,(R Z4706 u127 127),Z514,Z514⟩,⟨Z1500,(R Z5228 u112 112),Z1500,Z1500⟩,⟨Z2634,Z6210,Z2634,Z2634⟩,⟨Z3696,(R Z7037 u77 77),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z752 u77 77) u80 80) u95 95),(R (R Z4824 u78 78) u126 126),(R (R (R Z752 u77 77) u80 80) u95 95),(R (R (R Z752 u77 77) u80 80) u95 95)⟩,⟨Z1818,(R Z5445 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2818 53),Z6486,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R (R Z3979 u78 78) u86 86),Z7231,(R (R Z3979 u78 78) u86 86),(R (R Z3979 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4226 u112 112),(R (R Z7536 u47 47) u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z4971,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2102 57),(R (R Z5729 u103 103) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6742,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z310,(R Z4518 u103 103),(R (R Z7737 u46 46) u95 95),Z310⟩,⟨Z1317,(R (R Z5114 u86 86) u127 127),Z1317,Z1317⟩,⟨(R u106 Z2272 106),Z6012,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3531,(R Z6870 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4751 u78 78) u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1567,(R (R Z5295 u112 112) u124 124),Z1567,Z1567⟩,⟨Z2670,(R Z6270 u77 77),Z2670,Z2670⟩,⟨Z3759,(R Z7086 u95 95),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z849 65),(R Z4868 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R (R Z5487 u91 91) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2901 120),Z6546,(R u120 Z2901 120),(R u120 Z2901 120)⟩,⟨(R Z4016 u78 78),(R Z7275 u47 47),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4282,(R Z7599 u95 95),(R u4 Z155 4)⟩,⟨Z1137,(R Z5026 u124 124),Z1137,Z1137⟩,⟨(R u106 Z2174 106),(R (R Z5800 u112 112) u126 126),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3331,(R Z6767 u77 77),Z3331,Z3331⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4590,(R (R Z7778 u46 46) u95 95),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1346,(R (R Z5162 u86 86) u124 124),Z1346,Z1346⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6074,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3586,(R Z6913 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z603,(R (R Z4773 u78 78) u103 103),Z603,Z603⟩,⟨Z1680,(R Z5339 u127 127),Z1680,Z1680⟩,⟨(R u53 Z2728 53),Z6378,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3830,(R Z7134 u47 47),Z3830,Z3830⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z4888 u78 78) u112 112) u127 127),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1914 117),(R Z5529 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2929 57),(R (R Z6592 u47 47) u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z4047 u78 78) u127 127),(R Z7333 u77 77),(R (R Z4047 u78 78) u127 127),(R (R Z4047 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4116 u126 126),(R (R (R Z7367 u47 47) u77 77) u95 95),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R (R Z4920 u86 86) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1970,(R Z5576 u127 127),Z1970,Z1970⟩,⟨(R u57 Z2950 57),(R Z6664 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4364 u91 91) u126 126),(R Z7648 u46 46),(R u1 Z176 1)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5073 u86 86) u91 91),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2216,(R (R (R Z5850 u112 112) u124 124) u126 126),Z2216,Z2216⟩,⟨Z3415,Z6808,Z3415,Z3415⟩⟩,⟨⟨Z440,(R (R Z4672 u112 112) u127 127),Z7835,Z440⟩,⟨Z1450,(R Z5206 u126 126),Z1450,Z1450⟩,⟨Z2585,(R Z6158 u47 47),Z2585,Z2585⟩,⟨Z3645,(R Z6997 u46 46),Z3645,Z3645⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1782,(R (R Z5400 u112 112) u124 124),Z1782,Z1782⟩,⟨Z2753,Z6454,Z2753,Z2753⟩,⟨Z3881,Z7202,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4171 u86 86),Z7510,(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z4951 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2052,(R Z5688 u112 112),Z2052,Z2052⟩,⟨(R u57 Z3014 57),Z6721,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z254,(R Z4419 u127 127),Z7692,Z254⟩,⟨(R u121 Z1280 121),(R (R Z5096 u86 86) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z5978,Z2237,Z2237⟩,⟨Z3471,(R Z6839 u95 95),Z3471,Z3471⟩⟩,⟨⟨Z520,(R (R Z4726 u124 124) u127 127),Z520,Z520⟩,⟨Z1508,(R Z5234 u127 127),Z1508,Z1508⟩,⟨Z2647,(R Z6224 u47 47),Z2647,Z2647⟩,⟨Z3727,(R Z7055 u77 77),Z3727,Z3727⟩⟩,⟨⟨(R u16 Z762 16),(R Z4843 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u4 Z1828 4),(R (R Z5455 u91 91) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),Z6502,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z3987 u78 78),Z7242,(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4248 u126 126),Z7567,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z4978 u127 127),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3180 u64 64),Z6746,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4528 u103 103) u112 112),Z7746,(R Z329 u103 103)⟩,⟨Z1326,(R Z5132 u86 86),Z1326,Z1326⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6020 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3547,(R Z6875 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4756 u78 78) u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1571,(R Z5306 u127 127),Z1571,Z1571⟩,⟨(R u120 Z2693 120),(R (R Z6278 u46 46) u77 77),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3778,(R Z7098 u95 95),Z3778,Z3778⟩⟩,⟨⟨Z864,(R (R Z4874 u78 78) u126 126),Z864,Z864⟩,⟨(R u68 Z1864 68),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z6554 u46 46),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩,⟨(R Z4025 u78 78),(R (R Z7287 u46 46) u47 47),(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4304 u124 124),Z7618,(R u68 Z160 68)⟩,⟨Z1155,(R Z5036 u112 112),Z1155,Z1155⟩,⟨(R u106 Z2178 106),(R Z5806 u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3352,(R Z6772 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z366 68),(R Z4614 u126 126),(R (R Z7787 u46 46) u95 95),(R u68 Z366 68)⟩,⟨Z1363,(R Z5166 u86 86),Z1363,Z1363⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6084,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3595,(R (R Z6928 u46 46) u77 77),Z3595,Z3595⟩⟩,⟨⟨Z608,(R (R Z4784 u78 78) u91 91),Z608,Z608⟩,⟨Z1706,(R Z5361 u126 126),Z1706,Z1706⟩,⟨(R u53 Z2736 53),(R Z6392 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3854,(R Z7159 u46 46),Z3854,Z3854⟩⟩,⟨⟨Z935,(R (R Z4895 u78 78) u124 124),Z935,Z935⟩,⟨Z1937,(R (R Z5535 u103 103) u112 112),Z1937,Z1937⟩,⟨(R u121 Z2933 121),Z6606,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z4056,(R (R Z7339 u46 46) u77 77),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4126 u86 86),(R (R Z7385 u47 47) u77 77),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R Z4926 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,(R (R Z5584 u124 124) u126 126),Z1974,Z1974⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6678 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4368 u91 91) u127 127),(R Z7653 u95 95),(R u65 Z202 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z5079 u86 86),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2222,(R Z5856 u127 127),Z2222,Z2222⟩,⟨Z3422,Z6818,Z3422,Z3422⟩⟩,⟨⟨(R Z464 u42 42),(R Z4683 u124 124),(R Z7844 u46 46),(R Z464 u42 42)⟩,⟨Z1472,(R (R Z5215 u91 91) u112 112),Z1472,Z1472⟩,⟨Z2602,(R Z6172 u77 77),Z2602,Z2602⟩,⟨Z3675,Z7009,Z3675,Z3675⟩⟩,⟨⟨(R u16 Z708 16),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1793,(R (R Z5415 u124 124) u126 126),Z1793,Z1793⟩,⟨(R u53 Z2761 53),Z6470,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3885,Z7219,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4184 u86 86) u126 126),(R Z7518 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4957 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u120 Z2068 120),(R (R Z5706 u124 124) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3072,Z6731,Z3072,Z3072⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4490,(R Z7714 u46 46),(R (R Z279 u78 78) u86 86)⟩,⟨Z1300,(R Z5103 u86 86),Z1300,Z1300⟩,⟨Z2241,Z5988,Z2241,Z2241⟩,⟨Z3489,(R Z6845 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4733 u78 78) u86 86),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1518,(R (R Z5261 u103 103) u112 112),Z1518,Z1518⟩,⟨Z2659,(R Z6242 u77 77),Z2659,Z2659⟩,⟨Z3733,(R (R Z7059 u77 77) u95 95),Z3733,Z3733⟩⟩,⟨⟨(R (R u16 Z779 16) u32 32),(R (R Z4850 u78 78) u103 103),(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨(R u4 Z1836 4),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 (R u120 Z2890 120) 128),Z6512,(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩,⟨(R Z3993 u78 78),(R Z7259 u95 95),(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4252 u127 127),Z7576,(R u4 Z143 4)⟩,⟨Z1097,(R Z5000 u126 126),Z1097,Z1097⟩,⟨(R u121 Z2126 121),(R (R Z5745 u103 103) u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6753,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4544 u103 103) u124 124),(R Z7759 u46 46),Z334⟩,⟨Z1334,(R (R Z5137 u86 86) u127 127),Z1334,Z1334⟩,⟨Z2322,Z6034,Z2322,Z2322⟩,⟨Z3566,(R Z6892 u95 95),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4761 u78 78) u86 86) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1576 u32 32),(R (R Z5320 u91 91) u112 112),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u120 Z2705 120),(R Z6288 u77 77),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3789,(R Z7119 u95 95),Z3789,Z3789⟩⟩,⟨⟨Z882,(R Z4878 u78 78),Z882,Z882⟩,⟨(R u53 Z1877 53),(R (R Z5501 u91 91) u126 126),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2917 57),(R Z6570 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z4038 u78 78) u124 124),(R Z7320 u77 77),(R (R Z4038 u78 78) u124 124),(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4314 u91 91),(R Z7634 u95 95),(R u68 Z164 68)⟩,⟨Z1167,Z5042,Z1167,Z1167⟩,⟨(R u106 Z2183 106),(R Z5817 u112 112),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3359,(R (R Z6776 u47 47) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z379 68),Z4627,(R (R Z7794 u47 47) u95 95),(R u68 Z379 68)⟩,⟨Z1398,(R (R (R Z5175 u86 86) u112 112) u124 124),Z1398,Z1398⟩,⟨Z2507,Z6102,Z2507,Z2507⟩,⟨Z3611,Z6960,Z3611,Z3611⟩⟩,⟨⟨Z621,(R Z4791 u78 78),Z621,Z621⟩,⟨(R Z1734 u42 42),(R (R Z5370 u103 103) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2740 117),Z6410,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3861,(R (R Z7167 u46 46) u47 47),Z3861,Z3861⟩⟩,⟨⟨Z942,(R (R (R Z4902 u78 78) u124 124) u127 127),Z942,Z942⟩,⟨Z1952,(R (R Z5541 u103 103) u127 127),Z1952,Z1952⟩,⟨(R u121 Z2937 121),(R Z6620 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4064 u91 91),(R Z7347 u77 77),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4080 u103 103),(R Z7356 u77 77),(R u1 Z7 1)⟩,⟨Z966,(R Z4907 u86 86),Z966,Z966⟩,⟨Z1961,(R Z5559 u112 112),Z1961,Z1961⟩,⟨(R u121 Z2942 121),(R Z6642 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4327 u91 91) u103 103),(R Z7639 u46 46),(R u68 Z169 68)⟩,⟨(R Z1179 u95 95),(R (R Z5055 u124 124) u127 127),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2188 106),(R (R Z5835 u124 124) u126 126),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3378,Z6798,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z398 1),(R Z4649 u112 112),Z7806,(R u1 Z398 1)⟩,⟨(R Z1415 u32 32),(R (R Z5182 u86 86) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6130,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,Z6972,Z3633,Z3633⟩⟩,⟨⟨Z657,(R (R Z4797 u78 78) u126 126),Z657,Z657⟩,⟨(R u106 Z1746 106),(R Z5388 u126 126),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2745 117),Z6430,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3874,(R Z7178 u77 77),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4146 u86 86) u103 103),(R (R Z7393 u46 46) u77 77),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z4936 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1999 u47 47),(R (R Z5661 u103 103) u126 126),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z3001 57),(R Z6694 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z225 u77 77),Z4390,(R Z7674 u46 46),(R Z225 u77 77)⟩,⟨(R u57 Z1244 57),(R (R Z5087 u86 86) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2228,(R (R (R Z5872 u124 124) u126 126) u127 127),Z2228,Z2228⟩,⟨Z3430,(R Z6826 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R Z487 u78 78),(R Z4692 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1497 u77 77) u95 95),(R Z5224 u103 103),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2611,(R Z6200 u95 95),Z2611,Z2611⟩,⟨Z3690,(R Z7027 u46 46),Z3690,Z3690⟩⟩,⟨⟨Z719,(R (R Z4819 u78 78) u112 112),Z719,Z719⟩,⟨Z1815,(R (R Z5428 u91 91) u124 124),Z1815,Z1815⟩,⟨(R u117 Z2785 117),(R Z6480 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z3976 u78 78),Z7228,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4195 u91 91),Z7526,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4965 u91 91) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2097 57),(R (R Z5722 u103 103) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6737,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z301,(R Z4508 u126 126),(R Z7728 u46 46),Z301⟩,⟨Z1313,(R Z5110 u86 86),Z1313,Z1313⟩,⟨(R Z2264 u42 42),Z6002,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3501,(R Z6860 u47 47),Z3501,Z3501⟩⟩,⟨⟨Z546,(R (R Z4748 u78 78) u124 124),Z546,Z546⟩,⟨Z1564,(R Z5283 u126 126),Z1564,Z1564⟩,⟨Z2666,(R Z6256 u77 77),Z2666,Z2666⟩,⟨Z3741,(R (R Z7065 u47 47) u77 77),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R (R Z5481 u91 91) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2898 120),(R Z6534 u95 95),(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨(R (R Z4007 u78 78) u103 103),Z7272,(R (R Z4007 u78 78) u103 103),(R (R Z4007 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4270 u103 103),(R Z7584 u46 46),(R u4 Z150 4)⟩,⟨Z1129,(R (R Z5010 u103 103) u126 126),Z1129,Z1129⟩,⟨(R u106 Z2169 106),(R Z5793 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3319,Z6762,Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4550 u103 103) u127 127),(R Z7771 u95 95),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1339,(R (R (R Z5146 u86 86) u103 103) u126 126),Z1339,Z1339⟩,⟨(R Z2346 u77 77),Z6058,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3582,Z6904,Z3582,Z3582⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4767 u78 78) u86 86) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z5333 u112 112),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R u53 Z2725 53),(R Z6366 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3803,Z7131,Z3803,Z3803⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4884 u78 78) u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1903 117),(R Z5521 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2926 57),(R Z6584 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z4044 u78 78) u126 126),(R (R Z7328 u46 46) u77 77),(R (R Z4044 u78 78) u126 126),(R (R Z4044 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4111 u124 124),(R (R Z7364 u77 77) u95 95),(R u1 Z11 1)⟩,⟨Z970,(R Z4915 u86 86),Z970,Z970⟩,⟨Z1967,(R (R Z5569 u112 112) u124 124),Z1967,Z1967⟩,⟨Z2946,(R Z6658 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4359 u91 91) u124 124),Z7645,(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),(R Z5061 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2210 u47 47),(R (R Z5842 u112 112) u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3390,(R Z6803 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4669 u112 112) u127 127),(R Z7824 u47 47),(R u65 Z427 65)⟩,⟨(R u96 Z1432 96),(R (R (R Z5191 u86 86) u124 124) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2576,Z6150,Z2576,Z2576⟩,⟨Z3641,(R Z6978 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R u16 Z664 16),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u106 Z1755 106),(R Z5395 u126 126),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2750 117),Z6442,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3878,(R Z7183 u77 77),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4167 u86 86),Z7502,(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z4945 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2035,(R Z5678 u126 126),Z2035,Z2035⟩,⟨(R u57 Z3011 57),Z6717,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z249,(R Z4414 u126 126),(R (R Z7682 u46 46) u47 47),Z249⟩,⟨(R u121 Z1270 121),(R (R Z5093 u86 86) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z5964,Z2234,Z2234⟩,⟨Z3456,Z6834,Z3456,Z3456⟩⟩,⟨⟨Z515,(R Z4708 u127 127),Z515,Z515⟩,⟨Z1505,Z5229,Z1505,Z1505⟩,⟨Z2635,Z6214,Z2635,Z2635⟩,⟨Z3719,Z7042,Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z754 u77 77) u80 80) u95 95),(R (R Z4825 u78 78) u127 127),(R (R (R Z754 u77 77) u80 80) u95 95),(R (R (R Z754 u77 77) u80 80) u95 95)⟩,⟨(R u4 Z1822 4),(R (R Z5447 u91 91) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2819 53),Z6494,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R (R Z3980 u78 78) u86 86),Z7232,(R (R Z3980 u78 78) u86 86),(R (R Z3980 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4230,(R Z7549 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4972 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5730 u103 103) u126 126),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6743,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z315,(R Z4520 u103 103),(R (R Z7738 u47 47) u95 95),Z315⟩,⟨Z1319,(R (R Z5127 u86 86) u103 103),Z1319,Z1319⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6014 u46 46),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3540,(R Z6871 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4752 u78 78) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R (R Z5296 u112 112) u126 126),Z1568,Z1568⟩,⟨Z2675,(R Z6272 u77 77),Z2675,Z2675⟩,⟨Z3761,Z7089,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4869 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R (R Z5488 u91 91) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u128 (R u120 Z2902 120) 128),Z6548,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩,⟨(R Z4019 u78 78),(R Z7279 u46 46),(R Z4019 u78 78),(R Z4019 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4286 u112 112),(R (R Z7601 u46 46) u95 95),(R u4 Z156 4)⟩,⟨Z1143,(R Z5027 u126 126),Z1143,Z1143⟩,⟨(R u106 Z2175 106),(R (R Z5801 u112 112) u127 127),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3337,(R Z6768 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4600,(R (R Z7779 u47 47) u95 95),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1347,(R (R Z5163 u86 86) u126 126),Z1347,Z1347⟩,⟨Z2440,Z6078,Z2440,Z2440⟩,⟨Z3589,(R Z6914 u47 47),Z3589,Z3589⟩⟩,⟨⟨Z605,(R (R Z4781 u78 78) u124 124),Z605,Z605⟩,⟨(R u65 Z1689 65),(R Z5352 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),Z6382,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3833,(R (R Z7141 u46 46) u95 95),Z3833,Z3833⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4891 u78 78) u124 124),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1917 117),(R Z5530 u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2930 121),(R Z6594 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R Z4048 u78 78) u127 127),(R (R Z7334 u77 77) u95 95),(R (R Z4048 u78 78) u127 127),(R (R Z4048 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4118 u127 127),(R (R Z7380 u47 47) u77 77),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z4921,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,(R Z5578 u124 124),Z1971,Z1971⟩,⟨(R u57 Z2951 57),Z6666,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4365 u91 91) u127 127),(R Z7649 u47 47),(R u1 Z180 1)⟩,⟨(R u96 Z1213 96),(R Z5074 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2219,(R (R (R Z5851 u112 112) u124 124) u127 127),Z2219,Z2219⟩,⟨Z3417,(R Z6809 u95 95),Z3417,Z3417⟩⟩,⟨⟨Z452,Z4674,(R (R Z7837 u46 46) u47 47),Z452⟩,⟨Z1469,(R Z5207 u127 127),Z1469,Z1469⟩,⟨Z2598,(R Z6160 u47 47),Z2598,Z2598⟩,⟨Z3651,(R Z7004 u95 95),Z3651,Z3651⟩⟩,⟨⟨Z705,(R (R Z4808 u78 78) u91 91),Z705,Z705⟩,⟨Z1787,(R (R Z5401 u112 112) u126 126),Z1787,Z1787⟩,⟨(R u53 Z2758 53),Z6456,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3882,Z7204,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4178 u86 86) u124 124),Z7512,(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z4952 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2053 u56 56),(R (R Z5691 u112 112) u126 126),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3015 57),(R Z6722 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z258,(R Z4470 u103 103),(R Z7693 u46 46),Z258⟩,⟨(R Z1282 u91 91),(R (R (R Z5099 u86 86) u91 91) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2238,Z5982,Z2238,Z2238⟩,⟨Z3472,Z6842,Z3472,Z3472⟩⟩,⟨⟨Z523,(R (R Z4727 u124 124) u127 127),Z523,Z523⟩,⟨Z1509,Z5249,Z1509,Z1509⟩,⟨Z2648,Z6226,Z2648,Z2648⟩,⟨Z3729,(R Z7056 u77 77),Z3729,Z3729⟩⟩,⟨⟨(R u16 Z767 16),(R (R Z4846 u78 78) u124 124),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨(R u4 Z1831 4),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6504,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨(R Z3988 u78 78),(R Z7244 u46 46),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4249 u127 127),Z7568,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,Z4993,Z1090,Z1090⟩,⟨(R u121 Z2121 121),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6748 u77 77),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4530 u103 103),(R Z7751 u47 47),(R Z330 u103 103)⟩,⟨Z1328,(R Z5133 u86 86),Z1328,Z1328⟩,⟨(R (R Z2318 u46 46) u47 47),Z6022,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3548,(R (R Z6878 u46 46) u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R (R Z4757 u78 78) u86 86) u103 103),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1572,(R (R Z5311 u124 124) u127 127),Z1572,Z1572⟩,⟨(R u120 Z2698 120),(R (R Z6280 u46 46) u77 77),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3780,(R Z7104 u47 47),Z3780,Z3780⟩⟩,⟨⟨Z869,(R (R Z4875 u78 78) u127 127),Z869,Z869⟩,⟨Z1865,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1865,Z1865⟩,⟨(R u120 Z2908 120),(R Z6556 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4027 u78 78),(R Z7290 u47 47),(R Z4027 u78 78),(R Z4027 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4306 u126 126),(R Z7620 u47 47),(R u68 Z161 68)⟩,⟨Z1158,(R Z5037 u112 112),Z1158,Z1158⟩,⟨(R u106 Z2180 106),(R (R Z5814 u124 124) u126 126),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3353,(R Z6773 u77 77),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z367 68),(R Z4616 u126 126),(R (R Z7788 u47 47) u95 95),(R u68 Z367 68)⟩,⟨Z1364,(R (R Z5170 u86 86) u126 126),Z1364,Z1364⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z6086 u46 46),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3596,(R (R Z6929 u47 47) u77 77),Z3596,Z3596⟩⟩,⟨⟨Z609,(R Z4785 u78 78),Z609,Z609⟩,⟨Z1712,(R Z5362 u127 127),Z1712,Z1712⟩,⟨(R u117 Z2737 117),Z6394,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3858,(R Z7160 u47 47),Z3858,Z3858⟩⟩,⟨⟨Z938,(R (R Z4896 u78 78) u126 126),Z938,Z938⟩,⟨(R Z1945 u46 46),(R Z5537 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2934 121),Z6610,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z4059,(R (R Z7340 u47 47) u77 77),Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4130 u86 86) u91 91),(R Z7386 u77 77),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z4929,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,(R (R Z5585 u124 124) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2981 121),(R Z6680 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4374,(R Z7654 u95 95),(R u65 Z207 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5081 u86 86) u112 112),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2223,(R (R Z5861 u124 124) u127 127),Z2223,Z2223⟩,⟨Z3424,Z6819,Z3424,Z3424⟩⟩,⟨⟨(R Z466 u42 42),(R Z4686 u126 126),(R (R Z7849 u46 46) u47 47),(R Z466 u42 42)⟩,⟨Z1473,(R (R Z5219 u91 91) u124 124),Z1473,Z1473⟩,⟨Z2607,Z6178,Z2607,Z2607⟩,⟨Z3683,Z7017,Z3683,Z3683⟩⟩,⟨⟨(R u16 Z710 16),(R Z4814 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1799,(R (R Z5416 u124 124) u127 127),Z1799,Z1799⟩,⟨(R u53 Z2762 53),Z6472,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3886,Z7220,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4186 u86 86) u127 127),(R Z7519 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4958 u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u120 Z2072 120),(R (R Z5707 u126 126) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3073 u64 64),(R Z6732 u77 77),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4491,(R Z7715 u47 47),(R (R Z280 u78 78) u86 86)⟩,⟨Z1302,(R (R Z5104 u86 86) u103 103),Z1302,Z1302⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨Z3491,(R Z6850 u95 95),Z3491,Z3491⟩⟩,⟨⟨Z541,(R (R Z4736 u78 78) u91 91),Z541,Z541⟩,⟨Z1519,(R (R Z5265 u103 103) u124 124),Z1519,Z1519⟩,⟨Z2660,(R Z6246 u77 77),Z2660,Z2660⟩,⟨Z3735,(R Z7061 u77 77),Z3735,Z3735⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4851 u78 78) u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u4 Z1837 4),(R (R Z5474 u91 91) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u128 (R u120 Z2893 120) 128),Z6514,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩,⟨(R Z3994 u78 78),(R Z7260 u95 95),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4254 u91 91),Z7578,(R u4 Z144 4)⟩,⟨Z1098,(R Z5001 u127 127),Z1098,Z1098⟩,⟨(R u121 Z2128 121),(R (R (R Z5750 u103 103) u124 124) u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3233 u64 64),(R Z6755 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4545 u103 103) u126 126),(R Z7760 u47 47),(R u4 Z335 4)⟩,⟨Z1335,(R (R Z5139 u86 86) u103 103),Z1335,Z1335⟩,⟨Z2323,(R Z6038 u77 77),Z2323,Z2323⟩,⟨Z3570,Z6894,Z3570,Z3570⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4762 u78 78) u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1643 96),(R Z5322 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2716 u124 124),Z6350,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3795,Z7122,Z3795,Z3795⟩⟩,⟨⟨Z885,(R (R Z4880 u78 78) u124 124),Z885,Z885⟩,⟨(R u53 Z1879 53),(R (R Z5502 u91 91) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2918 57),(R Z6574 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R (R Z4040 u78 78) u124 124),(R Z7321 u77 77),(R (R Z4040 u78 78) u124 124),(R (R Z4040 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4315 u91 91),Z7635,(R u68 Z165 68)⟩,⟨Z1174,(R Z5045 u126 126),Z1174,Z1174⟩,⟨(R u106 Z2184 106),(R Z5818 u112 112),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3372,(R Z6777 u77 77),Z3372,Z3372⟩⟩,⟨⟨(R Z384 u80 80),Z4630,Z7797,(R Z384 u80 80)⟩,⟨Z1403,(R (R (R Z5176 u86 86) u112 112) u126 126),Z1403,Z1403⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6106 u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,Z6965,Z3613,Z3613⟩⟩,⟨⟨Z624,(R (R Z4792 u78 78) u112 112),Z624,Z624⟩,⟨(R Z1736 u42 42),(R (R Z5371 u103 103) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2741 117),(R Z6414 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3862,(R Z7168 u46 46),Z3862,Z3862⟩⟩,⟨⟨Z944,(R (R (R Z4903 u78 78) u126 126) u127 127),Z944,Z944⟩,⟨Z1954,(R Z5552 u112 112),Z1954,Z1954⟩,⟨(R u121 Z2938 121),Z6622,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z4068,(R Z7348 u77 77),Z4068,Z4068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4088,(R Z7357 u77 77),(R u1 Z8 1)⟩,⟨(R Z967 u91 91),(R (R Z4910 u86 86) u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,(R Z5564 u126 126),Z1963,Z1963⟩,⟨(R u121 Z2943 121),(R Z6644 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4328 u91 91) u103 103),Z7641,(R u68 Z170 68)⟩,⟨(R Z1180 u95 95),(R (R Z5056 u126 126) u127 127),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2189,(R (R Z5836 u124 124) u127 127),Z2189,Z2189⟩,⟨Z3382,Z6800,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4665 u112 112) u126 126),(R Z7809 u47 47),(R u65 Z415 65)⟩,⟨(R Z1419 u32 32),(R (R Z5185 u86 86) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6138,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,(R Z6973 u95 95),Z3635,Z3635⟩⟩,⟨⟨Z658,(R (R Z4798 u78 78) u127 127),Z658,Z658⟩,⟨(R u106 Z1749 106),(R Z5389 u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2747 117),(R Z6434 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3875,(R (R Z7179 u77 77) u95 95),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4158 u86 86),Z7490,(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4938,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2001 u47 47),Z5672,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3002 57),(R Z6702 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z236,Z4398,(R Z7675 u47 47),Z236⟩,⟨(R u57 Z1245 57),(R (R Z5088 u86 86) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2230,Z5954,Z2230,Z2230⟩,⟨Z3441,Z6829,Z3441,Z3441⟩⟩,⟨⟨Z493,(R Z4702 u126 126),Z493,Z493⟩,⟨(R Z1498 u77 77),Z5226,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2613,Z6202,Z2613,Z2613⟩,⟨Z3691,(R Z7028 u47 47),Z3691,Z3691⟩⟩,⟨⟨Z722,(R Z4820 u78 78),Z722,Z722⟩,⟨(R Z1816 u103 103),(R (R Z5429 u91 91) u126 126),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2806,(R Z6482 u47 47),Z2806,Z2806⟩,⟨(R (R Z3977 u78 78) u86 86),(R Z7229 u95 95),(R (R Z3977 u78 78) u86 86),(R (R Z3977 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4198,(R Z7527 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),Z4967,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2099 57),(R (R Z5723 u103 103) u126 126),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6738,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z302,(R Z4510 u127 127),(R Z7733 u95 95),Z302⟩,⟨Z1314,(R (R Z5112 u86 86) u124 124),Z1314,Z1314⟩,⟨(R Z2268 u42 42),Z6006,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3505,(R Z6866 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4749 u78 78) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1565,(R Z5285 u112 112),Z1565,Z1565⟩,⟨Z2668,(R Z6262 u77 77),Z2668,Z2668⟩,⟨Z3756,(R Z7066 u77 77),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R (R Z5485 u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u128 (R u120 Z2899 120) 128),Z6538,(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩,⟨(R (R Z4008 u78 78) u103 103),Z7273,(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4271 u103 103),Z7586,(R u4 Z153 4)⟩,⟨Z1134,(R (R Z5011 u103 103) u127 127),Z1134,Z1134⟩,⟨(R u106 Z2171 106),(R Z5794 u126 126),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3321,(R Z6765 u77 77),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4551 u103 103) u127 127),(R (R Z7773 u47 47) u95 95),(R u4 Z346 4)⟩,⟨Z1340,(R (R Z5158 u86 86) u112 112),Z1340,Z1340⟩,⟨(R Z2347 u77 77),Z6062,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3583,(R Z6908 u95 95),Z3583,Z3583⟩⟩,⟨⟨(R Z595 u80 80),(R Z4768 u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1659,(R Z5337 u124 124),Z1659,Z1659⟩,⟨(R u53 Z2726 53),Z6370,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3806,Z7132,Z3806,Z3806⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4886 u78 78) u112 112) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1905 117),Z5523,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2927 57),(R (R Z6586 u46 46) u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R Z4045 u78 78) u127 127),(R (R Z7329 u47 47) u77 77),(R (R Z4045 u78 78) u127 127),(R (R Z4045 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4112 u124 124),(R (R Z7365 u77 77) u95 95),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R (R Z4918 u86 86) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,(R (R Z5570 u112 112) u126 126),Z1968,Z1968⟩,⟨(R u57 Z2947 57),(R Z6660 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4361 u91 91) u126 126),Z7646,(R u68 Z174 68)⟩,⟨(R Z1205 u56 56),(R (R Z5071 u86 86) u126 126),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2212 u47 47),(R (R Z5845 u112 112) u126 126),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3412,Z6806,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4670 u112 112) u127 127),(R (R Z7827 u46 46) u47 47),(R u65 Z428 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5192 u86 86) u126 126) u127 127),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2581,(R Z6154 u46 46),Z2581,Z2581⟩,⟨Z3642,(R Z6983 u95 95),Z3642,Z3642⟩⟩,⟨⟨(R u16 Z666 16),(R (R Z4804 u78 78) u91 91),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1761,(R Z5396 u127 127),Z1761,Z1761⟩,⟨(R u117 Z2751 117),Z6450,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3879,(R (R Z7184 u46 46) u77 77),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4168 u86 86),(R Z7508 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z4949 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2041,(R Z5679 u127 127),Z2041,Z2041⟩,⟨(R u57 Z3012 57),Z6718,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z250,(R Z4416 u126 126),(R Z7688 u95 95),Z250⟩,⟨(R u121 Z1271 121),(R (R Z5094 u86 86) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z5966 u77 77),Z2235,Z2235⟩,⟨Z3469,(R Z6835 u46 46),Z3469,Z3469⟩⟩,⟨⟨Z517,(R (R Z4722 u124 124) u126 126),Z517,Z517⟩,⟨Z1506,(R Z5232 u124 124),Z1506,Z1506⟩,⟨Z2637,(R Z6218 u46 46),Z2637,Z2637⟩,⟨Z3722,Z7046,Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z755 u77 77) u80 80) u95 95),(R Z4840 u78 78),(R (R (R Z755 u77 77) u80 80) u95 95),(R (R (R Z755 u77 77) u80 80) u95 95)⟩,⟨(R u4 Z1825 4),(R (R Z5452 u91 91) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2820 53),(R Z6498 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z3982 u78 78),(R Z7235 u47 47),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4243 u124 124),(R Z7558 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R Z4976 u124 124),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5732 u103 103) u112 112),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6744 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z321,(R Z4522 u103 103),(R Z7739 u95 95),Z321⟩,⟨Z1320,(R Z5129 u86 86),Z1320,Z1320⟩,⟨Z2295,(R Z6016 u46 46),Z2295,Z2295⟩,⟨Z3545,Z6872,Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1569,(R (R Z5297 u112 112) u127 127),Z1569,Z1569⟩,⟨(R Z2689 u56 56),(R Z6274 u77 77),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3762,(R Z7091 u46 46),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z854 65),(R Z4871 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),(R (R Z5489 u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z6550,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩,⟨(R Z4020 u78 78),(R Z7280 u47 47),(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4290,(R (R Z7602 u47 47) u95 95),(R u4 Z157 4)⟩,⟨Z1146,(R Z5033 u124 124),Z1146,Z1146⟩,⟨(R u106 Z2176 106),(R Z5804 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3341,(R Z6769 u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z353 4),Z4604,(R (R Z7783 u46 46) u95 95),(R u4 Z353 4)⟩,⟨Z1349,(R (R Z5164 u86 86) u127 127),Z1349,Z1349⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6080,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3591,(R Z6919 u77 77),Z3591,Z3591⟩⟩,⟨⟨Z606,(R (R Z4782 u78 78) u126 126),Z606,Z606⟩,⟨(R u65 Z1698 65),Z5354,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2731 53),(R Z6386 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3835,(R (R Z7142 u47 47) u95 95),Z3835,Z3835⟩⟩,⟨⟨Z917,(R (R Z4892 u78 78) u126 126),Z917,Z917⟩,⟨Z1924,(R Z5531 u127 127),Z1924,Z1924⟩,⟨(R u121 Z2931 121),(R Z6596 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4052 u86 86),(R Z7337 u77 77),(R Z4052 u86 86),(R Z4052 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4120 u127 127),(R Z7383 u77 77),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R Z4922 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1972,(R Z5579 u126 126),Z1972,Z1972⟩,⟨(R u57 Z2953 57),(R Z6674 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4366 u91 91) u127 127),Z7650,(R u1 Z181 1)⟩,⟨(R u96 Z1216 96),(R Z5076 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2220,(R (R (R Z5852 u112 112) u126 126) u127 127),Z2220,Z2220⟩,⟨Z3418,Z6813,Z3418,Z3418⟩⟩,⟨⟨Z461,Z4676,(R Z7838 u46 46),Z461⟩,⟨Z1470,(R Z5208 u91 91),Z1470,Z1470⟩,⟨Z2600,Z6162,Z2600,Z2600⟩,⟨Z3672,(R (R Z7005 u46 46) u95 95),Z3672,Z3672⟩⟩,⟨⟨(R u16 Z706 16),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1788,(R (R Z5402 u112 112) u127 127),Z1788,Z1788⟩,⟨(R u53 Z2759 53),(R Z6458 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3883,(R Z7212 u47 47),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4182 u86 86) u126 126),(R Z7513 u95 95),Z35⟩,⟨Z1018,(R Z4954 u91 91),Z1018,Z1018⟩,⟨(R Z2055 u56 56),(R (R Z5692 u112 112) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3039 121),Z6724,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4472 u103 103),(R Z7699 u95 95),(R (R Z275 u78 78) u86 86)⟩,⟨Z1288,(R (R (R Z5100 u86 86) u91 91) u126 126),Z1288,Z1288⟩,⟨Z2239,Z5984,Z2239,Z2239⟩,⟨Z3473,Z6843,Z3473,Z3473⟩⟩,⟨⟨Z526,(R (R Z4730 u126 126) u127 127),Z526,Z526⟩,⟨Z1510,(R Z5251 u112 112),Z1510,Z1510⟩,⟨Z2649,Z6228,Z2649,Z2649⟩,⟨Z3730,(R Z7057 u77 77),Z3730,Z3730⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z4847 u78 78) u126 126),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u4 Z1833 4),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6506,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨(R (R Z3991 u78 78) u91 91),(R Z7248 u95 95),(R (R Z3991 u78 78) u91 91),(R (R Z3991 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4250 u127 127),(R Z7574 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R Z4995 u112 112),Z1093,Z1093⟩,⟨(R u121 Z2123 121),(R (R Z5740 u103 103) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6751,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4534 u103 103),(R Z7755 u46 46),(R Z332 u103 103)⟩,⟨Z1329,(R (R Z5135 u86 86) u124 124),Z1329,Z1329⟩,⟨(R (R Z2319 u46 46) u47 47),Z6024,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3550,Z6887,Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4759 u78 78) u86 86),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1573,(R (R Z5312 u126 126) u127 127),Z1573,Z1573⟩,⟨(R u120 Z2699 120),(R (R Z6284 u47 47) u77 77),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3784,Z7108,Z3784,Z3784⟩⟩,⟨⟨Z871,(R (R Z4876 u78 78) u112 112),Z871,Z871⟩,⟨Z1871,(R Z5494 u91 91),Z1871,Z1871⟩,⟨(R u57 Z2914 57),(R Z6558 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z4028 u78 78),(R (R Z7316 u46 46) u77 77),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4308 u126 126),(R Z7624 u47 47),(R u68 Z162 68)⟩,⟨Z1161,(R (R Z5040 u112 112) u126 126),Z1161,Z1161⟩,⟨(R u106 Z2181 106),(R (R Z5815 u124 124) u127 127),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3355,(R Z6774 u77 77),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z372 68),(R Z4622 u112 112),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 Z372 68)⟩,⟨Z1365,(R (R Z5172 u86 86) u112 112),Z1365,Z1365⟩,⟨(R u16 Z2472 16),(R Z6088 u46 46),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3609,Z6949,Z3609,Z3609⟩⟩,⟨⟨Z615,(R Z4787 u78 78),Z615,Z615⟩,⟨Z1718,(R Z5364 u103 103),Z1718,Z1718⟩,⟨(R u117 Z2738 117),Z6402,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3859,(R Z7163 u46 46),Z3859,Z3859⟩⟩,⟨⟨Z940,(R (R Z4897 u78 78) u127 127),Z940,Z940⟩,⟨(R Z1948 u46 46),(R (R Z5539 u103 103) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2935 121),(R Z6614 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z4060,(R Z7343 u77 77),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4134 u86 86),(R (R Z7388 u46 46) u77 77),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z4930 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,(R (R Z5586 u126 126) u127 127),Z1976,Z1976⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6682,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4378 u103 103),(R (R Z7656 u46 46) u95 95),(R u65 Z208 65)⟩,⟨Z1235,(R Z5082 u86 86),Z1235,Z1235⟩,⟨Z2224,(R (R Z5866 u124 124) u126 126),Z2224,Z2224⟩,⟨Z3425,Z6823,Z3425,Z3425⟩⟩,⟨⟨(R u106 Z470 106),(R Z4688 u126 126),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1478,(R (R Z5220 u91 91) u126 126),Z1478,Z1478⟩,⟨Z2608,Z6181,Z2608,Z2608⟩,⟨Z3684,Z7020,Z3684,Z3684⟩⟩,⟨⟨(R u16 Z711 16),(R (R Z4815 u78 78) u103 103),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1805,(R (R Z5417 u126 126) u127 127),Z1805,Z1805⟩,⟨(R u53 Z2763 53),Z6474,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3907,Z7221,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4187 u86 86) u127 127),Z7520,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4959 u91 91) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5718 u103 103) u112 112),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R Z3074 u64 64),Z6734,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z281,Z4496,(R Z7720 u47 47),Z281⟩,⟨Z1305,(R Z5106 u86 86),Z1305,Z1305⟩,⟨Z2248,Z5992,Z2248,Z2248⟩,⟨Z3495,(R Z6851 u95 95),Z3495,Z3495⟩⟩,⟨⟨(R Z543 u91 91),(R Z4737 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1520,(R (R Z5266 u103 103) u126 126),Z1520,Z1520⟩,⟨Z2661,(R Z6250 u77 77),Z2661,Z2661⟩,⟨Z3737,(R Z7062 u77 77),Z3737,Z3737⟩⟩,⟨⟨(R (R u16 Z783 16) u32 32),(R (R (R Z4852 u78 78) u103 103) u112 112),(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨(R u4 Z1838 4),(R (R Z5478 u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u128 (R u120 Z2894 120) 128),Z6516,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩,⟨(R Z3995 u78 78),(R (R Z7261 u46 46) u95 95),(R Z3995 u78 78),(R Z3995 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4266,(R Z7579 u95 95),(R u4 Z145 4)⟩,⟨Z1100,(R (R Z5005 u103 103) u112 112),Z1100,Z1100⟩,⟨(R u106 Z2164 106),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6759,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4546 u103 103) u126 126),(R (R Z7763 u46 46) u47 47),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1336,(R (R (R Z5141 u86 86) u103 103) u112 112),Z1336,Z1336⟩,⟨Z2332,Z6046,Z2332,Z2332⟩,⟨Z3574,(R Z6898 u47 47),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4763 u78 78) u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5324 u91 91) u124 124),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2721 53),Z6354,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3799,Z7123,Z3799,Z3799⟩⟩,⟨⟨Z888,(R (R Z4881 u78 78) u126 126),Z888,Z888⟩,⟨(R u53 Z1885 53),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2920 57),(R Z6578 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R (R Z4041 u78 78) u126 126),(R Z7322 u77 77),(R (R Z4041 u78 78) u126 126),(R (R Z4041 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4322 u91 91),Z7636,(R u68 Z166 68)⟩,⟨(R Z1176 u95 95),(R Z5046 u127 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2185 106),(R (R Z5821 u112 112) u126 126),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3373,Z6795,Z3373,Z3373⟩⟩,⟨⟨Z387,(R Z4638 u124 124),Z7798,Z387⟩,⟨Z1404,(R (R (R Z5177 u86 86) u112 112) u127 127),Z1404,Z1404⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6114,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3620,Z6966,Z3620,Z3620⟩⟩,⟨⟨(R u16 Z653 16),(R Z4793 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1738 u42 42),(R (R Z5372 u103 103) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2742 117),Z6418,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3866,(R Z7175 u77 77),Z3866,Z3866⟩⟩,⟨⟨Z950,(R Z4904 u86 86),Z950,Z950⟩,⟨Z1955,(R Z5556 u124 124),Z1955,Z1955⟩,⟨(R u121 Z2939 121),Z6630,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z4075,(R (R Z7349 u46 46) u77 77),Z4075,Z4075⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4095 u112 112),(R (R Z7358 u46 46) u77 77),(R u1 Z9 1)⟩,⟨(R Z968 u91 91),(R Z4913 u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1965,(R Z5565 u127 127),Z1965,Z1965⟩,⟨(R u121 Z2944 121),Z6646,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4338 u91 91),(R Z7643 u95 95),(R u68 Z171 68)⟩,⟨(R Z1181 u95 95),(R (R Z5058 u86 86) u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2191,(R (R Z5837 u126 126) u127 127),Z2191,Z2191⟩,⟨Z3384,Z6801,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4666 u112 112) u126 126),Z7810,(R u65 Z421 65)⟩,⟨(R Z1420 u32 32),(R (R Z5186 u86 86) u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6142,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3637,Z6975,Z3637,Z3637⟩⟩,⟨⟨Z660,(R (R Z4799 u78 78) u91 91),Z660,Z660⟩,⟨Z1750,Z5391,Z1750,Z1750⟩,⟨(R u117 Z2748 117),(R Z6438 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3876,(R Z7181 u77 77),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4162 u86 86) u112 112),Z7499,(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z4940,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,(R Z5673 u112 112),Z2030,Z2030⟩,⟨(R u57 Z3003 57),Z6713,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z238,Z4399,(R Z7678 u46 46),Z238⟩,⟨(R u57 Z1248 57),(R (R Z5090 u86 86) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,Z5958,Z2232,Z2232⟩,⟨Z3443,(R Z6830 u95 95),Z3443,Z3443⟩⟩,⟨⟨Z512,(R Z4704 u126 126),Z512,Z512⟩,⟨(R (R Z1499 u77 77) u95 95),Z5227,(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨Z2623,Z6206,Z2623,Z2623⟩,⟨Z3692,(R (R Z7031 u46 46) u47 47),Z3692,Z3692⟩⟩,⟨⟨Z749,(R (R Z4823 u78 78) u124 124),Z749,Z749⟩,⟨(R Z1817 u103 103),(R (R Z5430 u91 91) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2817 53),(R Z6484 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z3978 u78 78) u86 86),Z7230,(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨Z88,Z4199,(R Z7528 u47 47),Z88⟩,⟨(R u117 Z1067 117),(R Z4968 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2100 57),(R (R Z5724 u103 103) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6739 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z303,(R Z4512 u127 127),(R Z7735 u95 95),Z303⟩,⟨Z1316,(R (R Z5113 u86 86) u126 126),Z1316,Z1316⟩,⟨(R u106 Z2270 106),Z6010,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3527,Z6869,Z3527,Z3527⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4750 u78 78) u127 127),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1566,(R Z5290 u126 126),Z1566,Z1566⟩,⟨Z2669,(R Z6266 u77 77),Z2669,Z2669⟩,⟨Z3758,Z7083,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R (R Z5486 u91 91) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 (R u120 Z2900 120) 128),Z6542,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩,⟨(R Z4015 u78 78),(R Z7274 u46 46),(R Z4015 u78 78),(R Z4015 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4272 u103 103),(R Z7588 u95 95),(R u4 Z154 4)⟩,⟨Z1135,(R Z5022 u112 112),Z1135,Z1135⟩,⟨(R u106 Z2173 106),(R Z5795 u127 127),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3323,(R Z6766 u77 77),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4552 u103 103) u127 127),(R Z7777 u95 95),(R u4 Z347 4)⟩,⟨Z1342,(R Z5159 u86 86),Z1342,Z1342⟩,⟨(R u106 Z2379 106),Z6070,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3585,Z6910,Z3585,Z3585⟩⟩,⟨⟨Z602,(R (R Z4769 u78 78) u91 91),Z602,Z602⟩,⟨(R u1 Z1663 1),(R Z5338 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2727 53),Z6374,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3823,(R Z7133 u46 46),Z3823,Z3823⟩⟩,⟨⟨Z914,(R (R (R Z4887 u78 78) u112 112) u126 126),Z914,Z914⟩,⟨(R u117 Z1907 117),(R Z5525 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2928 57),(R (R Z6588 u46 46) u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z4046 u78 78) u127 127),(R Z7332 u77 77),(R (R Z4046 u78 78) u127 127),(R (R Z4046 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4113 u126 126),(R (R (R Z7366 u46 46) u77 77) u95 95),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R (R Z4919 u86 86) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1969,(R (R Z5571 u112 112) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2948 57),(R Z6662 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z175,(R (R Z4362 u91 91) u126 126),Z7647,Z175⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5072 u86 86) u127 127),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2214 u47 47),(R (R Z5846 u112 112) u127 127),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3413,Z6807,Z3413,Z3413⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4671 u112 112) u127 127),(R Z7834 u47 47),(R Z436 u77 77)⟩,⟨Z1447,(R Z5201 u112 112),Z1447,Z1447⟩,⟨Z2582,(R Z6156 u46 46),Z2582,Z2582⟩,⟨Z3644,Z6985,Z3644,Z3644⟩⟩,⟨⟨Z669,(R (R Z4805 u78 78) u91 91),Z669,Z669⟩,⟨Z1765,(R Z5397 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2752 117),Z6453,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3880,(R (R Z7185 u47 47) u77 77),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u86 86),(R Z7509 u47 47),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z4950 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2045,(R Z5687 u112 112),Z2045,Z2045⟩,⟨(R u57 Z3013 57),Z6719,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z251,(R Z4418 u127 127),Z7691,Z251⟩,⟨(R u121 Z1279 121),(R (R (R Z5095 u86 86) u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z5974,Z2236,Z2236⟩,⟨Z3470,(R Z6836 u47 47),Z3470,Z3470⟩⟩,⟨⟨Z518,(R (R Z4724 u124 124) u126 126),Z518,Z518⟩,⟨Z1507,(R Z5233 u126 126),Z1507,Z1507⟩,⟨Z2639,(R Z6222 u47 47),Z2639,Z2639⟩,⟨Z3725,Z7051,Z3725,Z3725⟩⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R (R Z4842 u78 78) u112 112),(R (R Z757 u77 77) u95 95),(R (R Z757 u77 77) u95 95)⟩,⟨(R u4 Z1827 4),(R (R Z5453 u91 91) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2821 53),(R Z6500 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z3986 u78 78),Z7238,(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4246 u126 126),(R (R Z7561 u46 46) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R Z4977 u126 126),Z1087,Z1087⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6745 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z328,(R (R Z4526 u103 103) u112 112),(R Z7745 u47 47),Z328⟩,⟨Z1322,(R (R Z5131 u86 86) u112 112),Z1322,Z1322⟩,⟨Z2313,(R Z6018 u47 47),Z2313,Z2313⟩,⟨Z3546,(R Z6874 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4754 u78 78) u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1570,(R Z5302 u127 127),Z1570,Z1570⟩,⟨Z2690,(R Z6276 u77 77),Z2690,Z2690⟩,⟨Z3763,(R Z7092 u47 47),Z3763,Z3763⟩⟩,⟨⟨Z859,(R (R Z4873 u78 78) u124 124),Z859,Z859⟩,⟨(R u68 Z1863 68),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2904 120),Z6552,(R u120 Z2904 120),(R u120 Z2904 120)⟩,⟨(R (R Z4024 u78 78) u112 112),(R Z7284 u47 47),(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4302 u124 124),(R Z7615 u47 47),(R u4 Z158 4)⟩,⟨Z1151,(R Z5035 u127 127),Z1151,Z1151⟩,⟨(R u106 Z2177 106),(R Z5805 u126 126),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3351,(R (R Z6770 u77 77) u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z361 68),(R Z4612 u124 124),(R (R Z7784 u47 47) u95 95),(R u68 Z361 68)⟩,⟨Z1358,(R (R Z5165 u86 86) u112 112),Z1358,Z1358⟩,⟨(R (R Z2450 u112 112) u127 127),Z6082,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3594,(R (R Z6923 u77 77) u95 95),Z3594,Z3594⟩⟩,⟨⟨Z607,(R (R Z4783 u78 78) u127 127),Z607,Z607⟩,⟨(R u65 Z1700 65),(R Z5360 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),(R Z6390 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3837,(R Z7155 u47 47),Z3837,Z3837⟩⟩,⟨⟨Z926,(R (R Z4893 u78 78) u127 127),Z926,Z926⟩,⟨Z1931,(R Z5533 u103 103),Z1931,Z1931⟩,⟨(R u121 Z2932 121),Z6602,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z4053,(R Z7338 u77 77),Z4053,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4122 u86 86),(R (R Z7384 u46 46) u77 77),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z4923,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,(R Z5580 u127 127),Z1973,Z1973⟩,⟨(R u57 Z2955 57),(R Z6676 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4367 u91 91) u127 127),(R Z7652 u95 95),(R u1 Z186 1)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5077 u86 86) u103 103),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2221,(R Z5854 u124 124),Z2221,Z2221⟩,⟨Z3420,(R Z6815 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R Z462 u42 42),(R Z4682 u124 124),(R (R Z7843 u46 46) u47 47),(R Z462 u42 42)⟩,⟨Z1471,(R (R Z5211 u91 91) u103 103),Z1471,Z1471⟩,⟨Z2601,(R Z6170 u77 77),Z2601,Z2601⟩,⟨Z3674,(R (R Z7006 u47 47) u95 95),Z3674,Z3674⟩⟩,⟨⟨(R u16 Z707 16),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1789,(R Z5411 u127 127),Z1789,Z1789⟩,⟨(R u53 Z2760 53),Z6462,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3884,Z7217,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4183 u86 86) u126 126),Z7516,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R Z4955 u91 91) u103 103),Z1023,Z1023⟩,⟨(R Z2056 u56 56),(R (R Z5705 u124 124) u126 126),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6725,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4488 u112 112),(R (R Z7702 u47 47) u95 95),(R Z277 u86 86)⟩,⟨Z1299,(R (R (R Z5101 u86 86) u91 91) u127 127),Z1299,Z1299⟩,⟨Z2240,Z5986,Z2240,Z2240⟩,⟨Z3475,(R Z6844 u46 46),Z3475,Z3475⟩⟩,⟨⟨Z532,(R (R Z4732 u126 126) u127 127),Z532,Z532⟩,⟨Z1517,(R Z5259 u103 103),Z1517,Z1517⟩,⟨Z2658,(R Z6238 u77 77),Z2658,Z2658⟩,⟨Z3732,(R Z7058 u77 77),Z3732,Z3732⟩⟩,⟨⟨(R u16 Z773 16),(R (R Z4848 u78 78) u127 127),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u4 Z1834 4),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2845 117),Z6510,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7253 u46 46),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4251 u127 127),(R Z7575 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,(R Z4999 u124 124),Z1095,Z1095⟩,⟨(R u121 Z2125 121),(R (R Z5741 u103 103) u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3183 u46 46),Z6752,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4542 u103 103) u124 124),(R Z7756 u47 47),(R Z333 u103 103)⟩,⟨Z1331,(R (R Z5136 u86 86) u126 126),Z1331,Z1331⟩,⟨(R Z2320 u46 46),Z6030,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3564,Z6888,Z3564,Z3564⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4760 u78 78) u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1574 u32 32),(R Z5313 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u120 Z2704 120),(R Z6286 u77 77),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3787,(R Z7115 u47 47),Z3787,Z3787⟩⟩,⟨⟨Z873,(R Z4877 u78 78),Z873,Z873⟩,⟨(R u53 Z1874 53),(R (R Z5498 u91 91) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2916 57),Z6562,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z4032 u78 78),(R (R Z7317 u47 47) u77 77),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4310 u127 127),Z7633,(R u68 Z163 68)⟩,⟨Z1165,(R (R Z5041 u112 112) u127 127),Z1165,Z1165⟩,⟨(R u106 Z2182 106),(R (R Z5816 u126 126) u127 127),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3357,(R (R Z6775 u46 46) u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z373 68),Z4626,(R (R Z7792 u46 46) u95 95),(R u68 Z373 68)⟩,⟨Z1394,(R (R Z5173 u86 86) u112 112),Z1394,Z1394⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6094,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3610,Z6952,Z3610,Z3610⟩⟩,⟨⟨Z620,(R (R Z4788 u78 78) u103 103),Z620,Z620⟩,⟨Z1724,(R (R Z5366 u103 103) u112 112),Z1724,Z1724⟩,⟨(R u117 Z2739 117),Z6406,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3860,(R Z7164 u47 47),Z3860,Z3860⟩⟩,⟨⟨Z941,(R (R (R Z4901 u78 78) u124 124) u126 126),Z941,Z941⟩,⟨(R Z1949 u46 46),(R (R Z5540 u103 103) u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2936 121),(R Z6618 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4063 u91 91),(R (R Z7344 u77 77) u95 95),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4142 u86 86),(R (R Z7389 u47 47) u77 77),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z4934 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,(R Z5654 u103 103),Z1984,Z1984⟩,⟨Z2999,(R (R Z6690 u46 46) u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z213 65),(R Z4379 u103 103),(R (R Z7657 u47 47) u95 95),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),(R (R Z5085 u86 86) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R (R Z5867 u124 124) u127 127),Z2225,Z2225⟩,⟨Z3427,Z6824,Z3427,Z3427⟩⟩,⟨⟨(R u106 Z476 106),(R Z4690 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1495 u95 95),(R (R Z5221 u91 91) u127 127),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2609,Z6182,Z2609,Z2609⟩,⟨Z3686,(R Z7023 u46 46),Z3686,Z3686⟩⟩,⟨⟨(R u16 Z713 16),(R Z4817 u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1813 u103 103),(R (R Z5420 u91 91) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6476,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨(R Z3931 u103 103),(R Z7224 u47 47),(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4190,(R Z7522 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4963 u91 91) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R Z5719 u103 103),Z2083,Z2083⟩,⟨(R Z3075 u64 64),Z6735,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z289,(R Z4502 u124 124),(R Z7724 u47 47),Z289⟩,⟨Z1310,(R (R Z5108 u86 86) u112 112),Z1310,Z1310⟩,⟨Z2259,(R Z5994 u95 95),Z2259,Z2259⟩,⟨Z3498,(R (R Z6852 u46 46) u95 95),Z3498,Z3498⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4740 u78 78) u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1527 96),(R Z5278 u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2662,(R Z6252 u77 77),Z2662,Z2662⟩,⟨Z3738,(R Z7063 u77 77),Z3738,Z3738⟩⟩,⟨⟨(R (R u16 Z784 16) u32 32),(R (R Z4853 u78 78) u103 103),(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨(R u68 Z1848 68),(R (R Z5479 u91 91) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 (R u120 Z2896 120) 128),(R Z6518 u46 46),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩,⟨(R Z3996 u78 78),(R (R Z7262 u47 47) u95 95),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4268,Z7582,(R u4 Z146 4)⟩,⟨Z1101,(R Z5006 u103 103),Z1101,Z1101⟩,⟨(R u106 Z2166 106),(R (R (R Z5752 u103 103) u126 126) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6760 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4547 u103 103) u126 126),(R Z7764 u46 46),(R u4 Z340 4)⟩,⟨Z1337,(R (R Z5142 u86 86) u103 103),Z1337,Z1337⟩,⟨(R Z2344 u77 77),Z6050,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3575,(R Z6901 u77 77),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4765 u78 78) u86 86) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5325 u91 91) u126 126),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2722 53),Z6358,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3800,(R Z7124 u46 46),Z3800,Z3800⟩⟩,⟨⟨Z899,(R (R Z4882 u78 78) u127 127),Z899,Z899⟩,⟨(R u53 Z1888 53),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2921 57),(R Z6580 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R (R Z4042 u78 78) u126 126),(R (R Z7323 u77 77) u95 95),(R (R Z4042 u78 78) u126 126),(R (R Z4042 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4323 u91 91),Z7637,(R u68 Z167 68)⟩,⟨(R Z1177 u95 95),(R Z5049 u126 126),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2186 106),(R (R Z5822 u112 112) u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3375,Z6796,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z389 1),(R Z4642 u126 126),Z7801,(R u1 Z389 1)⟩,⟨Z1409,(R (R Z5180 u86 86) u124 124),Z1409,Z1409⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6118,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3625,(R Z6967 u46 46),Z3625,Z3625⟩⟩,⟨⟨(R u16 Z654 16),(R Z4794 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u106 Z1740 106),(R Z5383 u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2743 117),Z6422,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3868,(R Z7176 u77 77),Z3868,Z3868⟩⟩,⟨⟨Z956,(R Z4905 u86 86),Z956,Z956⟩,⟨Z1957,(R Z5557 u126 126),Z1957,Z1957⟩,⟨(R u121 Z2940 121),Z6634,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z4076,(R (R Z7350 u47 47) u77 77),Z4076,Z4076⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28419 ok28419)
