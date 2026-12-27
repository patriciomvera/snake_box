import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s18836 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138553766936676) (lf 155659) (lf 155659)) (node (lf 105015105904807) (lf 127558584336488) (lf 105015105904807) (lf 105015105904807)) (lf 188022394642502) (lf 25636626494)) (node (node (lf 11476787339) (lf 1144050653250650166) (lf 11476787339) (lf 11476787339)) (node (lf 16711622825) (lf 82473304375316) (lf 16711622825) (lf 16711622825)) (lf 193520556769360) (lf 3342663)) (node (node (lf 1253401) (lf 1022398488803180558) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 14899429402) (lf 1613893) (lf 1613893)) (lf 136905372803273) (lf 16912449541)) (node (node (lf 1035923583082487942) (lf 1022420480512458788) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854109071898132676) (lf 127555966140476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9372026984762097385646) (lf 12080283700))) (node (node (node (lf 1335443) (lf 1116988373153005614) (lf 1335443) (lf 1335443)) (node (lf 11879702697) (lf 5903651734897633214476) (lf 11879702697) (lf 11879702697)) (lf 9076770979996205891734) (lf 3326217)) (node (node (lf 1140973581) (lf 113255738146894) (lf 1140973581) (lf 1140973581)) (node (lf 9224218816401005428890) (lf 101165002326036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1013431976714698912) (lf 3539291)) (node (node (lf 12416393365) (lf 1022420479438716948) (lf 12416393365) (lf 12416393365)) (node (lf 8486430125394151096454) (lf 14765293604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941731) (lf 138547391594550)) (node (node (lf 15637749927) (lf 138003608813606) (lf 15637749927) (lf 15637749927)) (node (lf 131406606508239) (lf 122060556337232) (lf 131406606508239) (lf 131406606508239)) (lf 2023651) (lf 16643981366))) (node (node (node (lf 1171591) (lf 9371981913024715604014) (lf 1171591) (lf 1171591)) (node (lf 1482805) (lf 990900779068473356) (lf 1482805) (lf 1482805)) (lf 136903762043033) (lf 3178789)) (node (node (lf 14026940557) (lf 1117010363385856086) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705591) (lf 91269531746326) (lf 69823216705591) (lf 69823216705591)) (lf 1612349146718330950) (lf 3252619)) (node (node (lf 4093911067) (lf 124809469149206) (lf 4093911067) (lf 4093911067)) (node (lf 14027399367) (lf 103365904662576) (lf 14027399367) (lf 14027399367)) (lf 7315693645) (lf 1080981567373705302)) (node (node (lf 12550758539) (lf 1022431476971077688) (lf 12550758539) (lf 12550758539)) (lf 62127843434569) (lf 827477) (lf 131955086458956))) (node (node (node (lf 1384581) (lf 8855464075059188760628) (lf 1384581) (lf 1384581)) (node (lf 846777897163456660) (lf 990883187016384526) (lf 846777897163456660) (lf 846777897163456660)) (lf 16913268957) (lf 3359035)) (node (node (lf 14161240211) (lf 1022399588180606988) (lf 14161240211) (lf 14161240211)) (node (lf 12685090977) (lf 87971265249306) (lf 12685090977) (lf 12685090977)) (lf 62129454243913) (lf 1105925)) (node (node (lf 12013838499) (lf 1022408385615937568) (lf 12013838499) (lf 12013838499)) (node (lf 13893197963) (lf 14765457464) (lf 13893197963) (lf 13893197963)) (lf 8523735143) (lf 1135043454465704056)) (node (node (lf 1062952877965000844) (lf 124809335324742) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 132505178579089) (lf 136905708208312) (lf 17046683732)))) (node (node (node (node (lf 548899) (lf 138553901154406) (lf 548899) (lf 548899)) (node (lf 8781505959783715651750) (lf 1859806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311441748119) (lf 1148555360443678942)) (node (node (lf 5167521805) (lf 1116994970223018042) (lf 5167521805) (lf 5167521805)) (node (lf 34638710399003) (lf 8559982885914686996500) (lf 34638710399003) (lf 34638710399003)) (lf 123710025212121) (lf 3457359)) (node (node (lf 5972893719) (lf 124809334865934) (lf 5972893719) (lf 5972893719)) (node (lf 97926681115941660810297348) (lf 999902482107170848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8855486620552901755048) (lf 17046757502)) (node (node (lf 3288670247) (lf 124809335046180) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 14899724350) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577312605488510992464) (lf 131953475846196))) (node (node (node (lf 106501) (lf 9150422825756193669166) (lf 106501) (lf 106501)) (node (lf 16174686377) (lf 84671790792716) (lf 16174686377) (lf 16174686377)) (lf 53332287348821) (lf 3178773)) (node (node (lf 2214731789) (lf 1026938369496236116) (lf 2214731789) (lf 2214731789)) (node (lf 68723570860085) (lf 8560136008302017871892) (lf 68723570860085) (lf 68723570860085)) (lf 1892579) (lf 3473761)) (node (node (lf 14564139161) (lf 124809334915092) (lf 14564139161) (lf 14564139161)) (node (lf 1646665) (lf 990893084231794726) (lf 1646665) (lf 1646665)) (lf 1958115) (lf 1135019265344110668)) (node (node (lf 12416589993) (lf 1022418282294476848) (lf 12416589993) (lf 12416589993)) (node (lf 122609439694991) (lf 14765719640) (lf 122609439694991) (lf 122609439694991)) (lf 2056403) (lf 12482936890))) (node (node (node (lf 139271) (lf 1144013269854765108) (lf 139271) (lf 139271)) (node (lf 33538661720085) (lf 14765096972) (lf 33538661720085) (lf 33538661720085)) (lf 1008925627905540248) (lf 3227943)) (node (node (lf 1204243) (lf 1035953265466703962) (lf 1204243) (lf 1204243)) (node (lf 12819325103) (lf 101165136543766) (lf 12819325103) (lf 12819325103)) (lf 131407277777063) (lf 3375485)) (node (node (lf 2214764557) (lf 16845553686) (lf 2214764557) (lf 2214764557)) (node (lf 14564270277) (lf 108863462883376) (lf 14564270277) (lf 14564270277)) (lf 1974509) (lf 1026943869403299936)) (node (node (lf 12684976269) (lf 15235219512) (lf 12684976269) (lf 12684976269)) (lf 62128917192777) (lf 16712130791) (lf 125358150811726))) (node (node (node (lf 1646737) (lf 9150666023434607001652) (lf 1646737) (lf 1646737)) (node (lf 34638307581975) (lf 101164599672846) (lf 34638307581975) (lf 34638307581975)) (lf 123710025162959) (lf 3522875)) (node (node (lf 810731505810817156) (lf 1022408384273760268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104466222612640) (lf 101165404979226) (lf 104466222612640) (lf 104466222612640)) (lf 62129454227529) (lf 1105974)) (node (node (lf 12148056227) (lf 1022421579755667488) (lf 12148056227) (lf 12148056227)) (node (lf 12249124497688531386436) (lf 104466221613116) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8523735087) (lf 113261375242286)) (node (node (lf 34637904994343) (lf 16845946950) (lf 34637904994343) (lf 34637904994343)) (lf 8265082710607389065360) (lf 2089211) (lf 15033172058)))) (node (node (node (node (lf 1335429) (lf 138555109113976) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 5903624713299868942348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 135804250415303) (lf 3195139)) (node (node (lf 9961448974183116652550) (lf 9298239979323086733370) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1414164371814563866) (lf 999887088138846228) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123710025179297) (lf 3178841)) (node (node (lf 3825475609) (lf 16845488142) (lf 3825475609) (lf 3825475609)) (node (lf 1026930679425286276) (lf 14765260832) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 909421) (lf 1026916381478387758)) (node (node (lf 3825541157) (lf 1022413883576811558) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551622) (lf 118760409858116) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 132507191877809) (lf 12482723894))) (node (node (node (lf 1155205) (lf 1135002771931168814) (lf 1155205) (lf 1155205)) (node (lf 16174686377) (lf 87970325725196) (lf 16174686377) (lf 16174686377)) (lf 66526426865737) (lf 3162391)) (node (node (lf 5436088337) (lf 136347495645268) (lf 5436088337) (lf 5436088337)) (node (lf 1548475) (lf 104463537258516) (lf 1548475) (lf 1548475)) (lf 130307766132933) (lf 3342697)) (node (node (lf 102264984453258) (lf 1022405086409916438) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047028807) (lf 103365233573926) (lf 7047028807) (lf 7047028807)) (lf 1859787) (lf 125353386082388)) (node (node (lf 3959775243) (lf 1022435874480783408) (lf 3959775243) (lf 3959775243)) (node (lf 8191291231262545068174) (lf 15571075176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1126035161941164210) (lf 126456320278586))) (node (node (node (lf 598057) (lf 9298086853637220974644) (lf 598057) (lf 598057)) (node (lf 103916265447589) (lf 7010429358823966933006) (lf 103916265447589) (lf 103916265447589)) (lf 1117015867454455960) (lf 3440943)) (node (node (lf 10134659219) (lf 9298194966416557129828) (lf 10134659219) (lf 10134659219)) (node (lf 139650796044462) (lf 103364159832086) (lf 139650796044462) (lf 139650796044462)) (lf 9076870068535266394310) (lf 3539325)) (node (node (lf 1318945) (lf 1022420479841370138) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 14765391920) (lf 15638143177) (lf 15638143177)) (lf 16980484301) (lf 1080989263820882020)) (node (node (lf 12685025421) (lf 138003474776124) (lf 12685025421) (lf 12685025421)) (lf 132505178595533) (lf 16577781975) (lf 14362001492))) (node (node (node (lf 7379454317793767374980) (lf 1135009369000722486) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11511025036863824265240) (lf 104463134605326) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1144037465621446862) (lf 3178821)) (node (node (lf 98966248267908) (lf 1022425976460066828) (lf 98966248267908) (lf 98966248267908)) (node (lf 1597507) (lf 999903581216161818) (lf 1597507) (lf 1597507)) (lf 132506789404901) (lf 1106004)) (node (node (lf 1368103) (lf 1022435873407041568) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 108864268189756) (lf 121510062301381) (lf 121510062301381)) (lf 16175194319) (lf 126455514972206)) (node (node (lf 91277957943850287122169894) (lf 1044959922079203408) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8855446076609772716176) (lf 139105000063196) (lf 16912449626)))) (node (node (node (node (lf 1597575) (lf 810743596075876398) (lf 1597575) (lf 1597575)) (node (lf 1369155862660448272) (lf 999880490532110348) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 122609976533143) (lf 3211529)) (node (node (lf 927820697673220230) (lf 1135019264605585484) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816351084699) (lf 990883187419037716) (lf 102816351084699) (lf 102816351084699)) (lf 123709890896033) (lf 3391835)) (node (node (lf 10805780631) (lf 1022407285298987028) (lf 10805780631) (lf 10805780631)) (node (lf 98530627489893313900199942) (lf 7010591500505180471332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 909355) (lf 98965106884660)) (node (node (lf 7046897705) (lf 1022425978204897318) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300559) (lf 122060556255302) (lf 114912858300559) (lf 114912858300559)) (lf 1085498367919390896) (lf 737334))) (node (node (node (lf 122887) (lf 9298185929530488422446) (lf 122887) (lf 122887)) (node (lf 12148170899) (lf 999902480764993548) (lf 12148170899) (lf 12148170899)) (lf 103972048137830297449857048) (lf 3293463)) (node (node (lf 11879456911) (lf 1117024657037197396) (lf 11879456911) (lf 11879456911)) (node (lf 1548469) (lf 14899380244) (lf 1548469) (lf 1548469)) (lf 1044961022799544484) (lf 3375473)) (node (node (lf 102264984453258) (lf 1022418280549646358) (lf 102264984453258) (lf 102264984453258)) (node (lf 5973352521) (lf 122060555993126) (lf 5973352521) (lf 5973352521)) (lf 1663147) (lf 1008923973335646294)) (node (node (lf 11745452195) (lf 15235153968) (lf 11745452195) (lf 11745452195)) (lf 8781650092016033906830) (lf 991285) (lf 139650460008506))) (node (node (node (lf 1384583) (lf 1135006070466052148) (lf 1384583) (lf 1384583)) (node (lf 846777897163571364) (lf 7010456380421731205134) (lf 846777897163571364) (lf 846777897163571364)) (lf 190221619118106) (lf 3424567)) (node (node (lf 10403111059) (lf 9298276032309361573990) (lf 10403111059) (lf 10403111059)) (node (lf 12819308721) (lf 14765178902) (lf 12819308721) (lf 12819308721)) (lf 62129454243941) (lf 3441023)) (node (node (lf 123156108083344) (lf 124809334964250) (lf 123156108083344) (lf 123156108083344)) (node (lf 13893214411) (lf 990895284463042616) (lf 13893214411) (lf 13893214411)) (lf 7584211047) (lf 1135032459349426276)) (node (node (lf 15906349197) (lf 1022431477373730878) (lf 15906349197) (lf 15906349197)) (lf 132505178595473) (lf 136905775325369) (lf 15435874388))) (node (node (node (lf 10403029131) (lf 131948912263222) (lf 10403029131) (lf 10403029131)) (node (lf 11511308765289616048152) (lf 122060555796494) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1144037465621446862) (lf 3162439)) (node (node (lf 83573018345606) (lf 138003474382860) (lf 83573018345606) (lf 83573018345606)) (node (lf 14161584323) (lf 114359544709146) (lf 14161584323) (lf 14161584323)) (lf 136904835915977) (lf 15301927012)) (node (node (lf 88859811120682653817520134) (lf 15235022880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323533) (lf 118759872987196) (lf 130306155323533) (lf 130306155323533)) (lf 16040911023) (lf 139649654702126)) (node (node (lf 97318524477583) (lf 1044959922616074328) (lf 97318524477583) (lf 97318524477583)) (lf 48933972254741) (lf 1139548160517701820) (lf 138553498501216))))) (node (node (node (node (node (lf 286731) (lf 139653278580836) (lf 286731) (lf 286731)) (node (lf 105015105904783) (lf 1859804) (lf 105015105904783) (lf 105015105904783)) (lf 188022327394326) (lf 210015244632126)) (node (node (lf 13624270987) (lf 1144052852273938486) (lf 13624270987) (lf 13624270987)) (node (lf 16711622809) (lf 5903651739295679725588) (lf 16711622809) (lf 16711622809)) (lf 193520556769312) (lf 3375437)) (node (node (lf 1677910037) (lf 1022405085873045518) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 127553684439066) (lf 55531042086981) (lf 55531042086981)) (lf 136905372803241) (lf 16912523388)) (node (node (lf 1035923583015338118) (lf 1022425978070679588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8117504253868195217548) (lf 114361960628286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974385) (lf 117659824472116))) (node (node (node (lf 1597587) (lf 1135002771930923054) (lf 1597587) (lf 1597587)) (node (lf 11879702673) (lf 6936669403027247153164) (lf 11879702673) (lf 11879702673)) (lf 9076798002144061472918) (lf 3244303)) (node (node (lf 2214731791) (lf 1135020364117213262) (lf 2214731791) (lf 2214731791)) (node (lf 9224227823600260169882) (lf 7010609506107596963860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1013431976446263456) (lf 3318163)) (node (node (lf 14563877013) (lf 1022425976996937748) (lf 14563877013) (lf 14563877013)) (node (lf 8486466154191170060422) (lf 990888686185218086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056429) (lf 102263507550266)) (node (node (lf 11879653541) (lf 1044959919260631078) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945487) (lf 14765654096) (lf 122609573945487) (lf 122609573945487)) (lf 2023635) (lf 16912449590))) (node (node (node (lf 1237127) (lf 9372062977818008420398) (lf 1237127) (lf 1237127)) (node (lf 33538930286629) (lf 114358605185036) (lf 33538930286629) (lf 33538930286629)) (lf 136904298930377) (lf 3195173)) (node (node (lf 11879587985) (lf 8486529212276024311894) (lf 11879587985) (lf 11879587985)) (node (lf 69823216705583) (lf 96767089967126) (lf 69823216705583) (lf 69823216705583)) (lf 1612349146718330918) (lf 3449251)) (node (node (lf 1812111373) (lf 138003608682518) (lf 1812111373) (lf 1812111373)) (node (lf 14564270279) (lf 990896383437815856) (lf 14564270279) (lf 14564270279)) (lf 16175177957) (lf 1117010363385823237)) (node (node (lf 11879669925) (lf 1022435875017654328) (lf 11879669925) (lf 11879669925)) (lf 62128917192783) (lf 827445) (lf 138552156323916))) (node (node (node (lf 1646725) (lf 9150611980239078457396) (lf 1646725) (lf 1646725)) (node (lf 34638441930791) (lf 91268994875406) (lf 34638441930791) (lf 34638441930791)) (lf 138553499295948) (lf 3391803)) (node (node (lf 7748434236364146507923) (lf 1022401787203895308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025441) (lf 7010510430214329516058) (lf 12685025441) (lf 12685025441)) (lf 62129454243881) (lf 11677319173)) (node (node (lf 11476983971) (lf 1022413883174158368) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 14899675192) (lf 927853687049044106) (lf 927853687049044106)) (lf 7449927759) (lf 98967723868206)) (node (node (lf 1062952877562298508) (lf 124809469542470) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 132506252353737) (lf 1121531562716496056) (lf 131955757547606)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136355548954736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781442908838841073806) (lf 2056414) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 122610110881991) (lf 1148555360443678910)) (node (node (lf 13758472331) (lf 1135009369000935482) (lf 13758472331) (lf 13758472331)) (node (lf 1414164371881812010) (lf 84672327663636) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123710025212113) (lf 3342673)) (node (node (lf 2214797333) (lf 124809469083662) (lf 2214797333) (lf 2214797333)) (node (lf 125907840344261) (lf 103364830920736) (lf 125907840344261) (lf 125907840344261)) (lf 9150634525732254580904) (lf 95666571755566)) (node (node (lf 3825541159) (lf 124809469263908) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898083468) (lf 127556100358206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488510992432) (lf 136351522422836))) (node (node (node (lf 172037) (lf 9297996778346138517550) (lf 172037) (lf 172037)) (node (lf 1450129) (lf 6936696424625011425292) (lf 1450129) (lf 1450129)) (lf 66526426882133) (lf 3195157)) (node (node (lf 3288473613) (lf 1035945568885194836) (lf 3288473613) (lf 3288473613)) (node (lf 8389107771) (lf 103364025614356) (lf 8389107771) (lf 8389107771)) (lf 1859779) (lf 3408231)) (node (node (lf 1269787) (lf 1044959918052671508) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 101166210285606) (lf 4899528773) (lf 4899528773)) (lf 2056431) (lf 117656804573268)) (node (node (lf 15637815465) (lf 1022424879364341808) (lf 15637815465) (lf 15637815465)) (node (lf 131406606491847) (lf 14899937368) (lf 131406606491847) (lf 131406606491847)) (lf 1859795) (lf 12482986042))) (node (node (node (lf 204817) (lf 8855274923874838855732) (lf 204817) (lf 204817)) (node (lf 101716973740197) (lf 14899314700) (lf 101716973740197) (lf 101716973740197)) (lf 1117015867454570648) (lf 3260711)) (node (node (lf 1543675923) (lf 8486529217773582450784) (lf 1543675923) (lf 1543675923)) (node (lf 17114325179) (lf 7010609507207108591638) (lf 17114325179) (lf 17114325179)) (lf 135805324288167) (lf 3391869)) (node (node (lf 4093911061) (lf 1022405086678351898) (lf 4093911061) (lf 4093911061)) (node (lf 15638012101) (lf 990906279042613296) (lf 15638012101) (lf 15638012101)) (lf 16980484325) (lf 1035951068658057312)) (node (node (lf 12685025445) (lf 16845832248) (lf 12685025445) (lf 12685025445)) (lf 101553310987325458780586000) (lf 16712130775) (lf 131955220676686))) (node (node (node (lf 1384601) (lf 9298239976024551850036) (lf 1384601) (lf 1384601)) (node (lf 1396149973103861798) (lf 990895281644470286) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 140202833862871) (lf 3309887)) (node (node (lf 83572884127876) (lf 1022418279878557708) (lf 83572884127876) (lf 83572884127876)) (node (lf 104466222547104) (lf 990895282449776666) (lf 104466222547104) (lf 104466222547104)) (lf 66527500738601) (lf 12483354682)) (node (node (lf 15369281699) (lf 1022424878290599968) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 107764756545596) (lf 114912724082829) (lf 114912724082829)) (lf 7449731119) (lf 11677630510)) (node (node (lf 26941189316623) (lf 1022435876628267088) (lf 26941189316623) (lf 26941189316623)) (lf 8855378520966094717072) (lf 2056379) (lf 15301640282)))) (node (node (node (node (lf 1138823) (lf 139654620758136) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 6936642381429482881036) (lf 1450033) (lf 1450033)) (lf 119311441649815) (lf 3416479)) (node (node (lf 9961593089371192508422) (lf 9372062984415078187066) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105016045559963) (lf 87970862596116) (lf 105016045559963) (lf 105016045559963)) (lf 123710025113761) (lf 3211609)) (node (node (lf 5972959257) (lf 1022399588717477908) (lf 5972959257) (lf 5972959257)) (node (lf 1026932878448541828) (lf 14899478560) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 893003) (lf 1135002772535476270)) (node (node (lf 7046766629) (lf 1022418281623388198) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551566) (lf 14765555780) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 132506789224625) (lf 13825065014))) (node (node (node (lf 1220741) (lf 8486529190285791756334) (lf 1220741) (lf 1220741)) (node (lf 16174686353) (lf 96766418878476) (lf 16174686353) (lf 16174686353)) (lf 103971162662587912732344344) (lf 3211543)) (node (node (lf 5436219409) (lf 1080989262411497556) (lf 5436219409) (lf 5436219409)) (node (lf 16980091067) (lf 990899680093700116) (lf 16980091067) (lf 16980091067)) (lf 128108474179749) (lf 3457387)) (node (node (lf 10403070090) (lf 1022407285433204758) (lf 10403070090) (lf 10403070090)) (node (lf 5436416069) (lf 990896382766727206) (lf 5436416069) (lf 5436416069)) (lf 1859755) (lf 131950455947348)) (node (node (lf 1433771) (lf 124809335144496) (lf 1433771) (lf 1433771)) (lf 8781587041621250719886) (lf 1024121) (lf 131953878499386))) (node (node (node (lf 79791760605869320014184452) (lf 98962086985780) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103916265447573) (lf 990873291411587086) (lf 103916265447573) (lf 103916265447573)) (lf 23220412490) (lf 3457327)) (node (node (lf 10403094675) (lf 9298240002412830916708) (lf 10403094675) (lf 10403094675)) (node (lf 12819341497) (lf 104463671476246) (lf 12819341497) (lf 12819341497)) (lf 9076870068535266394278) (lf 3359103)) (node (node (lf 1297089471455625232) (lf 1022425977399590938) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5302231115) (lf 14899609648) (lf 5302231115) (lf 5302231115)) (lf 2072813) (lf 1080989262411497479)) (node (node (lf 15906250893) (lf 1044959920737026108) (lf 15906250893) (lf 15906250893)) (lf 123709085573321) (lf 2039929) (lf 737364))) (node (node (node (lf 1006739467) (lf 138546787287094) (lf 1006739467) (lf 1006739467)) (node (lf 11511308765289750364184) (lf 107761669537806) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 123160269340878) (lf 3195205)) (node (node (lf 10256632912558071889926) (lf 1022431474018287628) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4765294659) (lf 104463939911706) (lf 4765294659) (lf 4765294659)) (lf 136904835916005) (lf 14362402902)) (node (node (lf 56628540203047) (lf 124809335013408) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323589) (lf 114361826410556) (lf 130306155323589) (lf 130306155323589)) (lf 16175194287) (lf 131953073193006)) (node (node (lf 97318524510375) (lf 15235416144) (lf 97318524510375) (lf 97318524510375)) (lf 14430134467) (lf 139105000063164) (lf 17046683738)))) (node (node (node (node (lf 1204363) (lf 9150395804158429397038) (lf 1204363) (lf 1204363)) (node (lf 1450159) (lf 8559955859918876213260) (lf 1450159) (lf 1450159)) (lf 9076798002144061571270) (lf 3227913)) (node (node (lf 7600842263877932630150) (lf 8486466156383682871372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150620029098) (lf 96766955749396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 123709622460577) (lf 3440987)) (node (node (lf 12416393367) (lf 1022408384810631188) (lf 12416393367) (lf 12416393367)) (node (lf 98531217821732469624815622) (lf 7010609514903689986084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 614443) (lf 1135006071070359604)) (node (node (lf 11342766245) (lf 1022431475763118118) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945543) (lf 14765572166) (lf 122609573945543) (lf 122609573945543)) (lf 1085498367650955440) (lf 15301640246))) (node (node (node (lf 188423) (lf 8855473078959908634670) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 103363488743436) (lf 12550824099) (lf 12550824099)) (lf 123709622509769) (lf 3326231)) (node (node (lf 14026940559) (lf 1135043453861691476) (lf 14026940559) (lf 14026940559)) (node (lf 2072765) (lf 127553281785876) (lf 2072765) (lf 2072765)) (lf 1062975421309026468) (lf 3408241)) (node (node (lf 102264984453258) (lf 1022425977131155478) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047094345) (lf 14765309990) (lf 7047094345) (lf 7047094345)) (lf 9224444023323630321834) (lf 1026938369496236039)) (node (node (lf 12550791339) (lf 16845766704) (lf 12550791339) (lf 12550791339)) (lf 1712209) (lf 1024101) (lf 113263388508236))) (node (node (node (lf 1646727) (lf 1144013269855010868) (lf 1646727) (lf 1646727)) (node (lf 846777897163571348) (lf 84671925010446) (lf 846777897163571348) (lf 846777897163571348)) (lf 139103322218701) (lf 3473719)) (node (node (lf 12013723795) (lf 9298276037806919712880) (lf 12013723795) (lf 12013723795)) (node (lf 12819308705) (lf 14899396630) (lf 12819308705) (lf 12819308705)) (lf 66527500755045) (lf 3473791)) (node (node (lf 2617548835) (lf 1044959918455324698) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 103366441533496) (lf 13758980291) (lf 13758980291)) (lf 8523751535) (lf 1144039658604183652)) (node (node (lf 846773498378748044) (lf 124809335259198) (lf 846773498378748044) (lf 846773498378748044)) (lf 123709085556937) (lf 136904835801273) (lf 16107044948))) (node (node (node (lf 11476770955) (lf 1117018059967332406) (lf 11476770955) (lf 11476770955)) (node (lf 12416622761) (lf 14765113358) (lf 12416622761) (lf 12416622761)) (lf 139652943757518) (lf 3211591)) (node (node (lf 963853893275631750) (lf 124809469067276) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624729795) (lf 118757591285786) (lf 13624729795) (lf 13624729795)) (lf 136905372803301) (lf 15436144742)) (node (node (lf 783718705347707014) (lf 1022408385884373028) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121509793800333) (lf 1044956072446328892) (lf 121509793800333) (lf 121509793800333)) (lf 17114718415) (lf 12080037940)) (node (node (lf 131403519221927) (lf 15235481688) (lf 131403519221927) (lf 131403519221927)) (lf 1531272257522401300) (lf 2089087) (lf 126459138850916))))) (node (node (node (node (node (lf 548875) (lf 131956831289446) (lf 548875) (lf 548875)) (node (lf 105015105872015) (lf 2056412) (lf 105015105872015) (lf 105015105872015)) (lf 122610110882003) (lf 140204310257855)) (node (node (lf 11476885643) (lf 927843783457488954) (lf 11476885643) (lf 11476885643)) (node (lf 1116994424494424216) (lf 6936669407425293664276) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 193520556703776) (lf 3490125)) (node (node (lf 2214797335) (lf 1022413881966198798) (lf 2214797335) (lf 2214797335)) (node (lf 97926090784102505085681668) (lf 96767761055776) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9150666052579048063176) (lf 16912539772)) (node (node (lf 1384489) (lf 1022431475628900388) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 118760007204926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129722695761) (lf 12080332852))) (node (node (node (lf 1597603) (lf 1144009971319881774) (lf 1597603) (lf 1597603)) (node (lf 16174686383) (lf 990876589812301836) (lf 16174686383) (lf 16174686383)) (lf 9076798001593970114710) (lf 3260687)) (node (node (lf 3288473615) (lf 8265105228598277226574) (lf 3288473615) (lf 3288473615)) (node (lf 1548349) (lf 990895282047123476) (lf 1548349) (lf 1548349)) (lf 1013430876934635680) (lf 3375457)) (node (node (lf 12416458905) (lf 1022431474555158548) (lf 12416458905) (lf 12416458905)) (node (lf 8486466157489772093574) (lf 96768163708966) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941707) (lf 1026922978548154426)) (node (node (lf 12416524453) (lf 15235072038) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967695) (lf 14899871824) (lf 131405666967695) (lf 131405666967695)) (lf 2023603) (lf 17046683702))) (node (node (node (lf 1368199) (lf 963869282075590708) (lf 1368199) (lf 1368199)) (node (lf 33538930286613) (lf 990910674673270796) (lf 33538930286613) (lf 33538930286613)) (lf 136904298930329) (lf 3162407)) (node (node (lf 14027071633) (lf 9150611998930776129622) (lf 14027071633) (lf 14027071633)) (node (lf 69823216672815) (lf 6936804516513626652694) (lf 69823216672815) (lf 69823216672815)) (lf 1612349146650951718) (lf 3187075)) (node (node (lf 4093861909) (lf 1044959918186889238) (lf 4093861909) (lf 4093861909)) (node (lf 15638012103) (lf 104465416306736) (lf 15638012103) (lf 15638012103)) (lf 16980517101) (lf 1117010364392734806)) (node (node (lf 11879669901) (lf 138003608961080) (lf 11879669901) (lf 11879669901)) (lf 62127843434513) (lf 696373) (lf 13825114190))) (node (node (node (lf 1253521) (lf 8855473082258443518004) (lf 1253521) (lf 1253521)) (node (lf 34638441930775) (lf 990888684574605326) (lf 34638441930775) (lf 34638441930775)) (lf 16913244364) (lf 3473723)) (node (node (lf 5704687637) (lf 1022405085738827788) (lf 5704687637) (lf 5704687637)) (node (lf 12416589985) (lf 96767358402586) (lf 12416589985) (lf 12416589985)) (lf 66527500754985) (lf 11678048302)) (node (node (lf 10773132748219717271556) (lf 1022418281220735008) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1679437) (lf 990896384243122236) (lf 1679437) (lf 1679437)) (lf 7449927727) (lf 11677384750)) (node (node (lf 1062952877964951692) (lf 1044959921408114758) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 132506252353681) (lf 136904768684216) (lf 136353804124246)))) (node (node (node (node (lf 1138821) (lf 138554572243056) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651726) (lf 15571116136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 135804653084887) (lf 1148555360443547838)) (node (node (lf 13758505101) (lf 1080966172667232314) (lf 13758505101) (lf 13758505101)) (node (lf 1414164371881811994) (lf 6936696429023057936404) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 123710025212065) (lf 3424597)) (node (node (lf 3825410069) (lf 138003608616974) (lf 3825410069) (lf 3825410069)) (node (lf 918844288368394372) (lf 114359947362336) (lf 918844288368394372) (lf 918844288368394372)) (lf 9150666052579047833768) (lf 95666437783598)) (node (node (lf 7046766631) (lf 1044959919126413348) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 108864805060676) (lf 1695823) (lf 1695823)) (lf 13577312605488510795824) (lf 138550545711156))) (node (node (node (lf 303109) (lf 9298077843139431333934) (lf 303109) (lf 303109)) (node (lf 1974449) (lf 990879888347234316) (lf 1974449) (lf 1974449)) (lf 53332287348809) (lf 3277077)) (node (node (lf 5435957261) (lf 1117010363385823316) (lf 5435957261) (lf 5435957261)) (node (lf 8389107765) (lf 990896381558767636) (lf 8389107765) (lf 8389107765)) (lf 1859747) (lf 3424615)) (node (node (lf 6107389979) (lf 15234924564) (lf 6107389979) (lf 6107389979)) (node (lf 5436416071) (lf 7010609516003201613862) (lf 5436416071) (lf 5436416071)) (lf 1958091) (lf 125353251864660)) (node (node (lf 15637881001) (lf 1022425978875985968) (lf 15637881001) (lf 15637881001)) (node (lf 122609439662223) (lf 1818844) (lf 122609439662223) (lf 122609439662223)) (lf 1859763) (lf 123157785346106))) (node (node (node (lf 335889) (lf 9297996781644673400884) (lf 335889) (lf 335889)) (node (lf 101716973740181) (lf 127552744914956) (lf 101716973740181) (lf 101716973740181)) (lf 1117012018962432152) (lf 3309863)) (node (node (lf 1812111379) (lf 9298185957018279116896) (lf 1812111379) (lf 1812111379)) (node (lf 17114325167) (lf 990895282181341206) (lf 17114325167) (lf 17114325167)) (lf 128108608413863) (lf 3416479)) (node (node (lf 4093911053) (lf 1022413882771505178) (lf 4093911053) (lf 4093911053)) (node (lf 14564335817) (lf 114361021104176) (lf 14564335817) (lf 14564335817)) (lf 15906676941) (lf 1035953267547095140)) (node (node (lf 11879620749) (lf 1022431477239513148) (lf 11879620749) (lf 11879620749)) (lf 101553901350691461164236816) (lf 17114783975) (lf 136353267253326))) (node (node (node (lf 1646745) (lf 9372080995515052818484) (lf 1646745) (lf 1646745)) (node (lf 1396149973036613654) (lf 103363622961166) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 140202833862863) (lf 3350935)) (node (node (lf 810731505810817156) (lf 1022420478901846028) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465954111648) (lf 8560136011600552755226) (lf 104465954111648) (lf 104465954111648)) (lf 66528037642313) (lf 13691314252)) (node (node (lf 15369412773) (lf 1022425977802244128) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 990900782289698876) (lf 112713566560397) (lf 112713566560397)) (lf 16175194343) (lf 117659421818926)) (node (node (lf 34637904994319) (lf 124809335406672) (lf 34637904994319) (lf 34637904994319)) (lf 8855446076609906966672) (lf 2072701) (lf 16107044954)))) (node (node (node (node (lf 1204359) (lf 139654889193596) (lf 1204359) (lf 1204359)) (node (lf 1369121227842846736) (lf 7231790286609372577804) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 122609976631495) (lf 3514795)) (node (node (lf 9961593105863934074886) (lf 9372080998813587701818) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103916399648923) (lf 7010501419716539875348) (lf 103916399648923) (lf 103916399648923)) (lf 123709890961617) (lf 3277145)) (node (node (lf 5973155865) (lf 1022401787740766228) (lf 5973155865) (lf 5973155865)) (node (lf 1026932878649892996) (lf 127554087092256) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 892971) (lf 98961684070405)) (node (node (lf 3825606697) (lf 1022420480646676518) (lf 3825606697) (lf 3825606697)) (node (lf 12322920480632667160590) (lf 114362497499206) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1085498367919587536) (lf 688182))) (node (node (node (lf 1351813) (lf 8855464071760653877294) (lf 1351813) (lf 1351813)) (node (lf 12550840499) (lf 990893082486964236) (lf 12550840499) (lf 12550840499)) (lf 103972048106303450790821912) (lf 3227927)) (node (node (lf 9731956877) (lf 1135032458745249876) (lf 9731956877) (lf 9731956877)) (node (lf 12685107381) (lf 114359142055956) (lf 12685107381) (lf 12685107381)) (lf 1062977070778040516) (lf 3506539)) (node (node (lf 12483518610) (lf 1022408384944848918) (lf 12483518610) (lf 12483518610)) (node (lf 5973286981) (lf 104464745218086) (lf 5973286981) (lf 5973286981)) (lf 2056395) (lf 138547391594580)) (node (node (lf 1532075) (lf 138003608895536) (lf 1532075) (lf 1532075)) (lf 8781650092566125297806) (lf 991333) (lf 136351925076026))) (node (node (node (lf 1187975) (lf 1080962874132299828) (lf 1187975) (lf 1187975)) (node (lf 101716973625493) (lf 82472901722126) (lf 101716973625493) (lf 101716973625493)) (lf 23220412442) (lf 3244337)) (node (node (lf 12013707411) (lf 9298276031209849946212) (lf 12013707411) (lf 12013707411)) (node (lf 12819341489) (lf 118757322850326) (lf 12819341489) (lf 12819341489)) (lf 9076870067985174806694) (lf 3383707)) (node (node (lf 15100813465) (lf 1022431474957811738) (lf 15100813465) (lf 15100813465)) (node (lf 6107537483) (lf 127555160834096) (lf 6107537483) (lf 6107537483)) (lf 1941709) (lf 1080989263955099748)) (node (node (lf 12684927117) (lf 15235252284) (lf 12684927117) (lf 12684927117)) (lf 132506252353743) (lf 66527500640313) (lf 15033172052))) (node (node (node (lf 1812062219) (lf 1117010363385823286) (lf 1812062219) (lf 1812062219)) (node (lf 94300641405253634983526424) (lf 108861181181966) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 139653010940118) (lf 3260741)) (node (node (lf 10256777027746147745798) (lf 1022435872064864268) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13356277955) (lf 108861986488346) (lf 13356277955) (lf 13356277955)) (lf 128108608659657) (lf 1106010)) (node (node (lf 88858040197222780681601030) (lf 124809469231136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 990910677894496316) (lf 114912724033677) (lf 114912724033677)) (lf 17114718439) (lf 136351119769646)) (node (node (lf 97318524510351) (lf 124809335472216) (lf 97318524510351) (lf 97318524510351)) (lf 14430134419) (lf 139104999932092) (lf 131956428636256)))) (node (node (node (node (lf 1335435) (lf 9297969756748374245422) (lf 1335435) (lf 1335435)) (node (lf 11879702673) (lf 81373255860236) (lf 11879702673) (lf 11879702673)) (lf 8191327264458147414166) (lf 3260681)) (node (node (lf 927837190414786694) (lf 9298167931624653324364) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 9224227824150620029082) (lf 7010591491709087449108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1013431976714764496) (lf 3473755)) (node (node (lf 14563877015) (lf 1022413882368851988) (lf 14563877015) (lf 14563877015)) (node (lf 118211393151171) (lf 103365099356196) (lf 118211393151171) (lf 118211393151171)) (lf 1630363545496010794) (lf 1135006071204577332)) (node (node (lf 11879653543) (lf 124809335062566) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967751) (lf 14899789894) (lf 131405666967751) (lf 131405666967751)) (lf 1085497268139327664) (lf 15435874358))) (node (node (node (lf 319495) (lf 9150620984139798331438) (lf 319495) (lf 319495)) (node (lf 12550824083) (lf 999903580276637708) (lf 12550824083) (lf 12550824083)) (lf 136904298930391) (lf 3178785)) (node (node (lf 10805715085) (lf 1144050653250650196) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 6936723451720333836310) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3457393)) (node (node (lf 2214813717) (lf 1022431474689376278) (lf 2214813717) (lf 2214813717)) (node (lf 7047159881) (lf 127554489745446) (lf 7047159881) (lf 7047159881)) (lf 7584194661) (lf 1026938371845161046)) (node (node (lf 11745452171) (lf 1022420481854636088) (lf 11745452171) (lf 11745452171)) (lf 53331750412365) (lf 1024085) (lf 117661435084876))) (node (node (node (lf 1187973) (lf 9298167918430513791028) (lf 1187973) (lf 1187973)) (node (lf 828761849185206420) (lf 90169483231246) (lf 828761849185206420) (lf 828761849185206420)) (lf 138553499295948) (lf 3277113)) (node (node (lf 14161207443) (lf 1022395190134030348) (lf 14161207443) (lf 14161207443)) (node (lf 12819243169) (lf 6936696432321592819738) (lf 12819243169) (lf 12819243169)) (lf 57731273498665) (lf 3506559)) (node (node (lf 11208532131) (lf 15234973722) (lf 11208532131) (lf 11208532131)) (node (lf 13758980235) (lf 104465953177656) (lf 13758980235) (lf 13758980235)) (lf 7584211023) (lf 1144039658738401380)) (node (node (lf 1062952877965000868) (lf 1022425980218163268) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 132506252353741) (lf 136905708339416) (lf 16643981396))) (node (node (node (lf 13624254603) (lf 1117019159478976566) (lf 13624254603) (lf 13624254603)) (node (lf 12416622745) (lf 14899331086) (lf 12416622745) (lf 12416622745)) (lf 1843297) (lf 3260743)) (node (node (lf 117657945956486) (lf 1044959917515800588) (lf 117657945956486) (lf 117657945956486)) (node (lf 14161633475) (lf 1044956070164627482) (lf 14161633475) (lf 14161633475)) (lf 136904835899593) (lf 16107233392)) (node (node (lf 8486285992611741450374) (lf 1022413883442593828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130305886822541) (lf 14765490236) (lf 130305886822541) (lf 130305886822541)) (lf 17114718383) (lf 102266661453876)) (node (node (lf 105015240155279) (lf 16846094424) (lf 105015240155279) (lf 105015240155279)) (lf 1761367) (lf 25636626542) (lf 131956697071716))))) (node (node (node (node (node (lf 286739) (lf 136354877866086) (lf 286739) (lf 286739)) (node (lf 7010555477762724118670) (lf 127558584352872) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 119311441748167) (lf 140203773386943)) (node (node (lf 13624369291) (lf 1026922976333430842) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 990876590349172756) (lf 1531963) (lf 1531963)) (lf 1585320401054597152) (lf 3408207)) (node (node (lf 3825410071) (lf 1022431474152505358) (lf 3825410071) (lf 3825410071)) (node (lf 97926681079912863791333380) (lf 990895282852429856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9150666052579048063144) (lf 17046741118)) (node (node (lf 2751782949) (lf 1022435873675477028) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 14765506622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129454063665) (lf 126455917625396))) (node (node (node (lf 7158066364012550996100) (lf 837765193840148526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450153) (lf 8559982881516640485388) (lf 1450153) (lf 1450153)) (lf 1777753) (lf 3293455)) (node (node (lf 5435957263) (lf 9298185947122674466894) (lf 5435957263) (lf 5435957263)) (node (lf 4094124085) (lf 999902481301864468) (lf 4094124085) (lf 4094124085)) (lf 1876195) (lf 3408225)) (node (node (lf 14563942553) (lf 1022435872601735188) (lf 14563942553) (lf 14563942553)) (node (lf 8486466157489704943750) (lf 6936804525309719674918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941675) (lf 1135009369605242938)) (node (node (lf 15637749925) (lf 16845684774) (lf 15637749925) (lf 15637749925)) (node (lf 122609439695047) (lf 127557308317776) (lf 122609439695047) (lf 122609439695047)) (lf 2056419) (lf 113262180548666))) (node (node (node (lf 1630343) (lf 1035926877187260468) (lf 1630343) (lf 1630343)) (node (lf 31339638464533) (lf 1044956069225103372) (lf 31339638464533) (lf 31339638464533)) (lf 1117015867454570696) (lf 3211559)) (node (node (lf 14027202705) (lf 9298276023513268551766) (lf 14027202705) (lf 14027202705)) (node (lf 1432179320012849198) (lf 990893083158052886) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 131407277777095) (lf 3219847)) (node (node (lf 4093861901) (lf 15234940950) (lf 4093861901) (lf 4093861901)) (node (lf 14027399365) (lf 107763951239216) (lf 14027399365) (lf 14027399365)) (lf 16175177933) (lf 138547525812314)) (node (node (lf 11476967565) (lf 1044959920468590648) (lf 11476967565) (lf 11476967565)) (lf 62128917192781) (lf 17114800375) (lf 123159127523406))) (node (node (node (lf 1384593) (lf 9150620987438333214772) (lf 1384593) (lf 1384593)) (node (lf 31339772698647) (lf 96766553096206) (lf 31339772698647) (lf 31339772698647)) (lf 138553499295948) (lf 3506491)) (node (node (lf 83418980840614172431630340) (lf 1022407284762116108) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104466222612656) (lf 990893083426488346) (lf 104466222612656) (lf 104466222612656)) (lf 66528037642341) (lf 12080701492)) (node (node (lf 10773348921001831055364) (lf 1022420480244023328) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 999903583497863228) (lf 44535388872717) (lf 44535388872717)) (lf 8523735119) (lf 102266258800686)) (node (node (lf 1433647) (lf 15235334214) (lf 1433647) (lf 1433647)) (lf 8855446076609906966728) (lf 2072827) (lf 138552827412566)))) (node (node (node (node (lf 1204357) (lf 139654083887216) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715618958) (lf 5682263784414951669772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 122610110881943) (lf 1148555359906676926)) (node (node (lf 918813498284261508) (lf 9298185936127558189114) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1414163272302936090) (lf 990879888884105236) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 123710025179345) (lf 3424599)) (node (node (lf 5972893717) (lf 15234875406) (lf 5972893717) (lf 5972893717)) (node (lf 8412634141899923931268) (lf 1044956070567280672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9150666052578913616040) (lf 963865986829303854)) (node (node (lf 3288670245) (lf 15235055652) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 990906280384790596) (lf 44535523106831) (lf 44535523106831)) (lf 132507192074449) (lf 139650057355316))) (node (node (node (lf 565253) (lf 1026916379263664174) (lf 565253) (lf 565253)) (node (lf 16174686353) (lf 999887087601975308) (lf 16174686353) (lf 16174686353)) (lf 66526963769431) (lf 3326229)) (node (node (lf 3288604689) (lf 1135024762163740756) (lf 3288604689) (lf 3288604689)) (node (lf 12685107381) (lf 999903580813508628) (lf 12685107381) (lf 12685107381)) (lf 57731139018789) (lf 3457383)) (node (node (lf 50031738707979) (lf 1022401787874983958) (lf 50031738707979) (lf 50031738707979)) (node (lf 5973286983) (lf 990895283255083046) (lf 5973286983) (lf 5973286983)) (lf 1958059) (lf 125351037140999)) (node (node (lf 3959808043) (lf 1022431476434206768) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297862) (lf 15571058792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1728691) (lf 125356808634426))) (node (node (node (lf 598033) (lf 9371783757939645825076) (lf 598033) (lf 598033)) (node (lf 99517816152213) (lf 6124985643284297842702) (lf 99517816152213) (lf 99517816152213)) (lf 9150593986187843141784) (lf 3408175)) (node (node (lf 1812127763) (lf 9150621013826612281444) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866543) (lf 999902481436082198) (lf 140200551866543) (lf 140200551866543)) (lf 135805189808295) (lf 3506557)) (node (node (lf 4093812749) (lf 1022418280818081818) (lf 4093812749) (lf 4093812749)) (node (lf 15638077641) (lf 118759067680816) (lf 15638077641) (lf 15638077641)) (lf 1941733) (lf 1035953267681312868)) (node (node (lf 15906250917) (lf 124809335242812) (lf 15906250917) (lf 15906250917)) (lf 123709085573325) (lf 17114783959) (lf 138552290541646))) (node (node (node (lf 1646761) (lf 1116994970222805046) (lf 1646761) (lf 1646761)) (node (lf 1515577) (lf 990896381156114446) (lf 1515577) (lf 1515577)) (lf 140202699579599) (lf 3547567)) (node (node (lf 98966046916740) (lf 1022421578413490188) (lf 98966046916740) (lf 98966046916740)) (node (lf 103366442483872) (lf 103364428267546) (lf 103366442483872) (lf 103366442483872)) (lf 108807751456828358694338600) (lf 13825531982)) (node (node (lf 8412526037914533249156) (lf 1022431475360464928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793849485) (lf 999907981544439868) (lf 121509793849485) (lf 121509793849485)) (lf 17114734831) (lf 11677679662)) (node (node (lf 34637770711055) (lf 124809469624400) (lf 34637770711055) (lf 34637770711055)) (lf 8855446076609906933904) (lf 208915598770236) (lf 16643981402)))) (node (node (node (node (lf 1335431) (lf 6862999539014284247086) (lf 1335431) (lf 1335431)) (node (lf 11216124826914795094032) (lf 990873291277369356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 135804653068487) (lf 3178761)) (node (node (lf 783705509597364358) (lf 9298086866831360507980) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015911211163) (lf 7010510426915794632724) (lf 105015911211163) (lf 105015911211163)) (lf 123709890961569) (lf 3359067)) (node (node (lf 10268893333) (lf 1022405086275698708) (lf 10268893333) (lf 10268893333)) (node (lf 56630687948871) (lf 96768029491236) (lf 56630687948871) (lf 56630687948871)) (lf 909387) (lf 98964972666932)) (node (node (lf 7046832169) (lf 1022424878693253158) (lf 7046832169) (lf 7046832169)) (node (lf 114912858300615) (lf 118760544075846) (lf 114912858300615) (lf 114912858300615)) (lf 1085498367919587504) (lf 14362001462))) (node (node (node (lf 1613957) (lf 9150611976940543574062) (lf 1613957) (lf 1613957)) (node (lf 12148170915) (lf 990895281510252556) (lf 12148170915) (lf 12148170915)) (lf 103972048137830297584074776) (lf 3277079)) (node (node (lf 10805715087) (lf 1080990361923141716) (lf 10805715087) (lf 10805715087)) (node (lf 16980091067) (lf 14765162516) (lf 16980091067) (lf 16980091067)) (lf 1062977070778040484) (lf 3285391)) (node (node (lf 12483518602) (lf 1022413882503069718) (lf 12483518602) (lf 12483518602)) (node (lf 7047028805) (lf 118758396592166) (lf 7047028805) (lf 7047028805)) (lf 2056363) (lf 138547525812308)) (node (node (lf 1400971) (lf 1044959919931719728) (lf 1400971) (lf 1400971)) (lf 8781650092566125265038) (lf 991317) (lf 138550948364346))) (node (node (node (lf 1253511) (lf 1116991671688134708) (lf 1253511) (lf 1253511)) (node (lf 103915996881045) (lf 6125012664882062114830) (lf 103915996881045) (lf 103915996881045)) (lf 190221619118106) (lf 3309873)) (node (node (lf 14161191059) (lf 9298240003512342544486) (lf 14161191059) (lf 14161191059)) (node (lf 12819341473) (lf 122060555862038) (lf 12819341473) (lf 12819341473)) (lf 1908841) (lf 3408255)) (node (node (lf 15100813457) (lf 1022435873004388378) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 7010609525898806263864) (lf 6107553867) (lf 6107553867)) (lf 1957999) (lf 1117018059967332359)) (node (node (lf 15906152589) (lf 16845865020) (lf 15906152589) (lf 15906152589)) (lf 123709085573265) (lf 136905775456473) (lf 15301640276))) (node (node (node (lf 9597722763) (lf 1144031961552699446) (lf 9597722763) (lf 9597722763)) (node (lf 11511308765289750265880) (lf 118756785979406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 139653010940110) (lf 3342661)) (node (node (lf 84023517546404981246148614) (lf 124809334849548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13624713411) (lf 990906277566218266) (lf 13624713411) (lf 13624713411)) (lf 136905372803303) (lf 15033171975)) (node (node (lf 88859811084653856798556166) (lf 1044959918857977888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301325) (lf 999917877149237308) (lf 121510062301325) (lf 121510062301325)) (lf 16040911055) (lf 138550143057966)) (node (node (lf 105015240155303) (lf 124809469689944) (lf 105015240155303) (lf 105015240155303)) (lf 117661905731730) (lf 1139548160517701820) (lf 136354475212896)))) (node (node (node (node (lf 1597579) (lf 963865983540707374) (lf 1597579) (lf 1597579)) (node (lf 16174686383) (lf 990874390789013516) (lf 16174686383) (lf 16174686383)) (lf 9076798002144061571222) (lf 3293449)) (node (node (lf 1187857) (lf 9298194953222417596492) (lf 1187857) (lf 1187857)) (node (lf 9224227824150619963546) (lf 990893083023835156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1013431976714764448) (lf 3490139)) (node (node (lf 10805780629) (lf 1022418280415428628) (lf 10805780629) (lf 10805780629)) (node (lf 7896134315035445444742) (lf 990899681167441956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1958125) (lf 125353251864630)) (node (node (lf 12416524455) (lf 124809469280294) (lf 12416524455) (lf 12416524455)) (node (lf 114912858267791) (lf 127556637229126) (lf 114912858267791) (lf 114912858267791)) (lf 2056439) (lf 16107044918))) (node (node (node (lf 581639) (lf 9298194936729743179822) (lf 581639) (lf 581639)) (node (lf 837768498751226002) (lf 104463000387596) (lf 837768498751226002) (lf 837768498751226002)) (lf 136903762043081) (lf 3244321)) (node (node (lf 11879456909) (lf 1144052852273938516) (lf 11879456909) (lf 11879456909)) (node (lf 34638576148527) (lf 990883187553255446) (lf 34638576148527) (lf 34638576148527)) (lf 57731273252903) (lf 3482023)) (node (node (lf 2214813709) (lf 124809334931478) (lf 2214813709) (lf 2214813709)) (node (lf 13490512069) (lf 101166881374256) (lf 13490512069) (lf 13490512069)) (lf 8389533805) (lf 1035945571099918422)) (node (node (lf 12550758563) (lf 1022421581366280248) (lf 12550758563) (lf 12550758563)) (lf 62127843434573) (lf 1024053) (lf 123158993305676))) (node (node (node (lf 1253509) (lf 8486529193584326639668) (lf 1253509) (lf 1253509)) (node (lf 846776247694688404) (lf 7305658328797149446158) (lf 846776247694688404) (lf 846776247694688404)) (lf 15034196172) (lf 3309881)) (node (node (lf 12013756563) (lf 1022398488668962828) (lf 12013756563) (lf 12013756563)) (node (lf 12685090993) (lf 990879889286758426) (lf 12685090993) (lf 12685090993)) (lf 66528037642343) (lf 3539327)) (node (node (lf 11476967587) (lf 1022407286104293408) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 122060556140600) (lf 13893198019) (lf 13893198019)) (lf 7584210991) (lf 1080990363466727526)) (node (node (lf 1062946280492531852) (lf 15235317828) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 123709085556881) (lf 136905708339384) (lf 16912449620))) (node (node (node (lf 10403045515) (lf 1135043453861691446) (lf 10403045515) (lf 10403045515)) (node (lf 16711622837) (lf 127552879132686) (lf 16711622837) (lf 16711622837)) (lf 53332287299617) (lf 3293511)) (node (node (lf 117657878806662) (lf 15234859020) (lf 117657878806662) (lf 117657878806662)) (node (lf 8338874188302428700867) (lf 14765211674) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136904835899561) (lf 16644104312)) (node (node (lf 1035920284480454790) (lf 1022418281489170468) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960629901) (lf 14899707964) (lf 130306960629901) (lf 130306960629901)) (lf 16040714415) (lf 113261777895476)) (node (node (lf 131403519221903) (lf 15235530972) (lf 131403519221903) (lf 131403519221903)) (lf 48934106488855) (lf 210015244632126) (lf 136354743648356))))))
set_option maxRecDepth 524288 in
private def p18836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10404e40978082025a04cc041013103b601980ec81f3010c07c40f1806603c225bc4a7096d12e625384b889a712a426944d1895213420b7c03502dd0c3e01b830e861b00dc1864313806e0c4a188c03706210c5601b8314853717ac14d429d8bd60a7214fc5eb053d0a862f582a08977129c25d45f78bce17da2f8c5e70be10e660208398921b150c4864c27808a309a32ac2cb0269186e15282ee8433014c30d86c10caa0862041c0970102020c29d4c838a6607040df85b107e60fd40134c8196162dcc23f8b78873302ec1cc8c7c841706cc05d80c104162f640ef4397872e0bec1904c7f8b42177263ec083013131ee0208045041531e627d85dc98ef011c20e4bbf895a14cc0b781de87b308bc1ec4a7194e207ac59a44b5977e12d263acae5027e28ca41fc5cb0bc115862b48561107d1c2e221870a98e704f40a48a2498e3110421046df8026005409946cd8ae20f442cc43d98ae20f642cc466f84fe0982334c6690cde1b7a365c56518e1121e24386cd0d9531c60b984c298df08b40f24bff821a2ffa204c4090bc131b62e386a49857171c6154c6b963a2aac1238b5a98d30d5c2294c678286252a631c5710b2d316e0d7828a95bb2a4c515ca3102862b82511c4f70ada165a344c6bf0d11282e4fe8a2b02862b724fec13d0292288a203c4070b6127a611f85b0939706bc15f828a8dbf1b7c61749c58a5e16624dac6530cc9269e23484a29343061c4d146d583ea07f415143d58ae20f542ca46a58ade182a34bc6970daa1a9424049498ae608942cb490d894e2432301c6030dae2edc145490d89f612d21f2c3e5006200d45058537121a164c0ef490d8a5624324a1c6c10c36014a1f2c52b07ca243611685988c3b014c30e81648ebb046c038445d98ba11742f0470f8d2218c636286308e171114038462b8d5e1a7222ec12518b50f96505875d07ca167c22e85e10b260a0c4fe89bb0b52167c29b852b008601040228047129224444d3820b13d210840f583ff0e1d11c6363862a88bb11c41f2c3e507c21172313c6570d46189a238c5db0b26140c238848f18c6010c4a18041121a2684022852b0a6e010410589c50e1626d24d0c045134111c622e83d108e214ac0208537008a082c02189cb1376252448889a70e17099c0f5870a98cb032c07a44718bd201c4220847098c71114630c3e500e11966361865898bf1abc3324c5d824e316e0618070941714ac11685968ebb167c29585010b2a1d6e1a685dc88bb1174502447188e2282a30ec6430c3110e621c80530c3a1a52119c75b0eba01c209bc12900e104d609b801b026908c6119823100e130ae2f4857d18553166334866f0d41315e2f485cd0aea182a620cc410c151a3e361868e98ab04a40d480c700e1314e337866898a3086c10446af8d7e1aba627c2c1051517d615985f48d9b1b343534c4d81720262260c317098117ce2a285f298970f441d94c4986b20e02623c34b00e117d62f585f4988b1874029465f8d46197a621c55b186d31062d2829a8d6715cc2cc451d8d66147261fc56f0c1130f62e78608987716f442b46138c261b2a289c5130bdd30e60dd853a986f1a642fe4c358daa1a5a619c06900da05625fec56f0c1d1a6636b86130d321152225c05317fa09e2223c55b0bf9108e223806d0895107621185a3083930c61b0835f004d30be2b085fe985b0d6460a4c2b859e182a614c1a1033612da613c4a9095a05f234fc54917e2077410f817c8c2b185434f4c1186ae159c60885fc984b1b3434c4c23982617f21aec35d06b6009a1f6c3ed0d313086011813285fb021c17e80e1004d307e35686d8983b12ac25680269837116c2a885f69833162c36586cd0d75305e36986b8982b15545f44c1386aa304636b86130d32114a607c55b0bfd3036253854f17d1302e297852b05620a6a604c6510d5b1b0c3564c07835e07c2602c52f0a560acc14d44c5862e1312601c1af05211a0e34b86d50d05300634b86d50d91194e35f86528af301140bd857917b12ffe13b805317fb197430ec6b70c392fee17a832083f7011426481fb02f92fe601a819b02ba05ba0fbc045033a07dc0bd40d781ae03542d84bf7846a0a6a5fac5a50b5e106a5f9c405081a16c220bc4cd068a105a5f8c19d033607725f7c54d0a8e14225f6c3a705f60c7a5f5c50717d60c94191839b05ea0e025f5c33f06820e02283c3a70a0d2fa62f581b50a752f9e2bb8be586b214ea20bc045082d03a606980e897c706541384be181a60484074441782fe00941914415882e10542d84bdf86820e6c1f74bdd808e0d140384b0d962a161c5864bdb811e15540ee46438d8e190a5ecc19b008a05740bf4bd783ee2f56022819d030119e6362867897a717a42e38bcc97a30f6c038428d851a2f3e33386150d3e11525e6c57d059a182a2a5c5e70a9617ca141c281050601c25e5c0d101dd1ad603284488d0b1a1428e86150d69198636a866097732ee42ff43ed8c261b5a1f3c3e700d20fb2331c5eb036a0ac414f45178cc6199c30986150dae1a7c2fe851708ad2f262a8845e978f08d412f4bc5894e12d25e1c6350d82188a5e0c27f04b52efe1a485dc977b1b4c3524bbb8bce154c2f94bb98dae2ede3668662976b179c2f945f98bce154c2fc4bb383ba0b6412c46d38daa1b4a283c2fb064d1416282806f0a0d) (ReplayFast.packedGroup 6 0x3586278856d0b29357e2b78c3c9abb11b466346cf98d2185436785ee9943169412c4bb38a7e17ba40dc235178e096409080ea903314fc40c8ca10bde0a942d985bb103620a441b8827846a06d42a78bb2903716cc2df881a9033206429f85bd1942209a0b4c1e503c205a40db802699430aac2f748198a7e16f42f785bb0b7e20bc40c8235054a09fc6504d5b8aaa0e02675c54f19d5320e2f58c829ab3175c2d840dd81ba036c2d84c9d80ee02d40478d27012e0d642bf8c9c9aaf0fe46aac0cb01cd0e2e28f852d07090e0e1c5852507050dfe1bf836f0a75354e11d81bf0541354608f80ea82ef12fc0bb461f8a9e12da258c61f02ea079c04b437389620dcc1874ca5804232925f7c5430a152f961a284cd17de2f94190463b8cd618ea1dbc3f905e60c121d8c3b1076d353e1bb83f09a9b03041f74d4b86f20fc26a4c0f3000e05d26a3c3450649351628f852d070d32762aa8c9c9a8719b43174d41824e113a5d8c587176134fe26c83069a7b035c0754d3b8a4a14e40ee437986d60de429d4d39832200b401d8107188934de06f8079052a04e269ac4b3062134ce06f85b09a6305840b7419b833605ea697c4b30a1d34b606980ea9a5701e40474d29810a04ca279c2f50daa13cc1884d2780ee02d404c4d258a3a1b6c2ff4d2380f603040474d21834605ba68fc10500ea033c311863501e9311e01b8c4680eb01d404949f1867227c268ec5a50b5e107a36ac33f0da905960ad81649a37048c078429f836a0a7a68cc127089201a40ac4d17823203f268ac0b70139344e03c813297932f245da4d11853a0a7c2d2852f0c15343e6228d0e87ef03841fb801f0265343e34a84349a1b036407d4d0b86a2143a684c2a918b5341e1588cce9a0b030c0ac4ccb99960a3a681c1b30419320e11a8c8317ed340614a85b0986330c429d428d855604b41464cff887a33c2670c60d0c1e1694670454d8a9a2f1267ec1351601302e165860d0c1e16946054cfb8b8e183267cc077004d33de259850899eb172467641bb859206ea679c2c904360baa678c5cb19d92ece0b68bb3053533be2e38ced84fe1782675c16d096d33a611a829c8d331a643004ccb8a36115a0e0c1c1053d06ee0dd8cca979f04b45e748918a720782425c84b10d60a9c448484b855a0aac4254bcf979e1a32673c35908e533960cf818099c7019c035815899c314bc14d4cdf824a0564033828499bb01941f84cdb846a096a66cc2930269335e08c80f899ab05b4669c54f097533460328450977b0b2c6664483885218045de8482999f06d414d4ccd836a332a5ddc2b31775332e1578bf699930be41864cc78b9a15d43044ca78592329a662c27f0bbd330e17a831e8aa3116c2a84cc18aea17341a1835109a132fe0d0817a997b0c143368052997710ac2004cb986860d142ee4cb781060eca25ac4fd09690c2e2a6830b178932d603f80969967177c1a885e099630364657c11b01f132b60d685089927154c6494cab841a083c0dc817e8c9b193430c4ca9824203b2653c1bb0535329600e81309947035c07642178c32193410b4ca182da09624fec9fd1761327e2e584410bc132760d9853a8aa315442f84c4d80fe313264dc07f013132661e78359075d088e2e386088443088c1108070992f0b3464ac57d0c1d324e15d8bb49923173c5e64c8f8566152a646c0bb0139322e2bd8c3c991303140ac4c878af611b43044c85835614225b1c22b16c531c601180f898df036407c435586aa115a632c41d08360fd407c4c41835614325f5c5c717b715ec3044bbf817202721d8c52d07612d8e113807093fb2d8c2ea8baa8dab0bd4191421d86aa114a041c0410105082e10e820a8d8f129c5df469f808a1a7a362c03117b512d625384b48d8717a462046c1808e2faa204c5a308111afe2f586d48d7b052c4fe46b780763192358c54918dd1a8e2e58c708d1b0afc6014167805a059a0b2c02d02c90c1e0178306860b00bc1824309805e0c2207bc03b01ed03d601d80f481e700ec07940e78056039a048c0390121024e01c8092812b00e404a4177807a05da0bcc03d02f105d601e8174863700fc18d4319807e0c6233ac6b70ce9192e35b864a8c4b1adc312467d8d6e19f2324c6c10c9118d636086348a3b1afc28e468b8d7e1af233bc6c30d1919b633686768d0319b435846738cda1a2a335c66d0d01195e351866a8c9b1a8c32b46458d461932005c6c70015188636386728c3f1b1432240538c42014a30cc61f00a5185e30c80528c23185c029400b8c22002a1cbc047072d31f60208c7c87b315241ec4c6d8bd231b2352c5e90d4931360208c4c8d9b151c36643e58bce0f925fec5e917f917ce2f385f2987f17a461f4c3d8bd230f20fdc19d03f515e60cd85789853129c6144bfb808e2fea60dc5e7183517f62b385fc97ef17ac5fb4507808e141a5f6c04717d92f860198be0882f068420b40e9806603a25e6c5e9179905ee022817a82fb01140be417f808a05fa0c1c04503050c8e0238322864f011c1934321808e0c8218fc047063d0c9602383248c1b17a4306460b8bd2182a307c5e90c1d18262f48608830301140c042a38bd60a8a047c031011d0bfe25582fe81df00cc07740eb806603aa04dc0410135135625484d4979700cc5e540fb808603ea07fc04301fd03f602180fc813b)) (q (ReplayFast.packedGroup 6 0x1b1a107c1a9041d37360538dcc82cb061c0b24a0f8172283a1dbc32f076d355e0848d5682ef06340bb44f3869613ca679c2b119e538d61a4844c9c670e8c6464e23868a388a1b9c34f06e5385e1a28e169bbf049c6ef4dd7834a375a6e9c48f1ba534be0d38d2e9ba30d2c6e84dfb834237ea6ecc3491bb10c3e24d830e8983158c2604d618a86358235bc1030d6d389605a8e2481bb00e406e40ff867e03fa661c3491b1d313e19f8cc2872f0d041cb43e58a460f922bcc15d0af12fee19f8bfa97730b045dc8c4e9c63171c61f4457825a115a361c2cb0d8538be22b8e2d87da17fa288c5110a2a180a715c35108a104de0d4813681f7042417983ff061203ec21a4e29869a1132713c34107360c92712c0771a4e15fc04b4943807604244a14e23899a0c82710c0bb0746326a70fc57f07650ee629785390771387606083771a55386e00c83109c33147c29781dc810b021c042853a9c2f131c1ce83209c2b102c239419b82ba066a709c57106b238462a3853a83eb07d405c808286d30d4c1b4441b8b461782204c41d0b96102420d4e0f895612a42d585a1083637fe1a08320841f069417081da80eb01d40678dfe840f083c29782068d2b311434a84369c1b379c0794d3381c234ca0b3c1c70a75002600481669c170de404745d98bb2035a704c3ad1a4d36ce0608db29c0f049c22841e586a237f20edc1db0a4e0792702c0f71c0718ec18d4e018482039a6ffcbc301e537f60938c8a9bf713340bf4df986960c426fbc345064537d6267816e9be70dec0474df18252176c6f7c351089937b605e808e9bd70d242244de9835a01c213bc107033203cc13b8de78cbe18e26f2c0730142024a6f1c4fb0a86165a384c077016a023a383c7090e0e01c26f0c57b0c1d377e1a6849b089d377603c86c49bb7034c6e3400f801e0054038400d801a004c038424b849616c2187c34d018a0fa217bc2f7061d37661bd830c9baf092c0b7424d81da09342d84dd584a632a203ec25317c101ee03d807d0a75374e1a6811d081e11226e8c4b3061d34d61a58d349b9f07bc0484dcd871e024a117c549045d322e01880bd00e119ee19582f306320c14310867a83ff11bc64541f583ea07fc29d4d2f869634ba322c48d02b1186630c865f04e105e632281789b9701a40338311004a05ba6e4c3a918f9371e09180ea8d6b01a435a4dc5875a326a31fc0af0c7d283e0fc817d003a026a35ec6bd141e0504509495192a205340a088e290c714cc25384ad10c6023c03380bf02de07726e1c3ff128936c603f8c1c9a3f028c68f49bd92ae11fc4aa48638a66218a490c92112fe26f4124891e9343028c483486383c636ec0f0410f922e043c4b848618206032c079485f894e12a442f886309be21824c6cdb1134226320b2c24902c93706089810b124d36fe05a8077012d25464a8813f11d936f601a803103c521a629985ad094e12b40f081dd14aa21a232ecc450baa197413c4dbb894e12b46904db9824611426dbc0b3014a241a434c25b02dd045e08b80d101d5219e4348866924336dc4908243123136de1228247130136d605d80771b670ddc0474db1832606344bd461d82b618726d7cdaf0296050448a4daf924204f44a84dad815202c447948ad86f60c4a454c8a9115926de4db88ed029224824dbc14b136d36ae0098055011d095612a8a5c9b1b36740754bf197e205fa4dbc14d11bd26464c889b70312268a4c8c197031a26424fbc3431b1925d64ba89ef08fe27da6d4c92708fe24926d3c96f027a2552489c92307fe244a6d2c11f01e1368e07a870f0865368606980ee90d313644344d9f8142311252ec4a7095a29726cec01b011d25ae257896a9b37041407a48ab807e00ec49d48a9894e12a445584db115136662d085ab095212ac210841f07360c826cbca0d13f617544e44d95894e12b40d3816e9b27277c1fc89fa9b2304b422a422f845e16626c7c4a709560c426c6c4a90956102c1914d8b83d6085a6c4c9fb13e611fc4bc4d8786e20d1c1874d8584ce24c252ac03314a9360e09080f098b70d1c060837507e119a63348c5a9a9f23dc0a48928997303046a7463f928618fa326c64d042929de5fc820894eb03041f4475b8b420d3c3ad4a738b4232e252ec1a502dd25064f189f707fe250252ac0d300f23072488c4a709521d5e036806b0a111cee47f814912591cbe1ab845681bb00ec06e8a548ceb147c293820c899f153c5e244138686113207fc2f5062103ee33a869481bb00f4531803f14ea244448780ff023a104c1a180fb0046037426783228833037407c40ff81fe00fc53a841914f903fe01e8a63007e29d439784cf01fd18fe31f815281ff243c48880dd01fd1cbe53b803d14c600fc53a86d514e6360c5ec841714ba12e453f84af0e5e1cec21587569b07105c6c1811b0bc9360e07d8417004217946c0c19f02fd35fe068811701f535f626684cf0bb935ee11d81bf0535134626a8cbf09a112ee25d81a7178935e62aa81e29aef02dc65a4d7585962ff26b9c59b05ca1792641c28300e2140c2f245d18ba2320a27bc56d09ee16526b8c56f1acd1676118859b8b3a147c2cd4d6f8a8e0f742ca4d6d85961a942d28d068d2f1a5c6344d6b8b9e18326b4c11b01f92f9e2548be69acf0b2c3054d65857209626b1c2bb0bf10a2e2ff85190515) (ReplayFast.packedGroup 6 0x21b42ef4edd80820114108493984d224e2765c5a1094e12a476585de9b0b12a4256819d02fd22566c2896490db12a425681a102fd213e44a886d0556213a44ac2ad054e22524a2c935128a12fc49d4d859b0a258276dc565057e09aa76cc5290a660b7c16982089daf3b5c4b649f193e20cf419d89ea93e327c44fc4d87894e12ac6c34ed792c212fc4bb49dd9dae28324c3c4a9095a36024c1c9dd095e260a48cc98707f2246276bc9a5097e279a76ac2531b0526ae50689df095e263a4cbc9ab136111760d685a1094e12a4656845d132d25f64be8ed3829204fc48a4d938356142a633c5330a4208b40ee49978a5214842cc492d9b2624b20bec1a102f925f6633891692d706440ca897c92bf16842f0484192f612bc4cb422992d6257a10fc21f0452309a2acc55f0ab221024d5c91d07f226aa768c98f1392091c4964ecf8342309a284c4a7095201a403385089d9b161c4dc4ecb8bc20d446424db181b236c2764c3510a113b1e1a683ee9d8b0d3c28548bf90da039445f4ec38a4e14bc2cb4ec188d6183275fcb11175211fc5d14b99973229225d0c5010a0601c25cccb11029204fc55b8d2d15fd29e65d08a79071e2e6253ecba5173a0e3c53e4ebd80b6015c2244c4b8ae2011c02083591895192e2ba85cd0c953aee1a1834d075d3ae6021804708492ace1818ab295b70ffc56d4eb7811e152403d48b9846a22e275ac12b0cc5114e1ab84530c561312759c0df026531461668c50939715944e542b7856e17da559c0e51565070604b8cb503813ac61a083229cb31b242f7450b8952129c28544d389aa134c17d8d7893970afc4e58173136a07c2628c1b318a138b60d68284898b158c26246c38ade1b0a628c57d18a1209e15a8826982701e401345d1846a304c2e84187807a061a692c3450641194e3298c068bfb0b0c3bb43ed87da17f2414c7b703761dda410c821058220a2342c1af1cb1159e18185410d090d4e2b383531a491a161de86849bd3136440340c7818e0faa6a4c2cd0d4922e6157829c916f38b422a48b3916622e426d88b691ab137c26c88d4911f170444744b58ade171c25a4c79875e31561a18322896b150c27d8de318f212d42ca8c550bbd19261a78de88c3b08b42cd4187830e187231ac6350c923522757c07301213ab608f80e89d5708f41514e9f8c5a039a738c35907a20e0272fc5471d3d39262538e70860f0cdc1834e41829239220dfc1bf1c81375e2a38e5e9177170445d416182c2375a754cbdd00e201041d84e9d84f63a72747c21b1d1d3a9e2a385969d4b2f0c04843698a820da261ec46b18793a8e166822505cd3a861a683e89adf183c28f8bb486b70f741c383831a8a0d6c6fc8d6e9d3f0f742cc4e9d834e098274dc56f1c7d3a6615f877286d30c0c1b44cd180d23342342c3530d090da61de83689d2f15741e185889abf11ac6af4e958ae20eca2c6c3c30b193a4e2ad85889d2316cc64982c10a2e1fc2618c5711861368e0848da2878b0f141c84e2f87ba38fa28cc52d0711145e09685170a31151622f85448a3716dc3ed45198522146428d8e2e88af0d5c22b4d238a9208b40ed8e191a453a3e0d981dc9a4707746918e3e9d0f0f747434e8d825a0d52745c549129117fe2b385fe9d130a9c40e4e878a8e1aca742c49f1c521282741c1c3039e14ea740c147146139fe1ee859a9cfb0f7425047e9825a1fa273dc5490b2d13c62b684f0903708d412f80d3103539e60728ab09cef04940ac4c5f89be1a3462f86ca89e3150c2784e7583420602739c17313d139c62548505141937b603c8dec8d6708943594603858615a40d786029cdf14e410645458a8a17da278c4f10b2d39661ab8e589cdb182c306857b08e539ae29781e09197139c4654a0f833a283a734c0b70131399e5bc8b810baa2d6a732c5cf0b61304e01a803304bd180660986009cc72de45b583f9155538e62b98e3887e7107c20e83f3064106e620f841d0b5216ac1fa83f3008e06e261cc5e90afa30e2730cb11156e052452441b9837214ea726c54707a2393272fc3d106b20e1218ac3470629392e0428e4a9443053c5104e5d86920c52342c68506d11aa634586a88a3b158c1ab851c9cb701b41f54307895e0c1a72cc56b0a39192e022804709a905d60ba864b0c6d27a62ac84df098503be06b80ee837b008c01289e8837306f40dc8026999701e409c4c35986a19846654e578cae18e272ac12d0fe530260f88c090985394e2ba85cd09a5235e2bd88d69ca30d2418648d786b2235a727c0350062076a09dc01f027539361ac83868277008c09d4e4b9a6604ea552caa5146e05245834e49829e2c1a723c1211a59236e0da8235056a0a8246bc3cf0769234e46d88d309b6235a46cc4e711b10df640487a302e61dda1b6c36d06fa14ea722c07b011d390e28f852d070117262e484d29843007c6104cb78a5e14cc29c8cb689a334cc09942ff89a214b417f4e418476008415144bb897614345e24c29985205f271fc22d0cb715242cc426b835e05cc13581f10ca6196a5e8c3df17a122ee2da85bb117538f60d6850e9c77171c3054e398366152429d4d79868a0c7a690c5551af234840f04021803a00840994c6187c631826a5c0c11a952f960d08be4849b048412648698a4221a271bc0651a5903ee19780fa90c7148443146c78a42))) (q (q (ReplayFast.packedGroup 6 0x5fc25384a902ee240c4b1896d0d0207e417983ff1dae0c6c44d88c30cf20c0c348843282ef1264501416591fe02b4005896f13da12344f7415b91fe028405684a9095636ec1938907075a27ba097c3411b31034608f81588137047c24981588017013c0bf80a9014606340058dad11ba1a040fc88fd11d2026c47882f3097e0344470816511c6033c097815b063618ec6cd415b813623c41fe83ff11f623d4247834d02461122097c00b01520344470804f1b5a028c46e818d03f223a434088fd013623c425f812f02fe0bcc020809f0b5a12a446f815b07fe23d41a68137043e23ac12e88e7048e099c42341659c4223ea0adce030d6d0346054800b031a36b434088fd014623740fc88e9013623c425f812f008236c4068412f82fe129c254803502b61d32068c00b0152063405188dd03f223a46d6868111fa026c47884bf0a6616b425488e3025e23b415087b1051203420adc4af11cd04be00580a9031a028c46e81f911d236b434088fd013623c425f817f0396239c25784a709521fea068c8ef03fa38cc47d400b831a02c400589a103a201040fc89cd1336034409781cd130a29540b28924825f02c4005818d03a227340a0895481a302c4005818d039a26144d081f91336056c03b81d1009a027c32080d1127a12c4097826713b20b644e040d18062304c0688dae825f013404f82690961002e051800b121d026e1cf88ba8017002c70e8e2113fd01260bf8301130612fc420400b808200c403b8c1d031a07e434081cd0092027c2d68313025e026c0f386bf10da22ec45680c902fe12a44978933126a24ec4a2815b05e605dc3d8800b0c8d22ee25484ab1bfd22b603b818d006203440e88dae90db06343408a0c825f063434081cd07460e7c436400b82fe00bc25384a902b612bc005812f119121b60c681f902fe129c254899f1316278c50384af097e1fea340c34f19090c4e0c68077008200c460e81cd019236cc18944ef85e60c62189c18d03f2012c026809f131226740ad83130136079c0fe89db04d205d60ba80f286270e8c4ff418d815e26e20bfc9df1986277c25384ab1bf20c4c0bf868103190f2e4c881cd1319063618983cb031a13bc0bf886d1dcd21865e1886090db261c48d814911d10f2e277831302fe3b9c49583cb14ba09440a589d28e8702e44364681879607344c3899089df0c4c0bf82550797261c4c6431382fe277c5018ee7094e12ac1e58313115a048445d88f486270f2c4ef8a03094e12ac493831306f63c2447a43cb8796277c25384ab09de0c4c4ef8a031b0e3b9c23f837b029223ca277cee7079611fc0bf89df1406361c25384ab1b5222b40908f0b027e23ca1e5c9df094e12ac78189df1406361c77386811406277c6c389f102fe13bc77883cb0d2a3b9c089826f123e253c3a188ff00a619cc09f89011246391c4a949019b0e24040908d2d12b924061c68925122a0f341c785871202313448e494f9dea277a48fca0313be129c2558f09115a23fa1e5c6951dce044c13789df1b0e129c2558d8f062601b41bd8dad0e86014c33983cb11e604fc0a48f0a8e8700ac016802913f2237a34ac98713311a0604f89a11b5a01dc6f944ef89de247c47e44ef93be3bd4501417f93be280c25384ab02fe1a0427788ad11f913be4ef8a0302fe1a042d085e31dce26fc6c389f1094e12ac18980ff06ca0dec47888f511e623ac01f85d508fe02c43fb845b0d2a045c46f802b09dd1a56478803f11ea16842d5842111c20ffc3a1869482ff14cc29084a9095a05fc0cb8199032606344d4897f1326072c5f8417f830a12a425689c7031605fc4d146818d02247e77389df029204fc4958ee312b51a0677389df0d02052409f891f1dc6253a340c9bd1dce16842f189bf13be280c6c389f11e121a044938d8f00da22ee696813f12ad1a0677380a90052277c25385d5027e03fc3fb8d87094e12ac6c7831300da0d9422d8f0b09de00fc4558117124513be2538053087219cc34083cd1e1a22ec2774f0d8b7a2352785c9251a5a2552784c1491dcd26f677389df1406361c4de81491b513bc677889de937b3b9c4ef8a031b0e363c0368d2d027e26f2783c3e10a11370e0d68c4693f3239c12a88ea93cb256409e8928938725640a089ce81a3010c0684999807e00f44cc49bf822604444e149a18162268249cc9f91b862792433c993127226fa432c4a7095a338c0b7485f8952217c4338edf09ce2192782c0cf1b453c0e1b283129e0312345044eff8562329a766cecd1419219e254886710bd3bf6290853303c13bee4ee873e990b129c2548c849df3126c7744c858b26321277bc9f507fe24fa77ac4a7095622b2779ca0d1d9a27ca777c5a10a523bba778c4a701fd3bbe16b860a9b2714a42538521095214146c985989dcf3b9c5044eed93de0e3c4f14d0d82323432609c04301b2304a775c0c51dd3049c0ac4ee793be25e46c7806900da19145014ee5817a0562771c0d31b1e01b40754ee18b4216ac0218047084133e60208cf89d9f0ddc23340d181a23072762c3771d63324c2314dbb895212ac7584c27816e0562609c4ad095600c460941f9833a07e4613494985723652436c1fd1969087e2d681cb04b636ea0d0c5290a42087c0d08ecf0b2d0686436852112921acc0d08ec490db16844c3886c9dbf136c26c880a90db) (ReplayFast.packedGroup 6 0x41c13280f31bce2f8a008c01108b919fe0088ba0896b004425a459d8022167233dc0111d5119be0088c308c9300445e8464780223182322c0111905088600882208c830044363463f80222d8a17ec01105f918ee008870a84630044118435d80220d72304c011183917c60088bdc804f00440134071802201c20b4c5eb0269003616b82dd05b617c45e08cdb04c2169411c8ced0bbe049c0d385010a9205a4006813082d3004402a80bd027605a22f8c0d30be204ca262c173098917c616e82d700f215240698d2903c1178e41082c5058621ba043c08706c514de2f48e64898b131460f85fe81e7041c0794093824e024a004c1930011061e0168186896314dc25845c38b5205e22b4c11902b1154e08c864489a714b426944ef865613ba030c23500c114e62e78ec08a2702847574085810a04ca1adc54706b50bfe01282fe8963149c65b43c58aba0f12257c01106a206ac62e4433832a18fa18cc319008e010421986f10b7a17c438244338a3e14941d9430386062e3a1c4ce910dd50c6623b8047008229f43774309824636e40bc83078b961122141c2830b6e1fdc21487e485071f543e8842f0fb90266008828281030e6404e809907de0fa404085731c210ad60088648812730cc22740058c4a19f40498005063109c6086824704e109ae179832b061108ce0798e57058d07e62d985bd1161078e2d985bf187505e60918d3c82ef07b40f58b3282bf299453081e914dd04de10d8d03040e15e470c40639556052451d4061856a096202fc23904bd017608480f4809f199c62986150da2144c22c40378aa6076c0f0815f02dd00d60088071026e06ac2ef40338022010c3ae40318a3e14bc0f14011860e16ec0bb81f9006e004466a8724802307e40bc804f00be01740198031002200d401b806100c610cc66a823305720e240bd871f04c21ac410982bf04de09fc71e87511ca6157c135874c886707e4027803719aa1c420bbc17703f10e260fc82b91c9d0da653f8b8b03de2cf2189c539070907e60fc830799261c0a12ec3c3062e2e52114c40b0891087e0d789ca84230da43418c6883bb05cc26241799926087c1088033006a05e40bb87210e4e06bc748822903ba1d820bcc2110e3608440bc85c30eb109560a18ae48453087c2b4821102ee1c845dc8726843f013c1088c930e250846108817703f1084602782110b7a1c32108c2110b7a1c8a108c2ab0c0507e62de85bf0e2d0776152866e82ef00cc01a82af178d013e02785bd02ed06e636d868b1d25013e0278702831b156c2c54179806a00dc669417782ee00d401b8cd30e5905de02785bb0e6905962448608809f0aec027408994262a3409f8a84809f06cc2a98dbc8097011402085390a5a0842004c4af00120c1a024c0290072367a003c18d009205dc0c6809f1dd2013c0258049031a001c2d085ad025e36ec04489f513c23bdc0b281cd0d0209642f18a011b4a0e244544165831a0224025809f0a4214cc0ee85ad01a2096c4324089809204bc6dd804f02fe063400381d1136627d44f080a51dee2424384836501120fe4494811f057203c2044c17f0cf60e34693404f992601247678006809706340248177013e39da024c18d000e012c0b28089009e16ac29985ad0092038c16d82e1053604d20b2c17f060214c429083810e1227b405389088113022404dcc9308c90226025818d000e05fc18085a10b5a02240e6825d0136116c24b85e105c6248449688570b6621620adc17f060224b204dc089031a118429082e317690226025818d000e00c404f85ab0b5a013402080770092038c6498d27012e11842d085290a62148425484ab092e123409a81b9075e0c8c03782b110d1012e0c685ad009636946b28007031a012c044809f0036324c290853102fe0c0404783810b4214a425384a9039a118424b848d1cbe17842828d9710163b344f74089823e16b402480ed009a0734171825880970634003804b0092013e172804d9b6e241405389ae809709540c68007013e14cc00d82e105ca1b12024c031095a12ac67c400791fe02ac0ad831302ca04bc6dd8007135a24dc05589b107fe002c4b1809f01a202ac0508905013e05fc180891d132e050c044894d0cf60e3464d400782ca0c4c0978dbb11fe0284005809f02fe0c0425384a90d0201240038d8505ca24c4481897112ee258476b896d04d20ffc4b488c303fa08a465a825512f9001e02488ff0142002c00381f905ca240a003c04902ca1a04189812f1b76002c025804f009a05fc04d82e512e2258476b896d05e60ffc18d8e050cfe001c0bc409b8092002c1728930809305943408313025e36ec005809f1b0a10cc02485a10bc6087c4b240499b0a168434085e3025e36ec04d8d97094e12a443d887d10ea012449c421f895225c44bb8ed70baa21f204dc21f0b421a042f1812f1b76365c43a809b128110ce6c288950866251c13389a48867361416e8866825f16842d5812f08410e260bf84a712320fe42db892b122612bc462416582ca23fa189c15b013e3ba40c6c00b12f1056e47f800b02b6059424d849512e5059605689f282b723fc05685a10b56056c210841f08d222ec4f9415b91fe002c0ad816506260e240c68931093224fa1c4c971093227d2189c17f060214c42908389093225e20c6c47d01560284005804b009e)) (q (ReplayFast.packedGroup 6 0x8ec01340e38116171c32a8e6c81170fc4045848f0912038c2a686050bd223b40bc454d8116038c24483f111c215321c1ce35070515362c18c5710e2048c22683490a9a248a470c5e90b8e38ec458c52902f10e1e62b88b081c7244c045c3f10bd2160c2118ebd0d6a0e1c1a68dd31d8e11243a8857b06b204a409188e101c6022c17740e39d9607146a5408b8116038c49a48e1870e0d3422481230ea2324c23086bc870f108c64985c7070e37c448182d91cd91b4609e814b15dd0e1e68c83f119ce0e1c21185e90b061b44765855503a2071447082e88da334641c386d107e217a448282ed05de181c2398359126b15540e4853a870f324c1f8847308c20d641c3490388c224620bbc8fb0e2e05dc09e89028e4b1c9449a8a2a927f010464e807701c524f60a18145147524ee544814f144d24de2aa81e0926b1c9409e8149145124ce2c38b8a8a33147c28c492f84d2099c5ae490795a62b041318ac88973073425c424d8bbe035c12643f187e2122449743f19d620fc2470c6070a750fc623989070846171c2c186b507e224cc2f488e10e121e6c0bc87c69267124468c492f892224ba498cdab0c7d24be483892683fb07f45df492796222df40a08afe806b02fc01a491b803e3152487c141027a2aa2483c907121e048c48d8423089a12442448cc106a20d240e880f104ae12e42768b0f15fa04fc523492389da2eba48dc90f0246160c483891b124612246f78918924b28cc52685871485248e4838422889f016c02b844e921f0aec4874915922a2a6a487c90f0912118a487c907121e108a48fc4911a81246e1a6848f06230c4422749159576161c55a4907920e171c48a812309123b546598448922b241c2e385e9122924665d18b510b0e2eba48aca0302f1241e48389138912243e24887c6920f117c68c87c687e30d341f849058b0612a42538ec91de5240e54d8587157524066d389248d7b1af458847c7956e2c4409e8afe82ef1c5c47d813d1569057e0bb815f0f8e2d0a47eca9b027a2b9247dcb0d160923d604180970a4a007c63c48f3948e051c5bd4001820e0002189c527062523c63e788ef8b7a1f12476ccc311d5239e0a58aec91c323844738a37027e2baa473c14111cd23ae290853107011f1e0f78b2281c716b42d580e28f7f34ec1da43bf8f761efc1df87c68003099c000406b80de01aa474c05b00ae1132471c06900ca1132438c3510a1a01ae035844c908f3b1c1c246bd98e62a1c09f8a1681131af4044884714422a0a153c2a7055a21c2243c8c5115a14fc24385ee91bf25f44728ed311be04f447148e7829a2892470cb07145a051c56f479d92a225ca0bbc17702bd1e6e4fb82f688970664088844a89b31e7426c879a91bb07140e9853a91b3356c04748918a4a224246ac51f1cd5233e46a88cf151d2356552814d0296285a467ce4114590c961a183249197091c0c343878aaa0e1a464cac516ae09a4593416783ae059a462c8d511b223423ffc03f007a00e452f47fb805600bc0148a148b6337d469885b08f7f1eec3df435f87620d0c1af47a78252069414244ed8f4e1ffc26f87fa89d3102c26a44e189d213b427088ce918709941348b288f4f139c6f446098f9e1e9c154877e81c7038c30441bd895606f21afc57b076a0ec41af8322916315f465545b1895a16c2329c55f0ca519760cc865c915b22b43fb48258e1e209219dc60b08e90cb61968ba706622e52196c33b065a2e7a3ddc3c707861eea05ac041016a01c2456c4df119522a61ba8dd0867f011c19f80708cbb0cf432e489b83d207b4527489581820fc243ec0cf08b921ee2a38e7090db00bc65e486987fe1cfa433c1271bd5219629085310709093e12785b090b32cac0c48b3e849309141248b1890af06740bd46bd8112053435e4847828a051c508408994160222000c1eb00010d9e5d18a4906ce2e4a410ca67071e2d223f4c191032a2c5a12ac255146512ee282834517f612ea27fc5a50bbe13f427f80708f6309fc17447ad88da37823d2c43d134d0d761ae8c14856b049406282b48ec306cc330c4a70a9e14ea145c6610da60b04145475d81a6344a3acc1070196091407344b3819e0ce478284378b6e10da17bc5310a520eca0fdc15d03f601141a584b31d060d7417b4751824e11223a6c13d15711cd609687b28e5b04b43cc47279caa1ee2392ca93151604fc50e472388ea11cc2bd8e3a8e431fa43d6471f8cce185422b40b9816e02e4176431596d60c545b94433822210ca1ebc14f029a2a421e9c3d707a601c238dca39154e0524584471795ca2be42c38b028e2b149c28f8edc8e271dec16287628e231c343c8470f85821de2386c2c3057e1e92385c12d186d1c0e2e38c6d05a61782368c06f00d61122101c203073214ea363cb1b16ae091c5514645956e346c5d443e382ae05541f1867f0886126c2ce43e382ae0554322867f07c635ca229c17308a515161598544862301b466e42f986960be41884635835206940ed423784b208dc0bd407b8182071c03d8e0a8b1302dc6e24437821210dc0bac70f00b9000e2ae83c30b1100060c486350c460244000800302e90a4609682908d532f0c6f244cb89962f622c4c4810d52162235fc5c70bc11ac627d8cea87d70d1c1f544c5858a131230dc2130c351a0e2de85bf0e2918761ee861c88bb) (q (ReplayFast.packedGroup 6 0x4a60b380af025238aa0b3c919015e0d342288127025304a4176812319b21f1a0a9c0d91a2502be2e580af02a6176c176844102b202f45028179010a13442028bac82a709346498902815f0b5c169824d0882172c1fe8b11140a2d840578ba316a205e420c8167032a2adc56c802b00761adc31b8631188a18f41e48152894316842a6448f857e1c3a22dc53f1d2d09c60c88270884b040c6aa4311817a0c421cec79b08b50dae08f8ee4849b280c126840f1759093612685cb088232241b583a3073e10942d485c3193a39821b5c24d0b9610fc1fe838d0b06281456c8179156e123c35b8c5b112a0dac31b8b93126a19f41ce84ef173509362c184a1087e35342e585190bd2093425c860c849b17a42e584050afe176c1268e608aff17a42e582ed09730b2c0bc84b88a9f24cc5c1451988ee2eb2269c13f11ed13462098134897304d404240af815e02c45a544a1869a085606283ee812b029404a86270429123e5248ab714f62b6435486b688bb2d145618265167d116e29885290769104e2f58d0087d709941318abe87070d442eb844c819b2adc5b08b5115b22e1c57f8b21019a091c22e43818b42167c49a437b974a2ec45a943258afe39bc70f42238bc6088c44982bf1101088e2f18842831b303c60b818c8413147c293820883fb1d9c3878764812700ac5ff408b803a058c362406b992601ac0498beb084607f404581230af6104c64c846483fb01ac0498beb0116048c22683490b06331c438857b1d7614945e2892281c72c44524813f15fd024e035808b0246331c192809301c638a40fe84a081c7024c0358cc7064a022c09184231c520dec11180e31d0a116c693848e86f7024c471808b0246363411143119b3a3542111c0930116048c714858300d6331c438892501c623ec6ed813f0e2d038e049808b0246160c0358cc710e238a4071417780f2034c09c416b86ea0faa063c27f05dd024e03582230bd2022c2e388b0811705dc1c080c70b0601ac6638871011605ac1bd80931816074425c813506210d7e1a88c4082ef022c049816b070205dc2c1806b198e074405f8d2b011e21c400f8dd909720c462768203962a243c4738a8a82ef05ac0458177088a110c498417780d6088c28f808b070205ac0e88bb508c505ae063808b00d6331c2f48583070205ac5ed85a1193a0d7c1bb831082d70e040638093011601ac663858302d621c41018176870301ac10180930f8d031e0358beb0116160c063816b07010d86649836082d70ddc0b5438180d6324c6638beb0116349c192836194fa23c2063c06b19f61344049c0c700d60b74307852d0a3e33ec6ef808b024e024c24b83611c6a0e021b0c2dd0c1e125c28f8cc719f636ac0e684af096e248a101cc0b0269031e2c180c700d6331c4388ddf01c7038c04940c7840601ac111852d0a3e160c0458beb018e33ec16b80bd024e056424b838106c2386469a81a7003207921b0c06b19f6171c16d85de8407022c035822319f60b5c2c18beb018e02f40938dab02b218ec70c8497034e2462063c34d0936353204ec0a70166299a045c0c7011601ac6638c970846238c101809d012e15ec48d8c988407080c063808b0846116c24a806b198e235c192848e8407031c0458e61024e377c1c140c78b06022c1b0806b018e0c446638c9704063784268c2cb026a1f1a1b0c06b198e022c64b80c717b616842bd85e906be238c47a42038af6377c1af80b7012e007c1b08c78818f022c1018583018e01ac0fe8cc7064a128653e836399260d8a247ca7d06c50bf624b8158840701ac663808b0b06108c47188710406123c18882fc891f3a1472d84a0840701ac04584230b06331c4388ddf01c5031e1a680c683fb07f464a8bbe8107080c04143638f9e16cc3e6406380c62c2a188c34d092a0c4217ec8e111f504365b08b21156e2cec08688ca811701ac5f5836319f60b5416585830446022c17e813501110d8e035822311aa01ac2c18beb0446022c1b182fd19f60b4c16582230a5e147c2e381df091e04ec392448f9a6a177a1b1c52d0a3e14641c284950d6a3b1a17ec52d0a3e0bf435a8867108d0bf624b849b1a8907de0a6814b143905ae24a83e6811701ac67d86550115059e08581051501038e24b89188117324c232808595fe2adc0a18a4880d701ac6ed808a80d7160c04580e3091e218c0b5887118ae33642ba806b1a160d4428588e90bd202144888167026a037c4a28d3a82d7160c24780e310e217342ba8c5700d6342c211846d0116218c03c85e902d60714330836309a600940fb416b891e37c4045858301c621c462b8cd906a2247c17741678a9e17342ba80790bd234bc0b581671a66392c01382fd17da0b3c17f40858aaa0212247c0e3091e1224211448f89a2123c045886300f204d409980df123225160e882cb199d24462aa8be90269238649281491229218e268849109123982268c42301c7022c09a808b11c201e40718489091e171c2f4886311da1342431c8630bb62512431c08b01c6123c24488e110c601e42e388ed0bd21342431c0e311c2122424785c7011617a44888cdb00f204cc4318d32928b022c071848f0912238469580bf1231244603c85e903a20a4c69b81331c7603842948d59123123860718491091211145cc4605825211222a6c9110bbd0fc60a48a328477) (ReplayFast.packedGroup 6 0x2bfc0a28b7c83bf19d40ef45a988c2038a077c5a90b4616ac077470f8a9a2d1459281ef14cd1b7629389c48d0b0cbc19a8b8c817f02fc34246bd927605140a38a1a8d6f2324132826315791a26017802d163d1a162718e4482fb13340be441391860fac563427796b22b9c0a38a34842f09942ea8276811732fc0cd808a807300e410b43038c02104c181421783da085a311c1c903b214ea18ec1bd063a0ec2208cb59153e051457341df8366188c0ef44078822101a311cd030af2081a220ce190f7d10fe220843f00e109264a889668487092454a8243153916160ae808a896711fc25944df89be139c4194563965e2d940f78a6a8a3b2ddc1ff8ace89c707141bf44c1823e328a1a9c12b0e5d07ae1a982ad0556205a04ac1eb01290c8e012832288af2c2c51d813f15dd100e46385b7115d10065248b7d029e2ada1e2c8c511a50f0615c863f018d0e5662c8e8c836316f42d9888881230c5c2b1835708ae1a7434d86890d5e1a3c1ca8391078a130420084030b0a0f0427189430d0a147431181b1012117fe36e85fe8a230aac60786030dae184c40c428b85560b0414585111cb117266128c688aef15dc2e446b38b4a1782354c9e512e5134e4b984d312b119fe6d789668cfb2aac585813d15dd19ae68d87c68cd311843e3465d98ea2c121ebc3d70e3512e625c8b7c87af0f5c517814b1431000605280008a4b15c40de85251d761672292c5250a5a165232ac25b0b4a177a322c34d0ea1153e2a78b448c7b2e1c56c8b6116a221f457f4075814201d2313c18b032a2c92307c5bd0fb518060bf830110c9093e77e824f03b50fbe036806507dd09363dd824c861f0c3c3ba45fd8ec206cc53b45e384ca03ca2c7c34f1129044e0898ad48acf2ea456c83ff173500161ff80048ac32df42a0cb11029a292225ccb1102962ada0dcc1b9181d0f860608d2a87b31c44386857f0f710f464128766878f1f442db87e4822b045432e43bd99da16945e0435f8bfa1eda1a9ce8910550cde1e88e131c9a14bc0e2865a832714040c94321902616dc3f0430f8b6e1daa186caf1155e050c51e41f58ae20f440fa86cc860712e41c58e4a83d30c0c0f481ed14ad0c0e52c81eb15c508fe44d8a9703d62942108c5290a42364c2ca408181760202105c56f0cb5003e649800f08c2280a0fac1f5076506f6020804707610236220843f0c7d003e046822d001d0236649800f088210fc057808d015e16f4406408d8e6618fa007c5cb192602340ff800f06be15bc3528d711bc60af40de85bd0f520a343e941bd8fbe1fe447887f10f860844400400f811a17a422085cb087e0d7c2b78c3f1ae2151c75384050b32140c6ac83e10cfe003c00b82b9047d04ee2e28788811b0ac415c808d061a172c1af83e502f20a94181830f087e172c0de8c9308ce110409d820b0642180c2dd882e864316ec443430f887e172c0de8c9308ce110444c888b0e6e22d409d867f0a82082c1ec883111460b0c0d783528607023421f85cb06be06f472e8c930a92288c23383e502f202bc181859b1d86165c2b88ea114ea0c3c033809f0176077c5fc816f0ff6009419087ff16a22e4c55b8baf14f62c4459d8197066e042c6c541bd87ca243466481bd1ca10c0e1af8549144602341868441054a082c2de84fb1cba324c23385cb07ca05e418183bc841715245118573036631ec105867e877b227442e8ab311990c0e649856109f6397423385cb07ca05e444783c71c7e15c42c78567105a20e41de83028b1f225c4288ab3114d159e0d782c30cd2227c2b388d0878f119c27d8e5d0b960f940bc83c7105a20745598838878f11042c784fb111e15241f282c3078e0f6433f87470c021ca21e3c4670b9605e421f8a75061e392c35e408d86be0c341e382b90882172c21f82a50bc602342cd83e10bbe02642df8718811b13ec04685bb0e61178e649888b0e6e0234745860310610f1e2de835f061a324c22082b9078e02347458c93054a0ae42f185c51039178e30185c510990f1e2e2871c861b0ae41e3420b8a9215cc10586b28277152421f859b1d86165c2b88ea114ea0c3c03386bd03be04ec186890d194a05ba1e3c3c709c316f42df885a811b152427d867f07c2023471f838b0a5e372c0ef43c78572324c21388bf078d0d7e15c80af06be0f262de85bf10a90f1e230864486bf02bc159cc93101909363e083bd0f95064e27d8e1b0cfd04a644682c110f104464ee874e815f02bc15981cb094e12a42c182a505be0b8c7658e4909c204441af8a02822305fc01784a70952160c1fe898f139225e472489f30326044400588ad078e09340948a0886bf160c2548ecb06be109c1dd834d197236e464984a709521cec1e4414982922c4a2e1ca7b15b22bfc68f8b10863b0c74013459f84ca2a8218dc31b15b9052655c81491495121e29f8c1917650ace243859f056604d22cfc0af090e07441718461175a10340b481791cc1121e057848705c60744071457f891e0b143b3454d94e207a40f68a628a332ac451f814315e5095612a8a9a8973148c29a8384815f02bc243c2bb08c10c6e3a68b0085e70bcc195831a87e30fc454d441986b231f21e4c4871629001635b80050c6d093601f861700a6188433582f31a7e0c6a0b3cc9308c102be50180ae8253102c4f340af815e059c09483511c0d))))) (q (q (q (ReplayFast.packedGroup 6 0x136504807b009a026c244817709a5026e2d085e10136048414b8ced01d1026e2d0804d00f605fc18085ab0a42146c23f88df09160c0c04d404d809a082c16f8d1b1bb6236a16fc20b021a0a5a105c20b0912280a105c20b052f14cc02685ad054216842f082d30545082e2d085e1009a14cc2d6820b05360b6403d82f7041601e46d985a10bba16b414b8bc11b29082e158804d9406168424485e10416013214bc5290a6614842cc85090d89013650185a10912178409a807b027a0b7c09a807b009a04f633f8daf1296051448b404d9406168424485e1094e17742548529091614842cc8cad14e61a54194807b026a1bdc14b898712920b4c76c8dbf009a063c4bc817f005e370409e864c831f063c0c4897a85ef168429484a70952177425285e1069e1a041f08e5f19590a5e03d813509a6122412488df0b4217742f081ad04a60b7c320424992a2092447281471295082e6768d8282ef11fc086c5a11bb6391c2f0407b82fe0c042d0848d0922124c63f85e111d606b4092810d00f602f41888ded0e1217c417b895913da27d449489e112120fe41c788a1025a221203dc4910b421784086848d026a01ec13f8da4821b14cc2d682e105b60a6a03dc95911ee050c494405f845a017c105836e80bf0dbc2f4856f052e0db402f8415124d017e0d4836d0ade017c0868e9a80bf15bc2f481771996017c0e6865b03ae01ea1b7c36f06da17cc230445f802a015c075441581820ddc75b436f86da249c14b81350eba17ac64e81a9046a179c70e847508ee117c20a836f1d29179e1b684b88b8704d46948bf6852f08b41b680ef06da0a5c175450d8fee1d2426d874a852f0a5c1b68560852f0a5c09a450b83a211fa267c05b00b2142a264c4a7095220147248edf0ff907662b781d888271fa430c43b39aae350c1db424d87160eca032c24d00c90f9e2098b86878b241c1328736877f1e7c74c87b286db0ae40d4c1a9077e324c1b684a709522754724885f055a0f121b6c52918ce08b46ca8e7a8353324c0d442b78596198a0d4c46103510a4e3138858835300dc1df83e70cea0dac493410d8bd60f840da8378806f0f9c03c80370bd60a4c67180bd1bda06d42aa82b1021a323c15b8d1306fe008411e81a918090436230810c835305bc16e86c4821b00dc1f382b100f204341658eb3199d043601b85eb07ce0a4c6198ded036a133c0d482b10aaa3b9409383a919c63ab464e85c301ba0db45be8ba314f62d8455b8ba90672029c0158245022a2ebc2868d2f099204320d4c1a906f1133e01b83e705260ac40da8ded0bd61b0c26745c3989211da149cc9307ce00dc14982b1199e037c68945458eba12e2149c3e7006e0a4c3ae871a87cf0f9c01b866307ce00dc2a28ce305ae0b746a985a991aa076c4488c0d02dd15161f383bf01dd146e4db88e512ce053c48b447f9a9e25ca1f3c037177611841f3429788fe17ac1658297099f384c23b447f8a8a118a22bc0c517bd0f9e1df87310ac20efe1588036870f339c1d941b7803a004c00d81b70cdd0e0609687b485872cd44978ad2847f19f43688719152507a6036806f050905862678160827b07a409e823e8277213c09d81ea842b0ddc1f3420386ee29d20ecc59b17de16620e2ccd11dd106a61d0821482bf0ab4155877c82770b0c1af82ad0ef9046e238875880cb0efc3fa4037826a00dc0af82e505be03bc09a803702be0b7c17282d9035201943b08c57045a1ca42a58505040613b409d87da80cb11d423b803702be06a416f82e5043607140e9822d0702019408d828480cb04d41c385e70a9601945f3850503b2080a1c3cdbf026a170a1c0c1a90ec1076627681818a36202a0afc15f006e0b8c0c0813519261c42057c0af00d5060601b815f018603420afc03703020ba40e882bb02bd060601b82d505ba1dd2066cdd706b21b540fa4037830200dc066813519be1c920c0cd83006d03be399845680cb117c2fb4037819a019415d803719c60bba032c065019a04d4230808480cb03bc03280f081df033407782bb01a2057e09a85a881df369417740cd99260e0406682e101de04d433440cd870203342f481d919c63bbc16b8c9d18ae0e1c0c0815e83b30e0407780cd0bd204d4176860703b2118c3e341d9839207640ea81350f8e0ddc1bf85990e390ea605e8e7687030e04077cc931b0603bc0ec836b019a04d417686070752118c335846306d617a409a8a0315fe391439080c11d7d0ea60e481d508c20dac2f48a031a360db41bc8b1116a21a245b08ba908fe2e8a077c36b1b060bba066cc9301de02f42b48e7706d604d41d482d703aa118406643a981de0dac1c0c1350e2103be3ba8135057619a43ba82bb08ea03bc5e58477026a170c3848e25075a0ea41c08d1b0841170e1fe838d08c2170a3bacc930e5304d439446f7923a258c09e894c88ff0ce423f86f708651d86090828482bf11840af830e8e9f235444883b28e9b0c3c19082c505861e423a3c80b0f3e203c74887b2841f083c14240378a9600da39dc5cb176a003c2f0473784d22caa399c7331d022b82399c141029a28a2398cead08011cbe70e81f68d6f1adc4648acb04ce2cb2204c4090be21792394c461124d1c767248ed110bd1b46368814515c107de03181f71462053c549471b88c212e238cc14115151c462308675956e) (ReplayFast.packedGroup 6 0x3044477417f8ab6121a0adc15b102905de2a384f682b701140198cff09c100ce019813d80ca04a640885b70fbd043e2d9880a80cb16f42d987dc808b16cc2de88bc8067001c23284a308f600cc2a383e50d9a15c427b84e3019900ce232804500661fc440a80650ab62032032c7b70f4604b416088b68067128c23d80330fbe17143c6404d858a33cc3bb403380660132022c10f008900ce0328cf519da0abc13f8033018e32841a581ab19ed011609e812104fe179426b87f302b604a4022415b8a7e156c22386db0dae1a2c309858b0c362eca09ec011025e156c2de870b0f5104be2de87e0821f043c30741218b7e16f4429404d86b201940268cf5055e031c01988db18421d0c3ae8df70499043e08786b90b7a1b4c22387e0821f14fc08e8cf5021e013208ec5bd022316fc3c0410f85920af403282af018e00cc10984d7031a15642c5410d89620a82074c46d0b7e1dfa059c2c50f2d01ee35982a280db0abc66d4065855e0ef2026c2af0f61002e0058814808b1fb414687b2807b1e1466a87ea806700cc2f240118c1e2032005c7cf0fce1ddc3d184c51011001e501800700ae002c02a82fd0021002e003800b007a0132008c0071dc200442678047008a010c25489fb128e277443489e6809b00442678047008616842d584a709523ae422789410e8a1cf439f84db140d00f60038013007a36cc005800700220db436f8248807b002c0088007099e016c1b680651b72013401e40658022133c0238043094e12a47708d890e72143449c400b8022001c2678047008a010c2d085ab0952002c75c8065092a250477d4065800e002c2d585a11d72015c02d8011089a128a005c011000e133c023804500b61224245821100ca3bcc036810f13aa0734005406d8916004400384cf0912016c10880651de6011c02281cb021d01967708011099e011c02184a709521d043aa875f1dbe24e2004c0090c2d013600885ad0352146c0e6825e800f324c003403d802214a42d685210b2e06a409e851b04b609ec70e89050991001e230800709162822003c10d19263c04003400b92f2053447f4007807a002c0038a5512f227540a0895c800f002c0038c130279001e00580b3000e013403280110a5214cc2d68521095212b408e81cd04be01b42ca80e912422fc442f811100f503a62d682d91a0e04d2036c5ad04be001c0268065002214cc25384a9095a1414036869f124203a208ec01102fe0c0429484a70a4212a42cc85051de604744968011094e12a4459411d802212a425385290a42166428289d3022325dc0a5892a8167002c09e406d8022364c03681ab00220a12005c00b007b1804232400b8016004429484a70a4212a40e885990a0a3bcc4058ed51b2d002e23281d106ca0134032847d002205fc1808529094e148425485990a0a3bcc4058d970166261c1e5800b007a1d4c42089a28017004425484a70a5214842cc85051de6002c0bf802f00a619cc1e689f2821f05fc18084a7095226ac088400f887a003a086c489141102ce0bf83010b4216ac2d384a7034a09442d8400b801625bc059896281d3263c0c389a480f726040c3899480cb05fc199833513d501366e0810e802300440328127009a3414026801100ca01ec77e809b824e3b9203dc01100ca013400786450a52019429082e30b320194008804d0b42129c2548ce305c23b242ef40658022026c08680e9021a026c0328011009a3b146ed807a821b026c008812300ca0d340268101801e112204dc0650136146c09e8e1d139e25cc0a58928813700440268065069a003c090860508fe075428589b302fe12a42558c5513c20cac224811d1156001c080817f005e12842c181a101360862074cddb0491019607485a100ca177c13f815a81d32824008804d0a4203a40078bb50e3503a602685a10a5203a428d812f11bd03a62d080650bbe004402680e90022013409a847308ea30ac6df839c81d304f4086839d01d104362d38d69127d03a62d0852901d211e2032ca0900ca00442ed804d02fe0c04298852102ee0e140c7873b001e119c086879c831f0044032812306a2013422441778022048c1a885db009a168429485ad094e1484254815b08be112401a800f0b3209640d38ec882b7346c0084065802201342d0852900ca146c46f800f025f336419d4065802227dc2ed804d0b561484097840f0e761a8c032846111d904be008804d0b4214a42398475073a182c6df820518a101960088351009a168429485211b561c2401a839d0b32142469580651201026e0c7809a802300444af407b938625ca008c011006709fc6c140118b421784019807b00d20154062801118fd01ee02685a11cee1782019c12f13fe324c25385a10bba12a42f0807b0eb632b40d68681025e013423386cd1e0e00ca03dc07b009a05fc18085310a420e14758407b82b604bc02685a10b5612a42558ec51826107c03d8df718fd01ee2d585a11826107c4ba85290a620ebc4a08d2700f622920adc04d02ce1aa2097c15b024211fc3548c13025e0f843ad84b902fe0c0425385a10bba12a42f08cad10f61c0c026847882b7048423f86a902fe0c0403c853111b2168429485dd045e1422090cc93009a1182074c2d30c15026e4b589a88067383c45d8033128216842f0809902b61caa004c6430c42002203dceed1215)) (q (ReplayFast.packedGroup 6 0x19740a6807d168106861d18080832705942b4811701b202f412a417383b6235444885fc82cb2d440d681651586010c213817305ed036606c8cd682cb2d440b28b4d09162d4a0b2c1a1032605945a8845f05ed06860d08b508327059458283f116a2064c0d6cb4f034312245a941939536059458280b116a226ec2138339030e0bdc5338047169220840024177803e0bec46c406f80de061418f82f110d905ce2468b5282cb2d4c2468b50821f0e6c627410b820a042c5618117153503d65a68ae51c3a2d42066cdbf07320812003cdb31972080c2a48006816b032c69c82471d3d00d6099813501be333a019c1ad0be100660ab815500e1002e08780190c3a0f741f2800b0b96175c01980b508f6128a019c3590ae20934366400b80160f742a88033006a006430e83dd02ee02f4066848d08d203d47218e2e81eb13ec5fd819305f2046435140cd806a002c1ae83e2806b002c1ee8035021e0f9406684a3016b006430e855102aa140428184fb19160684382403587ca09441ee800b093a043c23d400b803218742818501088a10f408783dd02ee154405a8dfd006a397c366857308f639f4118800a816b043c00c861d0a06140422280b5087a0f74625847b0dde011c53e40198aa203d40b283e30c3a13ec1ee80191bf20e2c71f416587ba00ca087c5c70ade1a940088e5e81eb187427d835b07ca10f42eb849702f212241eb8309063500ce01984a4811b09a44308dce80230b6410f822b044e02342e383cb0021033e23582368023324c116801105b20e14046c22d011a074c10f82cd05ba0af414180cf03fe01ac0c040cf861e08b41098363019e0f7c2e680f502e20dfc211806b02ca043c40640f5861e15ac0d7821303e2193c61281ca819f15ac0d781731db60fb40f881990ca2193c32c86ad176e09b40ee868d020e033c07a86390cbe0a342db85c504f10a363ed89e90fb90a0e0e982cd061e06bc046821f05ba084c15e828d17ae0f7c2b2817307da07c426b86510c9e0fcc6128303050607fc1b181cb98d2072a146c2cd061e074c16c82d504260af41468171033a101c1b1856b192604a41b784158f1616dc3c04407851a0b5416c82cd033a331c2e68c8703510a362e68575057a0b540e98227045a394c26a83450a1e152c094828d03950fce356823705ee11b42358d63078e04a40ee88ee87db15940b98c088607394c18183df900e16dc3ec43db8d061c021e8c43d08d6127a046c3cd011a0f3e2d987a0811b0b640468385045a1e7a1c2c5c7070902362e3821f05b202342f043cd99261e8a1cec43d00d5074e11681d3043e0b6416582270456171c1ce83cb887e17821cec5c70f660e1603585e086ff331c2ba84e8846f0bdc24f41d3859606c41bf419d833a08da05fc1d3017d0dfe16587b505960b543db854b0b6a1eba0b2c57502ca358a1bccc930f6d087e16586eb043e324c1558704843f0b3410986e90dca192c10f86fa86df301c4da8d08807b1234244803c86bb010c63b424b8496171c2e58474869701ac67742af855e33a403680d30b8505960b282f686770f0c34b4273820e38341394237833608da19bc54d16890cce1998edf1076139c41e4333906e137c41a431389120bda118c06505ee10f4118831300d604ba189c2f7046212242de844716261b5c3098bb30fa6050462142318462183a188c3d10e1a1ee2184c3f7049508c617b844508861254118859d0bb60bbc15882f7091212542218445046216742ed82ed1c620c2474382d0861317b4232430382e62cda17ecc65068237fc63883f285ef324c01e41d18e5e08fa043cc21010d013628e8b6e807b0744019848b007a013417e8d75026a0bdc3f842fd8916325c66382fd0fe220343bb87b7101220440db8c5f0f450bf62458c0a83a30194026c033007a11941ef83db01321afa01ec03d009a1fc2074c0d918de32bc64f403d809a00cc23283710b7e16ec01e404d8066122c07482fd006611941e780e9102a07443d187cf0c2a01342ff42fd826a0bde58081b7825a1eda003c007036d00de003803680bf001c02f42df800e101a05fc007017d0a8e0038622852f001c260425f800e328a128c007066d093600388dc8497001c2684083800e020a124c00706b907ee00381fa8103001c040422f800e14da10cc007061105e600381788423001c616420b800e30e2102c0071c7107e60038d3283eb001c125418f800e17620c3c0071939056e003837e8293001c5f2413f800e0de206bc00701ad04460038bf281ff001c29d40e981d200cc23283cf030d03a60198465091603a41bb8b130292292c09f814d16022dfc1578da081d31c9c67e40cd800e151c23d80cd06b2384c2b886cd03ea358427180ff06250336003854708f603342b884e30d9900ce07487f101d200cc0fc8cef024103a601984a308da11ac07487cf0fbe1f9c634869d0d361a84357868f18a61e8c08888090b9a15d462b8bcd1ace0af43bb87b7035e0a42088c31703ba32ec3bb8bd3102103a601980e900ca2f4c2de87a90f2a2f3c3b540e9894601941658c5708d633bc5e9811101d23ad422a869d0d5e17143c187870ef607743b14033831e1fc40c7815b0066128c23481d107da1f3a0e8cc690f9d072e3f785b70fa5063e032815b031e00ca0d0c5bd0b761f5a0c7c7a5030e06362de87d2830f) (ReplayFast.packedGroup 6 0x2d04198802905e613bc25e84bf09b613741c68b311a1e02c650780a114d902ae19880290156065c30b86111a1e188433c826b09b60bca051c0b101462df45b98db514d907665ad89d7031606540cc8b3116822e040fd80231a6907561048e8e83a30d0c248840b0ea1072e11c825883930cbc19a8b7105ea2daa0b1c2f51c2e0dcc6fd84cd02c60e5c07f41c5835601520dec4971dd106b667785c7052d064e05f83a1042904060938491020105962ef85e1034e111400c804705dd056e0cb8d0e82a3126408c413f9926205205dc1c9027d020e05d80828237046c252414d8022315a046c0d71951004e009808c8103004c040414180260c4a09cc013046d00660098018807b004c01e40cf8026033a08dc0130461046600982f6822b004c15a410b802610fa07ac0130781037e009824881bb004c27f40cd80260f4a056c01307c5027e0098dc28133004c257408980261742038c0130969017e009864880b7004c32340598026322a02bc01303c901560098c468097004c1104047802618fa021c0130c75009e00980268083004c03840178026026200ac3cd079e07fc03585bf19de1dea009c041008e022400983b10dde004c04480f48027324c00a80690086192c37d80130dde15ec00b401380261bcc02f86fd0112011c12e40438026005423a4017802e00540098089013e118a00bc013002a017c37e86f301120c6403580de802b004c044805f00ae015402c805b002a1bf437086f30e0e192c05686fb0dea1bbc04886eb0096042a00ac6f10dea017c37e855b023216f42a887048027011c0218013002a046c20e40158dbe004c22f80150dde02240238041122629f200ac01301120372009c017002a004c0998114802f022400b81670631005e00a80130272022402f86fd00d21bd4375812d002e03341e1816715ed005e04480150026005c020831d06ba1bbc213833a8237015c02a805900b611ac23487070dea3044377411998461bb2089c57b042104160e884b881131b7c044805700aa056404480470086124c24d8499083a0412044c057002a046407686e701120aec08941198572249c15c80131b6603ba044c089124e0ddc6d5411591b61b9c64981138b7e1c12082c0df0de5017e36f805e81eb011c0208a7c80bf017c02b805500b2016c38386e901ea16fc2dd86e7020a236c1c486fe820b1b9c35886f880bf0454089810500ae01540ac805e822b15bc07a8c6d043e378c2dd86f8822704143258047002a004c235846d026635b437d86f30dde1bac37a8317025a2bd2085c6e90df61bcc37786e508a61bd2082ce3101ea16cc37f40f599261c12079c105022503865d58adb1739012e167804a81bf011c021856681bb11a40de40cd88de1bba025c04b0e2a082a056c46d0379027e0238041070e11ca04ec55d0b19023606f823b0261022e3e285c10f910206246831280eb2f4c6a482251d46325c0d4805f0b9a09ec13e8c3319120762034cc930ff216f43ea404986861224114402d8232045c07c823904b500260048b0503262b0c0168b4f021200ec0b280691536047c1b580d1191228cc04f80b7169a00a4533833901022d0417082d7167e2d1422e808b1d5a03b45728023019201d40798217071a208431b8b551c460a4c024408b8482095c209408182ca0024582806915360dac51980d1028e38dc572406980d22d04040814f146502060348b41005600245828165005a2d3c0c98ac3007626ec1d48187167e09140408b55022a02740a280f481030024582816507522cfc0c98ac300d22d040408267164a0b9c05e808d011608046ee814515c902360048b0502ca0ea459f8193158601a45a0808104ce2c9417389bb033615e4100814516a22b940ad8dec8103091406580f304e618cc2db811a80d3002458281931586032c17082d7167e2d1422e85e30c72197c1388b1703aa0024582816505c20b5c0c9845d1586032c59f8b450bc618e432f8271162e30cc4dd8a3300d22d340468a6703960202046c009160a064c56180cb167e2d142f186370c4a01cc050808d0a262c940f3819a80d3002458282e103260b5c22e8b3f1586032c5a285e30c72197c1388b170c6e189432b802d169e085c5aa802b021200ec19c80ad188a0a4c0ae806914ce050c5728d7703ce0b1c143813480d301cc6e685131692079c0be402d80122c140c98ac302ca26ec0938069167e32240ac8c33169a02dc05e8a671466086454d80cb029e2d0416b8b450bc618dc3128de5005a2d4a034c9bb02ca0024582806915360ea41708a33029e2d02034cd51031e0712016c165071a3854410400980122b940a68b4f1bb60fc40708b52801305345a7810b02a205944dd812b019a050432e88fd030e346c5a08dc701ba095c76a821900362c5c59f806906520d241a8808f005a06445a38b5506ca0022066c14d169e05944dd80b10152028c5a68a3314ce0d345a880cd197105365a9842702a205940f88a330cba06b40a68b4106da106c12541f196a22d4c21381651376038457288fd02822d041b6820303e22d32102c4c70756351a101cdb3000e006c1a78dd50bc907c64dd811715862d4c0b284b307fa0ffc23a8473169215ec1d382a281c30594689875d01c22a6c0a58b4104960db2080c10108a1074e1a2817d099a0c8a0e5c3a316a506b65198b0507e2))) (q (q (ReplayFast.packedGroup 6 0xb5c13b8117002603440248053005200e46e4849308d20eb401d83ff1b4a096402882c90219014602e81a700aa356c1b387bc807300bc05b8085023e0b5c0148039022e004c16d827705ba034424e80cd073e0e9420e803b01060ffc29382a100a2017601485e511e617541c088c080a7012405b811f05ba0b5c06882db0922126c6d28d5104b2006c04b82c900a6149448c87350fd9014e1a881a70cf501460d381da80930b5c01c82dd0b4a16bc127829680772db40a38a40807323e40a389d0805f2e1c04280e31492051c01780390482094c08b82e30c7900e60a3802f023e02dc5e580ed15b2006c06482e1012e2d840f38265020e1cb4119400f8b96003c2f0402b801e33c2014ca45028e2dd2009ca1f028e2b32003c1b70fe10006000800501462c2a002c00113ae004c53680a7014202945b98a3b16822dfc2498b7d017e16440c94001800204240028c8100522d6c23e82e500122de401c8429000e29b40558ad1005e2aac06583a905b628ec5b4807303da3a9402e4029805e042401c8e6300022de4214800516e60ce40558ad11556032c081802b007609bc05880290c2100e60848b79000200145b98b7f067211f40558ad1005e2aac0658103007600e41fe83ff085e2dc402480e7048206a40298b5b0bca0144098809280a700040848005190211f40558ad1005e2aac06581030092039c1208b7f035200e41fe82db0e450146084826f031606542f28b311682086c0e9404982122de40558ad100720ffc5b883fd000a2dcc5bf8339005e2aac081802b0076275c3168c4500922d6c05a818b032a066458e8b3116822e040ae84cd02fa08140e7850703e603fa024c0ab15a200ec0178aab0056040c0848b79000a2dcc19c862d188a00e41ff8b7107fa000464082e50012065c0c48152807304245bc80ab15a200bc55580cb007200a4314403981562b440178aab0206032c0848b79000211f40028b7306722dfc07382410352174c0ba8434805318c402e400596fe00bc082800108fa001401c802916e20d040848b7901562b440178aab0196040c01d89d7018a115c1f4854706ca01241fe842d189e0c7c7138bed16d60bc42b6806f10da0c1407f80410cda04943178b5b01ce065463581c316810126000847d00522dc422b80c5007204245bc80ab15a200bc55580cb020600ec02880631cee2d6c0ca81991682164c5c04029800a000423e810916f202ac568802f1556032c081803b065e0ffc5bf803900c60124062802916d6014c1b283b70766188412086930352174c21a4053818a30cc1f44049805e041201cc3bb02122de40178aab1cc60fe45be837100a60c52002c00714da04245bc80ab15a200bc555838d009200e40028b7080c700ac68785d302f101260848b79065e2dc401cc39b16fd001e0038b7e80530d1c0244007800204240038b7100523204009c03900fe35dc09a8c210026329a01cc0ab005e275c577893f007228ea024c18501620494020402982122de40558ad108fa00bc4eb83a31a4e068451d8347069e398c0144007800e000201cc02f02862aaa003c109000e0124640400182122de401780ab15a2275c0698b7f07fe2dc401c800100c601260178aab1c12162407d4007805e041471084930682001a01cc10916f202ac56883ff16e22dfc1fe8339066a02a2000c02f155602ac568810301a6012453683fd02122dfc07b803916b602d458e8b7907fe2dc4015803b13ae01a404084930cea100405e8ded039a15540e380090d822f9c0ca8001189e10e459881771c86052473340f7805e12e40a08068807304245bc80ab15a2034c1ff8b7116fe00bc5558103005604940348081092610045b980bd05b600cc5b482e5170200242c381970071034e0848b7901562b440178aab019601446d1805102122de40558ad1005e2aac065843680a304245bc80ab15a200bc55580cb0206014419c8335067a0cbc0e48b7316d62e045b88105022a2d6c06980f70c7218cc32f8471024631ac212843104e9048e6e888a906e21002069c0ab15a2275c1338163166102a60698b72809304245bc80ab15a20ffc5b883fd005e398c215804901521fda024c04916fd04260848123005e12e40408b7e8263099c0984063830e018a0bcc02b188a06a43168e00800f2bbc0178aab13ae001c33a4153970204c620b8b3082472df4087c49702cd03be24c8c88805f2dfc0178109091a2df2069c10f16d501260408b7c805f01245bc8b7f161602ac568803b01de034c6d08e4716b6042423e8141094a15841f0807906ea04c45b5881b005e0cd40e68433001104265be8bc908c103be02480ef16fa04647628b7d02323204034404996fe2c2c0558ad10076275c09180f101d6376c0bc8b7d0482008c00d80ef081a0e0c24480491bb236cc2118b81065a2dac2e9818f014600bc2258b5a8153313c36a84f31afa15da051c0a9014628ea055c0ab16fd03ee49e8aee800f001c49e40ab81f6036405540fb8156045c5558aef0cea24f405e855281632d6c0c881d9163902ae08b823f02a607da029c54b08cd00a608483ff16d62e041988029007602ac5a081e504d603ec338866d0cf20bcc27784bd097e13941c68b310162014a0f2c03b17022dac1ff810901562d0421383310052079433c8691086a399c275861101520b9458541e58156) (ReplayFast.packedGroup 6 0x10c0d3801f86f61e7c56b8b3904ce2d7a00bc05d017a06d400f85db002e0b6c1a4829f02c2377200fc5a5024e017405e81b50bd6043c031843d0886126c0b285df01ba061c3628441003e35e453c808a80c7026c02ec1b5126e324c2328bac80ab2f8465480d50539014e0628ef880a314d429580cd075d01362488bac80930464252403b8b8e177201cc4cb011900de75f84a500d100c63428b9106562e5a006c27f045a0ae41778013001a02b401781e705a201b411a811f0542322436e402f80e2324c01787d70b761f7a017c5bd0b822002016c5bd0f51009e2f481ac803312540a8401385ce0ba4002c02f00260b8c17282dd000a3384013802d0351001609a802f00260b74061815901a20b8c00280191a2200dc6498030806f0b8c16e802f18ae001400c82e504c2096c2d286a5039a05b43cf875709b21af2018c7a30ef60aa43c8402f85c6001400980c305ba0344649802f0436014409a806e805f324c061801301a20b8c002801905ca0b7466d821b199e198c0178037171200c444182ad109100c638982ad0f4500b616e8ccc8033006408f80131a0900961e282c280330b8c17282dd004a00646bd802d0586086c42b402d81b2020a00cc21b1926009417282dd16ba0b8c000802500320b8c17282dd006200b4122877c80630064018802505ba00e402481710075012602480d9028a2bca01dc2450426051460182ab0cca08b4329886a8073009417182e505ba00b2018c02505c60b9416e8031192600e40f5802d833a00b40244031804a0b9416e8b5c804b0b8c06182e505ba009410d8031000200ec06c8cd70036036c04b829d16562ba4534828903de1d9a01dc2dd05ca0b8c012821b006200ea013c5c7004e1afa01dc737159100c642b8bd51af6315c2bf8310805f1acc2d280278132177a012c21b003200941228038804b098c13282e305ca0b74012806d1af61c4c42b878f1a220364560402585c60b9416e8027057e123c62b876317aa0092013c2e305ca0b743be819d004b00b448340198032004c061856880330b745588a8105ca167a009c2dd05ca030c17181550436004c00c8025038202042fa8d7b10ae198c06c800101e20f9c3bd82ad104621cc0728aad14a607bc54c4025803202040aa801301e2086c17182e505ba00e40128c93027614e462b8d1717aa04d4208815f07d61e8a012c01901020b745c3401982aa086c17180c305ca0b740128c9319f6089c00c8043081217943598d170be213e46838bd5004e01345b386b7103e02cc43b402780a22e22012cbad05ba125c0138031004a00bc5fe803a805f0094013861f004a00c401384970026086c17182e505ba00bc01d87ad18ae2efc5ea8005109607ac27683688077055400980f104360b8c17282dd0e9a01cc042878a805f125c0aa80f100a61d3403989fd0f1500960e7803102aa004c078821b05c60b740128539176a073401740258436066c018802705c60b9416e8d17004a34543d683d5176a018a012c03102aa004c078821b05c60b7402e8ca5004a014c0e6874d06190096018805d004a345c10d819b05c60b7401d87ad18ae015201dc031004e125c009821b05c60b9416e803a80bb0b8c5da8013034600c4013849902aa0b8c0618df5067e0ec40498000806b01e401a403185ba198c16e82e3004e35ec018823d02aa004c14c8c9308ca04cc03c804706163482018c2dd1a0d009e24b815505c6030c16e81ab0be2009c2d785a318ca01741fb829c804f06ac00c80c302aa17c40e2801304360b8c16e808709ea01746bd86631a0e05ec0b785a5047a135401882ff00f2009a02ec21b010e0b7462b805c810f030c0d581550be2125c10d82e305ba02840438d1701b22fd414e805c810f0b8c00080a1092e030c0d581550be2086c24c82e305ba08b428280a70a96021c20e801301c2028a053c0a104362f5406181ab02aa17c424c82e305ba141405380878bd635ec0e086631a0e06d41d8823d0b02037c0438660814f086c17282dd0e9a0b0a024c04915a5028610d8bd5018606ac0aa85f1092e126400982e305ca0b743d6853919c235bc5df8d1701260282051c2a71089028635b804d080616cc43a409394fa182201dc005027600ec042cb5d170a17545c54083853a08f466b407f826a19d2039c2430d8d01be57981451561014e6b780810bf100be002813b147e053c558402382761462009c15505c60b940298c93045a008c16e88b900260b94171821b02aa030c109805d005e03ac0e581a30086179426b8b89062201441df817f06bd018e3a6832102521d1c2888ad3166a24bc3c8405d8e9a2e22011c2dd1172004c17282e3005a086c0ce81550f5a14e43068c5719f635bc5df85a504b603ac0118055864e015424b8129078e01bc026405580e60c3a009c2e505c6086c0ce82dd010212442fc80551172017400980630d7e01ce094856300df0aac0d84063833a018a009c0810025018e2fc80130ac601445c3405d85c602042fc821b0ed616f43bb405585c6020417281551a5a09840e6840080a734b466d813480a30c441af857f05561e4201dc03b04460b0a024c267166900ee43f82ab10dd00e61718000805f0ef432a8e9d008500a607c80fd07ea036c1174013802628140c3401395fe038c04280131cd2006c6a84013816e00bc16d8085023e)) (q (ReplayFast.packedGroup 6 0x6c1e68287000e04fc16280870039006e01c8379003e004c152803d00fe006c10d82ed1dd2049c6198ce300b202e40ef401b86f20f3400982a5003e00f403f8007027e0b042228443003604045c4403d800e180c09f401f803e001c09f80390d660f3416082c506f23bfc03f401f879a001c09f801f00de00e42f284d7185e1b6c35786cb002201b4043803b8a2e01ca01cc27f0039007e67a801d80da00462e28070800f001c00885751c76017a008c007079a00e4034801f0d5e0044159801d00fe157c037805b1ce6130c03b84d71c7600ec2bd8427004e0cec0394007803a0b2c1bc83cd00fe001c34686670c2a364403940078596001a01cc01f0d5e007403f802506f20f3401c8d5d004e01cc1ab8007008100e61e680110566007403f855f00de016c73984c300ee135c1ce803a803f01cc00f83790d3a00e4033835502560ada01cc073003e0de434e82cb0226198c1a98026803f0a1c332801d00fe001c34683cc803b00741668014803b00746488084803b00740368bd30b7201da00ec06900220acc1fe806b0376001c09a8cef012e2bea008c02f003a004403f801f007100460178077002216d403140118a8600440a684f0802335b41bc83cd057e079c00e8039007a11cc039806f00b61594024801117aa2cd2024c6cd18c6019c26b821d0c56130a01ec0731ada0de401c846f004e173c35282bd1a9201fc0d7871f052100e66b68135000e2c0200ecd6d00e600542b78379000e0b3400e83cd00fe397c346839500cd00c62df8bb30b761e3c1558803104e1ee2013c8ef010500961658014804304b46c88c010079007e1b68074803b004400ac0150afa38ec02e401b80960bb200ac01518da017200ac01b002a1fb200dc01518ae14e43d68773100a1f2c3f185c90d5607743cf40158a7201ac00a801b0272046400f80e280371eb429c806b00ae315c002801d037e333468b8183002e006a00ec00500121eb429c806b00ae315c0108025000e00e42d9808119f60072012caf303da296a010c7670eda1dc43b786e301221da200ac0150f5a14e40358057026a008466680168043001429c8d0d18ae00840c1801a803f1eb429c806b00ae315c00f8049004a343403c8133026a0014010823d199e060c04d40258a7201ac00f804901021eb402b8005004a246462b85391cea027a012c675004e017200fc53900d6124c00a853918ae389c06087ad02d600c4249808108fa007c5d48aff15b2159c0308f04802b14e40358015026a046425c82950125005629c806b0232315c6bf875d026a06fc029856100fa060c01280150799015e02b8d15023102866588eab195d013e02780ce813f001468b809b85c2006a04cc2eb1aee1c3a04bc42f0039024e1658d06809b01340ab86b4811f09fc009404d837a0134774408d809e14e2003cc93000d022e64983da810f324c414408599261f9a041cc930f9d01fe649877680ef324c408407399261fc2038cc930fbd01be649880880db324c3c6406799261f0a031cc931001013e0318c3d0a3e11ac66381ff1abe173c2f480050596055416b82db18ca0bf4027883f00da347425d825b00ce1052036c1550051019e0008c93026a212c15680070e2d018e16b84970b9e17a4165804f00fd0186649846b0b7a1f9a02fcc9302510176649813c80b7324c1be4057991a34542524053854a15142a04051904e16ec3f5404f81ae3542021c3c3037100d6155803480831a3462c8458807b17bc28a804f051d005629f80150f321b3c3c94039970e07b453d403585720002019c27d04f60102011c19703122cf200fc1170f8d007664988110b7a1f7200bc125002d006e38780250ec9005e16d82e1002e00d400f801705c20b6c00281351af616a200bc017017a0ea400f8c930036045404f8033003a061c03b87091a4e1064028803d11b1007600b801f00b20b8416d8005003a008c70c80568047001416d8039040e324c3318023008500e600b80bd0036007c02c82e1000a161414284f91b01007600b80bd003600cc00f81151926016417082db0cc60ea400281c7003a2fe40ae81d709ea30a4192820d0a5600e40008675091a024a00ecc9305c20b6c3318005003a0004103802382760cdc0f5401d85b6005c05e801b013e045400f80590752008c67d8e3b09fa0204296816f003a2362011c01f0509006e64980170046007c17083a9000a006c17082db0cc600046c1805280af38ec0f44053909624540a28716803702f4077805f011e006c07686748047005c1d482e1000a008c2cd8e7f00b606946914023802e0ea40568e2c802f007c14282e1002e324c16d80051b06010c46a829f1c76008a00fc0531926007a029c2e10002067c67181a500ce0b8416d863502d200146f68ddd030e306c0da81b300a5007e140819f05c20b6c002820f0cc6007c6df800100a71c3c0f5404385c2000200fc2e105b600140d2819f03a9005e00282db0366078429181728017017405e81b50016005c16d829f199a1e9c6ee4017824e017405e81b5002e01843628ddd003603b40de8674802f049c02e80bd036a17ac00b88db054206f42d2825f0ce9005e009805d1bda049c77280171cfe02f40de80530592066c06c801e802f069c02b400b824e017405e81b5002e0a6c1508ca705b603646f68ddd1dca014c0de800b0336) (q (ReplayFast.packedGroup 5 0xd2c00b40038042007a000c003000a078c002800d0016001c00485e9000604d40af8001015e0b4c16b85e502ce038c5d680370c0e02ec009401b82be0002006c003003a006c3c740038046000c00e8005004a1ee40dd8779001a0112012c0350009008e001802180160172001c00500ca000c1a5801e80070014001801f001200b200fc005003a04ba001c5cb00d2001429f801f19de07fc6628427004e135c001401f800a00743f98e5500620aac61a86c8803b00140c6801d000a007c1458798803f007c0108004803f00141558017003a1eac0288004803b005c00e88db199a04ac15e8698803b00b4002401b8b7e001200bc11d000b01c400285b700ed002e017800a801b003400540138b06163a004c009004a2ef40d48c0a8023013c00a400f811a0f42005c7db0b7a0aca004c2cb000f001c2e380151cd9001e63685fb0012001c00583c8801300242fd800700160482004c00f00120ff42e3860b0af6155c2fd85d30016001c013808b0a7e0d5c1e185bd0b921a1c35386bb07220e4c240848508b6027401f832f014a109c079815a801f0054034400b8056023a004ccfb081e171c305857b18da005403481670012002c75f83ef0051002667d840f0b8e002409a801502ce004c6768017124d002667d8009081e171c305852f01d2028403d40098562171c305857b0a5e315c00a85e917ee344414d81f9184216bc0998079001e059c00980550012233a007c5dd1a4a1082005c2e1001d00260048157002e00cc21d804c80133bac026801704fe004417081271a0a002c16d8009003a006c62b81ff19ca3454387401b87b2006a00ec08919d2339404c401b824e34142cd854f03010026004859b003600742a78772803b07f42f58ce917ee08d408882df1aee0ee41b0401b8bd2315c6b581ff0b9e182c67284050816345428f802303ea12dc1998ba7173e2cf453f838f012900460938c2705b60b8409b400b86a2049c2ed8450800f001c09f4005803e002c002824100e2346c0728167156d001603682b9001601b4008807f001a0acc00d82bd003e042400280c700d2109c003813f044e08ac085808500e2111c24186d9029619dc1fd85c1060233540314005801601b4008807f001a0acc13f806900360af400f8005024e30cc7748c89016e02f40ed816d00c614f400e84d7060e177a00ec89111aa001c09f8043004e0ed40e8874e8023001c09f81e7010e006c15e803a8017006c00582c9057a0de4003803b027d002e00f8443088a011c00d800705a2002c00880f500d9002e15884910015006e00d8039003a01b201cc27f055d007600f8071003a090468d8e78803b) (ReplayFast.packedGroup 1 0x38001003e00540058011000a000c004811b05ae01741a5801a8017000c000801f073a0172003c003003e000400c805d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18836 : (runProg 6 (evenMask 217) (s18836,get4 s18836 0) p18836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h58 h64 h78 h79 h86 h91 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s18836 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5045 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1166,(R Z6694 u46 46),Z1166,Z1166⟩,(R (R (R Z2210 u41 41) u47 47) u59 59),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z213 65),(R Z5507 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1438 96),(R (R Z7052 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3651⟩,⟨⟨Z546,Z6030,Z546,Z546⟩,⟨Z1712,(R (R (R Z7396 u47 47) u64 64) u128 128),Z1712,Z1712⟩,Z2709,(R (R Z4113 u15 15) u79 79)⟩,⟨⟨(R Z968 u91 91),Z6362,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1971,(R (R Z7768 u64 64) u128 128),Z1971,Z1971⟩,Z2857,(R (R (R Z4942 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5219 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1213 96),Z6764,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2239,Z3359⟩,⟨⟨(R u4 Z335 4),(R (R Z5709 u106 106) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1498,(R (R Z7127 u64 64) u128 128),Z1498,Z1498⟩,(R Z2504 u128 128),Z3741⟩,⟨⟨(R u68 Z586 68),Z6130,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1814,(R (R (R Z7563 u46 46) u64 64) u128 128),Z1814,Z1814⟩,(R u117 Z2738 117),(R Z4362 u91 91)⟩,⟨⟨(R u68 Z1006 68),(R Z6440 u47 47),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2011,(R (R Z7837 u46 46) u47 47),Z2011,Z2011⟩,(R u121 Z2936 121),(R (R (R Z4963 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5306,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1288,(R Z6865 u46 46),Z1288,Z1288⟩,Z2278,Z3488⟩,⟨⟨(R u68 Z373 68),(R Z5793 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1566,(R (R Z7226 u64 64) u128 128),Z1566,Z1566⟩,(R (R Z2634 u49 49) u59 59),Z3854⟩,⟨⟨(R u14 Z655 14),(R Z6222 u47 47),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u68 Z1851 68),(R (R Z7651 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2759 53),Z4608⟩,⟨⟨(R u117 Z1069 117),Z6510,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2036,(R u58 (R u57 Z2954 57) 58),(R (R Z4998 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5404,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1340 u122 122),(R Z6967 u46 46),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3589⟩,⟨⟨(R u65 Z431 65),Z5962,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1644 96),(R (R Z7306 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2672,(R (R Z3898 u15 15) u79 79)⟩,⟨⟨(R u65 Z845 65),Z6298,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1913 117),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2817 53),Z4722⟩,⟨⟨(R u86 Z1126 86),(R Z6638 u46 46),(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z2072,(R (R Z3101 u122 122) u128 128),(R (R (R Z5020 u15 15) u79 79) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5049 u15 15) u79 79),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1177,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1177,Z1177⟩,Z2219,(R Z3258 u128 128)⟩,⟨⟨(R u14 Z243 14),(R Z5548 u106 106),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1450,Z7066,Z1450,Z1450⟩,Z2481,Z3684⟩,⟨⟨(R u4 Z555 4),(R Z6086 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1736,(R Z7450 u47 47),Z1736,Z1736⟩,Z2715,(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),(R Z6386 u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1975,(R (R (R Z7795 u47 47) u64 64) u128 128),Z1975,Z1975⟩,(R Z2880 u64 64),(R (R Z4948 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5232,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1221 86),(R (R Z6778 u64 64) u128 128),(R u86 Z1221 86),(R u86 Z1221 86)⟩,Z2243,Z3412⟩,⟨⟨(R u4 Z345 4),(R Z5755 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1507,Z7135,Z1507,Z1507⟩,(R u121 (R u117 Z2544 117) 121),Z3761⟩,⟨⟨(R u68 Z592 68),(R Z6154 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1818,(R Z7584 u46 46),Z1818,Z1818⟩,(R u117 Z2742 117),Z4508⟩,⟨⟨(R u68 Z1013 68),Z6450,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2018,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2018,Z2018⟩,(R u121 Z2940 121),(R (R (R Z4969 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5326 u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1305,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1305,Z1305⟩,(R Z2290 u106 106),Z3501⟩,⟨⟨Z387,(R Z5823 u109 109),Z387,Z387⟩,⟨(R u96 Z1581 96),(R (R Z7247 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2646,Z3873⟩,⟨⟨(R u14 Z663 14),(R (R Z6232 u64 64) u128 128),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u68 Z1859 68),(R (R Z7672 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 (R u86 Z2783 86) 117),Z4652⟩,⟨⟨(R u86 Z1110 86),(R (R Z6530 u64 64) u128 128),(R u86 Z1110 86),(R u86 Z1110 86)⟩,Z2047,(R u121 Z3027 121),(R (R Z5006 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5412,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1358,(R (R Z6991 u64 64) u128 128),Z1358,Z1358⟩,Z2432,Z3596⟩,⟨⟨(R Z487 u78 78),Z5978,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z7352 u64 64) u128 128),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2678,(R (R (R Z4064 u15 15) u79 79) u91 91)⟩,⟨⟨(R u86 Z895 86),Z6314,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1945 u46 46),(R (R Z7740 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2821 53),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨Z1134,(R (R Z6652 u64 64) u128 128),Z1134,Z1134⟩,Z2078,(R u121 (R u117 Z3142 117) 121),(R (R (R Z5029 u15 15) u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5054 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,Z6733,Z1181,Z1181⟩,Z2223,Z3319⟩,⟨⟨(R Z302 u15 15),Z5582,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z7079 u47 47),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,Z2487,Z3725⟩,⟨⟨(R u4 Z563 4),(R (R Z6100 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1762 u106 106),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2721 53),Z4230⟩,⟨⟨(R u4 Z984 4),Z6402,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1998 u47 47),(R (R Z7811 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2895,(R (R (R Z4952 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5275 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1226 96),(R (R Z6792 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2256,Z3422⟩,⟨⟨(R u4 Z352 4),(R (R Z5765 u106 106) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z7144 u64 64) u128 128),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,Z2598,Z3800⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6174,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1828 4),(R (R Z7596 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2747 117),(R Z4568 u106 106)⟩,⟨⟨(R u53 Z1043 53),Z6474,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2025,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2025,Z2025⟩,(R (R u121 Z2945 121) u122 122),(R (R Z4974 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5371,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1325,Z6892,Z1325,Z1325⟩,(R Z2294 u106 106),Z3539⟩,⟨⟨(R u65 Z415 65),Z5855,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z7256 u64 64) u128 128),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,Z2660,Z3879⟩,⟨⟨Z758,Z6254,Z758,Z758⟩,⟨(R u68 Z1864 68),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2787 117),Z4678⟩,⟨⟨(R u86 Z1116 86),(R Z6556 u46 46),(R u86 Z1116 86),(R u86 Z1116 86)⟩,Z2059,(R u121 Z3039 121),(R (R (R Z5012 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5429 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1415 u32 32),(R (R Z7008 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R Z2448 u109 109),Z3632⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z6002,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1659,(R Z7367 u47 47),Z1659,Z1659⟩,Z2693,(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨Z917,Z6330,Z917,Z917⟩,⟨Z1961,(R (R Z7753 u64 64) u128 128),Z1961,Z1961⟩,(R u117 Z2835 117),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z1151,Z6666,Z1151,Z1151⟩,Z2082,(R (R Z3205 u122 122) u128 128),(R (R (R Z5034 u15 15) u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5198 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z6745 u47 47),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,Z2233,Z3352⟩,⟨⟨(R Z329 u79 79),(R Z5670 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1490,(R Z7103 u46 46),Z1490,Z1490⟩,Z2495,Z3735⟩,⟨⟨(R u68 Z577 68),Z6114,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1787,Z7513,Z1787,Z1787⟩,(R u53 Z2729 53),(R Z4276 u106 106)⟩,⟨⟨(R u4 Z990 4),Z6422,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2007,(R (R Z7827 u46 46) u47 47),Z2007,Z2007⟩,(R Z2909 u128 128),(R (R (R (R Z4958 u15 15) u79 79) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5301,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1271 121),(R Z6845 u47 47),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2268,Z3428⟩,⟨⟨(R u68 Z366 68),(R Z5783 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,(R Z2610 u122 122),Z3826⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6190,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1836 4),(R (R Z7627 u46 46) u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2751 117),Z4596⟩,⟨⟨(R u117 Z1062 117),(R (R Z6490 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2029,(R u58 (R u57 Z2950 57) 58),(R (R Z4978 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5380 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1336 u122 122),Z6923,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),Z3575⟩,⟨⟨(R u65 Z424 65),Z5866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1637 96),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2667,Z3883⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z6278 u46 46),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u117 Z1900 117),(R Z7693 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2807 53),Z4686⟩,⟨⟨(R u86 Z1122 86),Z6578,(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z2066,Z3088,(R (R (R Z5016 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5484 u91 91) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1420 u32 32),(R (R Z7031 u46 46) u47 47),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R Z2452 u79 79),Z3642⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z6016 u46 46),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u65 Z1694 65),(R (R Z7387 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2700,(R (R Z4100 u15 15) u79 79)⟩,⟨⟨Z941,(R (R Z6346 u64 64) u128 128),Z941,Z941⟩,⟨Z1966,(R (R Z7762 u64 64) u128 128),Z1966,Z1966⟩,(R u117 Z2845 117),(R (R Z4936 u15 15) u79 79)⟩,⟨⟨Z1161,Z6682,Z1161,Z1161⟩,Z2151,(R Z3209 u122 122),(R (R Z5040 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5046 u15 15) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1169,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1169,Z1169⟩,(R (R (R Z2215 u41 41) u47 47) u59 59),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R u65 Z214 65),(R Z5508 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1439 96),Z7053,(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3671⟩,⟨⟨(R u4 Z548 4),Z6042,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1729,(R (R Z7397 u64 64) u128 128),Z1729,Z1729⟩,Z2710,(R (R Z4114 u15 15) u79 79)⟩,⟨⟨(R Z969 u91 91),Z6374,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1972,(R (R Z7786 u64 64) u128 128),Z1972,Z1972⟩,Z2859,(R (R Z4943 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5220 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1216 96),Z6769,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2240,Z3385⟩,⟨⟨(R u4 Z339 4),(R Z5715 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1499,Z7128,Z1499,Z1499⟩,(R Z2505 u128 128),Z3756⟩,⟨⟨(R u68 Z587 68),Z6142,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1815,(R Z7574 u46 46),Z1815,Z1815⟩,(R u117 Z2739 117),(R Z4382 u106 106)⟩,⟨⟨(R u68 Z1008 68),Z6442,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2012,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2012,Z2012⟩,(R u121 Z2937 121),(R (R (R Z4964 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5311,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1299,(R (R Z6873 u64 64) u128 128),Z1299,Z1299⟩,Z2285,Z3489⟩,⟨⟨(R u68 Z377 68),Z5802,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1568,(R (R Z7237 u64 64) u128 128),Z1568,Z1568⟩,(R (R Z2635 u49 49) u59 59),Z3861⟩,⟨⟨(R u14 Z657 14),(R Z6224 u47 47),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u68 Z1853 68),(R Z7656 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2780 117),Z4609⟩,⟨⟨(R u86 Z1103 86),Z6514,(R u86 Z1103 86),(R u86 Z1103 86)⟩,Z2038,(R u58 (R u57 Z2955 57) 58),(R (R Z5000 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5405,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1346,(R (R Z6970 u64 64) u128 128),Z1346,Z1346⟩,(R (R Z2398 u78 78) u109 109),Z3591⟩,⟨⟨Z436,Z5966,Z436,Z436⟩,⟨(R u96 Z1646 96),Z7323,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2673,(R (R Z4053 u15 15) u79 79)⟩,⟨⟨(R u65 Z849 65),Z6302,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u109 109),(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u53 Z2818 53),(R (R Z4921 u15 15) u79 79)⟩,⟨⟨(R u86 Z1127 86),(R Z6642 u47 47),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2073,(R Z3102 u122 122),(R (R Z5025 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5051 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1178,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1178,Z1178⟩,Z2220,(R Z3259 u128 128)⟩,⟨⟨(R u86 Z264 86),(R Z5549 u106 106),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R (R Z1469 u25 25) u61 61),(R (R Z7067 u64 64) u128 128),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,Z2482,Z3696⟩,⟨⟨(R u4 Z557 4),(R Z6090 u47 47),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1750,(R (R Z7452 u64 64) u128 128),Z1750,Z1750⟩,Z2716,(R Z4196 u91 91)⟩,⟨⟨(R u4 Z978 4),(R Z6390 u47 47),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1976,(R (R Z7796 u64 64) u128 128),Z1976,Z1976⟩,(R Z2881 u64 64),(R (R Z4949 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5233,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z6783,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,Z2245,Z3413⟩,⟨⟨(R u4 Z346 4),(R Z5756 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u14 Z1510 14),(R (R Z7136 u64 64) u128 128),(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u121 (R u117 Z2550 117) 121),Z3786⟩,⟨⟨Z599,Z6162,Z599,Z599⟩,⟨(R u4 Z1822 4),(R (R Z7587 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2743 117),(R Z4556 u106 106)⟩,⟨⟨(R u68 Z1015 68),Z6462,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2020,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2020,Z2020⟩,(R u121 Z2942 121),(R (R (R Z4971 u15 15) u79 79) u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5336,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1316,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1316,Z1316⟩,(R Z2291 u106 106),Z3503⟩,⟨⟨(R u1 Z389 1),Z5838,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1583 96),Z7248,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2648,Z3874⟩,⟨⟨(R u14 Z664 14),Z6234,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u68 Z1860 68),(R Z7674 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2784 117),Z4656⟩,⟨⟨(R u86 Z1113 86),(R (R Z6532 u64 64) u128 128),(R u86 Z1113 86),(R u86 Z1113 86)⟩,Z2052,(R u121 Z3028 121),(R (R Z5008 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5413,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1363 u25 25) u59 59),(R Z6997 u46 46),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,Z2433,Z3611⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5986,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z7358 u46 46),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2681,(R (R Z4068 u15 15) u79 79)⟩,⟨⟨(R u86 Z897 86),Z6318,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1954,(R (R Z7747 u64 64) u128 128),Z1954,Z1954⟩,(R u53 Z2822 53),(R (R (R Z4927 u15 15) u79 79) u106 106)⟩,⟨⟨Z1135,Z6654,Z1135,Z1135⟩,Z2079,(R u121 (R u117 Z3149 117) 121),(R (R (R Z5030 u15 15) u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5055 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,Z6738,Z1182,Z1182⟩,Z2224,Z3331⟩,⟨⟨(R Z303 u15 15),Z5585,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1476,(R (R Z7081 u64 64) u128 128),Z1476,Z1476⟩,Z2489,Z3726⟩,⟨⟨(R u4 Z564 4),Z6102,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1763 u106 106),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2724 53),Z4246⟩,⟨⟨(R u4 Z986 4),Z6406,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2001 u47 47),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2904,(R (R (R Z4955 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5298,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1228 96),(R (R Z6828 u64 64) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2264,Z3424⟩,⟨⟨(R u4 Z353 4),(R Z5775 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1530 96),(R Z7148 u46 46),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2602,Z3806⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z6178,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1831 4),(R Z7601 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2748 117),(R Z4576 u106 106)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z6478 u46 46),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,Z2026,(R u58 (R u57 Z2947 57) 58),(R (R Z4975 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5374 u106 106) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1326,(R Z6897 u46 46),Z1326,Z1326⟩,(R (R (R (R Z2316 u41 41) u46 46) u47 47) u61 61),Z3540⟩,⟨⟨(R u65 Z418 65),Z5858,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1633 96),(R (R Z7264 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2661,Z3880⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6266,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u53 Z1874 53),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 (R u86 Z2788 86) 117),Z4679⟩,⟨⟨(R u86 Z1118 86),Z6562,(R u86 Z1118 86),(R u86 Z1118 86)⟩,Z2061,Z3052,(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5471 u91 91) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1417 u32 32),(R (R Z7015 u64 64) u128 128),(R Z1417 u32 32),(R Z1417 u32 32)⟩,(R (R Z2449 u79 79) u109 109),Z3633⟩,⟨⟨(R Z514 u15 15),Z6006,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u1 Z1663 1),(R (R Z7369 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2694,(R (R Z4088 u15 15) u79 79)⟩,⟨⟨Z935,(R Z6334 u46 46),Z935,Z935⟩,⟨Z1962,(R (R Z7758 u64 64) u128 128),Z1962,Z1962⟩,(R u117 Z2836 117),(R (R Z4933 u15 15) u79 79)⟩,⟨⟨Z1156,(R (R Z6670 u64 64) u128 128),Z1156,Z1156⟩,(R u121 Z2123 121),(R (R Z3206 u122 122) u128 128),(R (R (R Z5035 u15 15) u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5205,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z6746,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,Z2236,Z3353⟩,⟨⟨Z330,Z5675,Z330,Z330⟩,⟨Z1495,(R (R Z7117 u64 64) u128 128),Z1495,Z1495⟩,Z2498,Z3737⟩,⟨⟨(R u68 Z580 68),Z6118,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1789,Z7522,Z1789,Z1789⟩,(R u53 Z2735 53),Z4306⟩,⟨⟨(R u68 Z999 68),Z6426,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2008,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2008,Z2008⟩,(R Z2910 u128 128),(R (R (R Z4960 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5303,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1279 121),(R (R Z6847 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2273,Z3430⟩,⟨⟨(R u68 Z367 68),(R Z5786 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z7172 u64 64) u128 128),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,(R Z2611 u122 122),Z3827⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z6206,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u4 Z1837 4),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2752 117),Z4599⟩,⟨⟨(R u117 Z1064 117),(R (R Z6492 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2030,(R u58 (R u57 Z2951 57) 58),(R (R Z4991 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5381 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1337 u122 122),(R (R Z6931 u64 64) u128 128),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2388,Z3577⟩,⟨⟨(R u65 Z427 65),Z5869,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1638 96),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2668,Z3884⟩,⟨⟨(R u1 Z814 1),Z6286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),(R (R Z7696 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2808 53),Z4690⟩,⟨⟨(R u86 Z1123 86),(R Z6586 u46 46),(R u86 Z1123 86),(R u86 Z1123 86)⟩,Z2067,Z3098,(R (R (R Z5017 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5496 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1431 96),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R (R Z2453 u79 79) u109 109),Z3644⟩,⟨⟨(R Z543 u91 91),(R Z6018 u47 47),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1698 65),(R (R Z7391 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2703,(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R Z964 u91 91),Z6350,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1968,(R Z7764 u46 46),Z1968,Z1968⟩,(R u117 Z2846 117),(R (R (R Z4937 u15 15) u79 79) u91 91)⟩,⟨⟨Z1162,(R (R Z6686 u64 64) u128 128),Z1162,Z1162⟩,(R (R Z2158 u41 41) u46 46),Z3211,(R (R Z5042 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5047 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1172,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1172,Z1172⟩,Z2216,Z3256⟩,⟨⟨(R u65 Z218 65),(R Z5532 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1444 u91 91),Z7058,(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3677⟩,⟨⟨(R u4 Z551 4),Z6054,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1734,(R (R Z7433 u64 64) u128 128),Z1734,Z1734⟩,Z2713,(R (R Z4116 u15 15) u79 79)⟩,⟨⟨Z970,Z6378,Z970,Z970⟩,⟨Z1973,(R (R Z7790 u64 64) u128 128),Z1973,Z1973⟩,Z2871,(R (R (R Z4944 u15 15) u79 79) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5221 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1217 96),(R Z6775 u46 46),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2241,Z3386⟩,⟨⟨(R u4 Z340 4),Z5718,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1500,(R Z7133 u46 46),Z1500,Z1500⟩,(R Z2506 u128 128),Z3758⟩,⟨⟨(R u68 Z589 68),Z6146,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1816,(R (R Z7577 u64 64) u128 128),Z1816,Z1816⟩,(R u117 Z2740 117),Z4398⟩,⟨⟨(R u68 Z1010 68),(R (R Z6446 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2013,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2013,Z2013⟩,(R u121 Z2938 121),(R (R (R Z4965 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5318 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1300,(R Z6874 u46 46),Z1300,Z1300⟩,Z2287,Z3498⟩,⟨⟨(R u68 Z378 68),Z5804,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1571,Z7238,Z1571,Z1571⟩,(R (R Z2639 u49 49) u59 59),Z3866⟩,⟨⟨(R u14 Z658 14),Z6226,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u68 Z1854 68),(R (R Z7659 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2781 117),Z4612⟩,⟨⟨(R u86 Z1105 86),(R Z6524 u47 47),(R u86 Z1105 86),(R u86 Z1105 86)⟩,Z2040,(R u58 (R u57 Z2956 57) 58),(R (R (R Z5002 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5408,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1347,(R Z6978 u46 46),Z1347,Z1347⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3594⟩,⟨⟨(R u14 Z459 14),Z5970,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u96 Z1649 96),(R (R Z7342 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2675,(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R Z885 u22 22),Z6306,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1924,(R Z7737 u46 46),Z1924,Z1924⟩,(R u53 Z2819 53),(R (R (R Z4922 u15 15) u79 79) u91 91)⟩,⟨⟨(R u86 Z1128 86),Z6646,(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2076,(R (R Z3104 u122 122) u128 128),(R (R Z5026 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5052 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1179,(R (R Z6710 u64 64) u128 128),Z1179,Z1179⟩,Z2221,(R Z3260 u128 128)⟩,⟨⟨(R u86 Z270 86),(R Z5562 u109 109),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R (R Z1470 u25 25) u61 61),Z7072,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,Z2484,Z3710⟩,⟨⟨(R u4 Z560 4),(R Z6092 u47 47),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1760 u106 106),(R (R Z7478 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2717,(R Z4214 u106 106)⟩,⟨⟨(R u4 Z980 4),Z6394,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1977,(R (R Z7802 u64 64) u128 128),Z1977,Z1977⟩,(R Z2883 u64 64),(R (R Z4950 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5256,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z6789 u46 46),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,Z2247,Z3417⟩,⟨⟨(R u4 Z347 4),(R Z5758 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u14 Z1519 14),(R Z7141 u46 46),(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R u121 (R u117 Z2551 117) 121),Z3787⟩,⟨⟨(R u14 Z609 14),(R (R Z6166 u64 64) u128 128),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u4 Z1825 4),Z7588,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2744 117),(R Z4566 u106 106)⟩,⟨⟨(R u68 Z1016 68),Z6466,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2021,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z2021,Z2021⟩,(R u121 Z2943 121),(R (R Z4972 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5338,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1317,(R (R Z6883 u64 64) u128 128),Z1317,Z1317⟩,(R Z2292 u106 106),Z3505⟩,⟨⟨(R u1 Z392 1),Z5841,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1588 96),(R Z7253 u46 46),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2649,Z3875⟩,⟨⟨(R u14 Z666 14),Z6246,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u68 Z1862 68),(R (R Z7677 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2785 117),Z4674⟩,⟨⟨(R u86 Z1114 86),Z6546,(R u86 Z1114 86),(R u86 Z1114 86)⟩,Z2056,(R u121 Z3036 121),(R (R Z5009 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5417,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1367 u25 25) u59 59),(R (R Z7000 u64 64) u128 128),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,Z2435,Z3613⟩,⟨⟨(R Z490 u106 106),Z5990,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u96 Z1657 96) u128 128),Z7360,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2683,(R (R Z4076 u15 15) u79 79)⟩,⟨⟨(R u86 Z908 86),Z6322,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1957,(R Z7750 u46 46),Z1957,Z1957⟩,(R u117 Z2833 117),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨Z1137,(R Z6658 u46 46),Z1137,Z1137⟩,Z2080,Z3158,(R (R (R Z5032 u15 15) u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5056 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6740,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,Z2226,Z3337⟩,⟨⟨(R Z306 u15 15),Z5586,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1479,Z7086,Z1479,Z1479⟩,Z2491,Z3729⟩,⟨⟨(R u4 Z566 4),Z6106,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1764 u106 106),(R (R Z7488 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2725 53),(R Z4273 u106 106)⟩,⟨⟨(R u4 Z987 4),Z6410,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2003 u47 47),(R (R Z7822 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R Z2906 u128 128),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5299,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1268 121),(R Z6835 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2266,Z3425⟩,⟨⟨(R u68 Z361 68),(R Z5777 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u86 Z1531 86),(R (R Z7162 u64 64) u128 128),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R Z2607 u122 122),Z3808⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z6182,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1833 4),(R (R Z7604 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2749 117),(R Z4582 u106 106)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z6484 u47 47),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,Z2027,(R u58 (R u57 Z2948 57) 58),(R (R Z4976 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5378 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1328,(R (R Z6916 u64 64) u128 128),Z1328,Z1328⟩,(R (R (R (R Z2318 u41 41) u46 46) u47 47) u61 61),Z3547⟩,⟨⟨(R u65 Z421 65),Z5860,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1634 96),(R (R Z7286 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2665,Z3881⟩,⟨⟨(R u96 Z803 96),Z6270,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 Z1879 53),(R (R Z7687 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 (R u86 Z2789 86) 117),Z4680⟩,⟨⟨(R u86 Z1119 86),(R (R Z6566 u64 64) u128 128),(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2064,Z3072,(R (R (R Z5014 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5478 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1418,(R (R Z7021 u64 64) u128 128),Z1418,Z1418⟩,(R (R Z2450 u79 79) u109 109),Z3637⟩,⟨⟨(R Z515 u15 15),Z6010,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1689 65),(R (R Z7382 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2695,(R (R (R Z4092 u15 15) u79 79) u109 109)⟩,⟨⟨Z938,(R Z6338 u47 47),Z938,Z938⟩,⟨Z1963,(R Z7759 u46 46),Z1963,Z1963⟩,(R u117 Z2843 117),(R (R Z4934 u15 15) u79 79)⟩,⟨⟨Z1158,(R Z6674 u46 46),Z1158,Z1158⟩,(R u121 Z2125 121),(R (R Z3207 u122 122) u128 128),(R (R Z5038 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1211 86),(R (R Z6747 u64 64) u128 128),(R u86 Z1211 86),(R u86 Z1211 86)⟩,Z2237,Z3355⟩,⟨⟨(R Z332 u79 79),Z5691,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1496,Z7119,Z1496,Z1496⟩,(R Z2501 u128 128),Z3738⟩,⟨⟨(R u68 Z581 68),Z6122,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1802,(R (R Z7530 u64 64) u128 128),Z1802,Z1802⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),Z4308⟩,⟨⟨(R u68 Z1002 68),(R Z6434 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2009,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2009,Z2009⟩,(R Z2911 u128 128),(R (R (R Z4961 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5304,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1280 121),(R Z6853 u47 47),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2274,Z3469⟩,⟨⟨(R u68 Z371 68),(R Z5787 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1553,Z7217,Z1553,Z1553⟩,Z2613,Z3829⟩,⟨⟨(R u14 Z653 14),Z6210,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u4 Z1838 4),(R (R Z7632 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2754 53),Z4600⟩,⟨⟨(R u117 Z1065 117),Z6494,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2032,(R u58 (R u57 Z2952 57) 58),(R (R Z4993 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5401,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1338 u122 122),(R (R Z6958 u64 64) u128 128),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R Z2395 u106 106) u109 109),Z3585⟩,⟨⟨(R u65 Z428 65),Z5954,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1640 96),Z7297,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2670,Z3885⟩,⟨⟨(R u65 Z840 65),(R (R Z6290 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),(R (R Z7704 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2809 53),Z4692⟩,⟨⟨(R u86 Z1124 86),Z6602,(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z2070,(R (R Z3099 u122 122) u128 128),(R (R (R Z5018 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5500 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1432 96),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2454,Z3647⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6022,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1703 65),(R Z7393 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2706,(R (R Z4108 u15 15) u79 79)⟩,⟨⟨Z966,Z6354,Z966,Z966⟩,⟨Z1969,(R (R (R Z7765 u46 46) u64 64) u128 128),Z1969,Z1969⟩,(R u117 Z2847 117),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨Z1163,(R (R Z6688 u64 64) u128 128),Z1163,Z1163⟩,Z2189,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R (R Z5043 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5048 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1176,(R Z6702 u47 47),Z1176,Z1176⟩,Z2217,Z3257⟩,⟨⟨(R u65 Z219 65),(R Z5545 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1447,(R Z7064 u46 46),Z1447,Z1447⟩,(R (R Z2480 u46 46) u64 64),Z3682⟩,⟨⟨(R u4 Z554 4),Z6078,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1735,(R Z7449 u46 46),Z1735,Z1735⟩,Z2714,(R (R Z4118 u15 15) u79 79)⟩,⟨⟨(R u4 Z973 4),Z6382,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1974,(R (R (R Z7793 u46 46) u64 64) u128 128),Z1974,Z1974⟩,Z2878,(R (R Z4947 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5225 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z6777,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,Z2242,Z3388⟩,⟨⟨(R u4 Z341 4),Z5741,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u14 Z1506 14),(R Z7134 u47 47),(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R u121 (R u117 Z2538 117) 121),Z3759⟩,⟨⟨(R u68 Z590 68),Z6150,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1817,Z7578,Z1817,Z1817⟩,(R u117 Z2741 117),Z4414⟩,⟨⟨(R u68 Z1012 68),(R (R Z6448 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2014,(R (R Z7842 u64 64) u128 128),Z2014,Z2014⟩,(R u121 Z2939 121),(R (R Z4968 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5322 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1302,(R Z6879 u46 46),Z1302,Z1302⟩,(R Z2289 u106 106),Z3500⟩,⟨⟨(R u68 Z379 68),Z5814,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z7244 u46 46),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,Z2645,Z3868⟩,⟨⟨(R u14 Z660 14),(R (R Z6230 u64 64) u128 128),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u68 Z1857 68),(R (R Z7666 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2782 117),(R Z4644 u109 109)⟩,⟨⟨(R u86 Z1108 86),Z6526,(R u86 Z1108 86),(R u86 Z1108 86)⟩,Z2044,(R u121 Z3026 121),(R (R Z5005 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5409,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1349,(R (R Z6981 u64 64) u128 128),Z1349,Z1349⟩,(R (R Z2400 u78 78) u106 106),Z3595⟩,⟨⟨Z464,Z5974,Z464,Z464⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z7349 u46 46),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2677,(R (R Z4060 u15 15) u79 79)⟩,⟨⟨(R Z887 u22 22),Z6310,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1937,(R Z7738 u47 47),Z1937,Z1937⟩,(R u53 Z2820 53),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z1129,(R (R Z6650 u64 64) u128 128),Z1129,Z1129⟩,Z2077,(R u121 (R u117 Z3136 117) 121),(R (R Z5027 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5053 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,Z6732,Z1180,Z1180⟩,Z2222,(R Z3261 u128 128)⟩,⟨⟨(R Z276 u78 78),Z5575,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1472 u25 25) u61 61),(R Z7078 u46 46),(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,Z2485,Z3719⟩,⟨⟨(R u4 Z561 4),(R (R Z6098 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1761,(R Z7484 u46 46),Z1761,Z1761⟩,Z2718,Z4220⟩,⟨⟨(R u4 Z982 4),(R (R Z6398 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,(R Z7804 u46 46),Z1984,Z1984⟩,Z2891,(R (R Z4951 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5271 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1224 86),(R Z6790 u47 47),(R u86 Z1224 86),(R u86 Z1224 86)⟩,Z2248,Z3420⟩,⟨⟨(R u4 Z351 4),(R Z5759 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1527 96),(R Z7142 u47 47),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2576,Z3789⟩,⟨⟨Z619,Z6170,Z619,Z619⟩,⟨(R u4 Z1827 4),(R Z7593 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2745 117),(R Z4567 u106 106)⟩,⟨⟨(R u53 Z1038 53),Z6470,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2024,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2024,Z2024⟩,(R u121 Z2944 121),(R (R Z4973 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5339,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1322,Z6888,Z1322,Z1322⟩,Z2293,Z3538⟩,⟨⟨(R u1 Z398 1),Z5854,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1594,(R Z7254 u47 47),Z1594,Z1594⟩,Z2659,Z3878⟩,⟨⟨(R u14 Z669 14),Z6250,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u68 Z1863 68),(R (R Z7681 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R u86 Z2786 86) 117),Z4676⟩,⟨⟨(R u86 Z1115 86),(R Z6554 u46 46),(R u86 Z1115 86),(R u86 Z1115 86)⟩,Z2058,(R u121 Z3037 121),(R (R Z5010 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5428 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1394,(R Z7005 u46 46),Z1394,Z1394⟩,Z2444,Z3620⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5994,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7361 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2690,(R (R Z4080 u15 15) u79 79)⟩,⟨⟨Z914,Z6326,Z914,Z914⟩,⟨Z1959,(R Z7751 u47 47),Z1959,Z1959⟩,(R u117 Z2834 117),(R (R (R Z4929 u15 15) u79 79) u109 109)⟩,⟨⟨Z1146,(R Z6662 u47 47),Z1146,Z1146⟩,Z2081,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z5033 u15 15) u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5194,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1207 u32 32),(R Z6744 u46 46),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2232,Z3351⟩,⟨⟨(R Z328 u79 79),Z5661,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1487,Z7098,Z1487,Z1487⟩,Z2493,Z3733⟩,⟨⟨(R u68 Z574 68),Z6110,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1782,(R (R Z7511 u64 64) u128 128),Z1782,Z1782⟩,(R u53 Z2728 53),(R Z4274 u106 106)⟩,⟨⟨(R u4 Z989 4),Z6418,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2004,(R (R Z7826 u64 64) u128 128),Z2004,Z2004⟩,(R Z2907 u128 128),(R (R (R Z4957 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5300,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1270 121),(R Z6844 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2267,Z3427⟩,⟨⟨(R u68 Z365 68),(R Z5779 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u86 Z1535 86),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R Z2608 u122 122),Z3823⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z6186,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1834 4),(R (R Z7626 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2750 117),(R Z4584 u106 106)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z6486,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,Z2028,(R u58 (R u57 Z2949 57) 58),(R (R Z4977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5379 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1331,Z6919,Z1331,Z1331⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3550⟩,⟨⟨(R u65 Z422 65),Z5864,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1635 96),(R (R Z7287 u46 46) u47 47),(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2666,Z3882⟩,⟨⟨(R u96 Z804 96),Z6274,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 Z1885 53),Z7688,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2806,Z4683⟩,⟨⟨(R u86 Z1121 86),(R (R Z6568 u64 64) u128 128),(R u86 Z1121 86),(R u86 Z1121 86)⟩,Z2065,Z3086,(R (R (R Z5015 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5480 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1419 u32 32),(R (R Z7030 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R (R Z2451 u79 79) u109 109),Z3641⟩,⟨⟨Z517,(R Z6014 u46 46),Z517,Z517⟩,⟨(R u65 Z1692 65),(R Z7384 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2697,(R (R Z4095 u15 15) u79 79)⟩,⟨⟨Z940,Z6342,Z940,Z940⟩,⟨Z1965,(R Z7760 u47 47),Z1965,Z1965⟩,(R u117 Z2844 117),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨Z1160,(R Z6678 u47 47),Z1160,Z1160⟩,(R (R Z2131 u106 106) u109 109),(R Z3208 u128 128),(R (R Z5039 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5213 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1212 86),(R Z6760 u46 46),(R u86 Z1212 86),(R u86 Z1212 86)⟩,Z2238,Z3357⟩,⟨⟨Z334,Z5700,Z334,Z334⟩,⟨Z1497,(R Z7124 u46 46),Z1497,Z1497⟩,(R Z2503 u128 128),Z3739⟩,⟨⟨(R u68 Z583 68),Z6126,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1813,(R Z7542 u46 46),Z1813,Z1813⟩,(R u117 Z2737 117),(R Z4346 u91 91)⟩,⟨⟨(R u68 Z1004 68),(R Z6438 u47 47),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2010,(R (R Z7832 u64 64) u128 128),Z2010,Z2010⟩,(R u121 Z2935 121),(R (R (R Z4962 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5305,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1282 u91 91),(R (R Z6855 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2276,Z3471⟩,⟨⟨(R u68 Z372 68),(R Z5788 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1564,(R Z7223 u46 46),Z1564,Z1564⟩,Z2623,Z3830⟩,⟨⟨(R u14 Z654 14),(R Z6218 u46 46),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u68 Z1848 68),(R (R Z7642 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2755 53),Z4604⟩,⟨⟨(R u117 Z1067 117),Z6498,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2033,(R u58 (R u57 Z2953 57) 58),(R (R Z4995 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5403,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1339 u122 122),Z6964,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3586⟩,⟨⟨(R u65 Z430 65),Z5958,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1643 96),(R Z7303 u46 46),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2671,Z3886⟩,⟨⟨(R u65 Z843 65),Z6294,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1909 117),(R (R Z7727 u46 46) u47 47),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2810 53),Z4696⟩,⟨⟨(R u86 Z1125 86),(R (R Z6626 u64 64) u128 128),(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2071,(R (R Z3100 u122 122) u128 128),(R (R (R Z5019 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5506 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1433 96),(R (R Z7036 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2472,Z3649⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z6026 u64 64) u128 128),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1706,(R (R (R Z7394 u46 46) u64 64) u128 128),Z1706,Z1706⟩,Z2707,(R (R Z4112 u15 15) u79 79)⟩,⟨⟨(R Z967 u91 91),Z6358,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1970,(R (R (R Z7767 u47 47) u64 64) u128 128),Z1970,Z1970⟩,(R u117 Z2848 117),(R (R Z4941 u15 15) u79 79)⟩,⟨⟨Z1165,(R (R Z6690 u46 46) u47 47),Z1165,Z1165⟩,Z2198,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z5044 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18836 ok18836)
