import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24699 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1523770) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 7010555464011580047382) (lf 97318390292645) (lf 97318390292645)) (lf 183625824387086) (lf 2056371)) (node (node (lf 14027071633) (lf 8486529217773582450784) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 91270202834976) (lf 3691421747) (lf 3691421747)) (lf 12765696388745191374874) (lf 14093884496544902529086)) (node (node (lf 14698111115) (lf 7231952416195958210572) (lf 14698111115) (lf 14698111115)) (node (lf 66524279119913) (lf 999903582692556848) (lf 66524279119913) (lf 66524279119913)) (lf 108203214782563847118798918) (lf 3490127)) (node (node (lf 56628540203047) (lf 104463134605326) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551833775) (lf 972886377337913414) (lf 140200551833775) (lf 140200551833775)) (lf 893029) (lf 98967589650476))) (node (node (node (lf 1384601) (lf 1785946) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 7969849206241004863510) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1728595) (lf 16980549813)) (node (node (lf 14161240211) (lf 1022431475360464928) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 999903581618815008) (lf 31339638464533) (lf 31339638464533)) (lf 123710025195735) (lf 3260685)) (node (node (lf 87971266199692) (lf 127552744914956) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638710399003) (lf 7674701319752812838968) (lf 34638710399003) (lf 34638710399003)) (lf 66528037642281) (lf 3318163)) (node (node (lf 1035927981531652258) (lf 82473304375316) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1459221259681833026) (lf 127558247841884) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 7584210991) (lf 136350985551916))) (node (node (node (lf 7453250302387237781643) (lf 126458467762266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 14899396630) (lf 131404458762415) (lf 131404458762415)) (lf 119311441748119) (lf 136905641238745)) (node (node (lf 117657945956498) (lf 15235416144) (lf 117657945956498) (lf 117657945956498)) (node (lf 134702591025301) (lf 14899478560) (lf 134702591025301) (lf 134702591025301)) (lf 1585320401323098144) (lf 3309863)) (node (node (lf 1318945) (lf 7231817309306648477710) (lf 1318945) (lf 1318945)) (node (lf 9224227824150619963546) (lf 882808887232200764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9150666052579048063176) (lf 3285391)) (node (node (lf 11879653541) (lf 7969840197942238478356) (lf 11879653541) (lf 11879653541)) (lf 4899528773) (lf 13577312605488510992432) (lf 8855464071760653877294))) (node (node (node (lf 3288473615) (lf 138553901154406) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 999903581216161818) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 123709622509769) (lf 2072701)) (node (node (lf 10805780631) (lf 7231799293808627335180) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957927) (lf 122056797290532) (lf 101717107957927) (lf 101717107957927)) (lf 1859747) (lf 3440955)) (node (node (lf 10773132750418941878306) (lf 91268994875406) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 16980091053) (lf 114361960628286) (lf 16980091053) (lf 16980091053)) (lf 1941707) (lf 3391869)) (node (node (lf 12550791339) (lf 999883789738131478) (lf 12550791339) (lf 12550791339)) (lf 15638012101) (lf 958563) (lf 125356405981236)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 6936804516513626652694) (lf 103915460059277) (lf 103915460059277)) (lf 7584096337) (lf 1126034062429536434)) (node (node (lf 1543675923) (lf 1022431474152505358) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 999895885037305888) (lf 12550840499) (lf 12550840499)) (lf 122610245066907) (lf 140204511576254)) (node (node (lf 981886983751221386) (lf 7969840193544191967244) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101717107974297) (lf 108863462883376) (lf 101717107974297) (lf 101717107974297)) (lf 128108608413863) (lf 3211609)) (node (node (lf 100616656707747) (lf 936826793993306126) (lf 100616656707747) (lf 100616656707747)) (node (lf 139650796044462) (lf 127556637229126) (lf 139650796044462) (lf 139650796044462)) (lf 892973) (lf 1409068))) (node (node (node (lf 1138699) (lf 1966192) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 7305793441184017317910) (lf 1433647) (lf 1433647)) (lf 14430134467) (lf 8121147495)) (node (node (lf 10268876947) (lf 16845668388) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025196665124454420) (lf 107762877497376) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1144037465621479638) (lf 3277077)) (node (node (lf 103364831641740) (lf 5682272792713718054926) (lf 103364831641740) (lf 103364831641740)) (node (lf 94905178115550791936065562) (lf 107764488110136) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 136904835916005) (lf 3375461)) (node (node (lf 3825541159) (lf 6493974571253223391252) (lf 3825541159) (lf 3825541159)) (lf 15302435010) (lf 8523735087) (lf 102266258800686))) (node (node (node (lf 11610988683) (lf 139652607492186) (lf 11610988683) (lf 11610988683)) (node (lf 105015105872015) (lf 7231844337501482516506) (lf 105015105872015) (lf 105015105872015)) (lf 122609976631447) (lf 136905574121688)) (node (node (lf 1253401) (lf 2056284) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 792723700545093668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123710025113761) (lf 3211569)) (node (node (lf 15100813457) (lf 84671925010446) (lf 15100813457) (lf 15100813457)) (node (lf 33539064504365) (lf 7969930291925018607676) (lf 33539064504365) (lf 33539064504365)) (lf 9150666052579047833768) (lf 3457393)) (node (node (lf 15637815465) (lf 108861583835156) (lf 15637815465) (lf 15637815465)) (lf 5436416069) (lf 132507191877809) (lf 9371981913024715604014))) (node (node (node (lf 5435957261) (lf 138555109113976) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 936833391063072794) (lf 97318524526737) (lf 97318524526737)) (lf 136903762043033) (lf 14020088513050138345532)) (node (node (lf 12416393365) (lf 693631314603229196) (lf 12416393365) (lf 12416393365)) (node (lf 101717107859607) (lf 96768163708966) (lf 101717107859607) (lf 101717107859607)) (lf 107598678076773038304280612) (lf 3195197)) (node (node (lf 125905424130211) (lf 96766553096206) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341815) (lf 14899724350) (lf 4228341815) (lf 4228341815)) (lf 1958091) (lf 3506557)) (node (node (lf 6862972516324592599178) (lf 6936696430122569564182) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8560262142083443769540) (lf 974931) (lf 1490998)))) (node (node (node (node (lf 335889) (lf 139650460008506) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 828744800982728726) (lf 103915728511117) (lf 103915728511117)) (lf 132506252353737) (lf 8121131061)) (node (node (lf 10134659219) (lf 16845537300) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 828750298540867616) (lf 12282388643) (lf 12282388643)) (lf 1126021967331803290) (lf 3383707)) (node (node (lf 10403094669) (lf 104463000387596) (lf 10403094669) (lf 10403094669)) (node (lf 136901614280873) (lf 118759067680816) (lf 136901614280873) (lf 136901614280873)) (lf 1908841) (lf 3342681)) (node (node (lf 100617059360931) (lf 9530212366) (lf 100617059360931) (lf 100617059360931)) (node (lf 13356277955) (lf 1044949469739319376) (lf 13356277955) (lf 13356277955)) (lf 16980484325) (lf 125355869110316))) (node (node (node (lf 10403029131) (lf 119861129461846) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 108861718052886) (lf 34637770711055) (lf 34637770711055)) (lf 981902380672499858) (lf 8523800663)) (node (node (lf 1237015) (lf 16845832248) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 936836689597956128) (lf 103915996995749) (lf 103915996995749)) (lf 139653010940118) (lf 3162395)) (node (node (lf 2214780943) (lf 7010438366023221690382) (lf 2214780943) (lf 2214780943)) (node (lf 105016045559963) (lf 118759604551736) (lf 105016045559963) (lf 105016045559963)) (lf 136904835915945) (lf 3408231)) (node (node (lf 7046766629) (lf 87970862596116) (lf 7046766629) (lf 7046766629)) (lf 127008023060679) (lf 16175194287) (lf 123156980039726))) (node (node (node (lf 96216999387275) (lf 138553498501216) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781442908838841073806) (lf 87971265249306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 972895731106496662) (lf 1024123)) (node (node (lf 5972893719) (lf 5903597691702104670220) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 7674692301558441803812) (lf 1499191) (lf 1499191)) (lf 123709958062240) (lf 3375413)) (node (node (lf 11476967587) (lf 7231844330904412749838) (lf 11476967587) (lf 11476967587)) (node (lf 1423171021246464044) (lf 118759872987196) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 892971) (lf 3506547)) (node (node (lf 3154485291) (lf 14899380244) (lf 3154485291) (lf 3154485291)) (lf 7047094345) (lf 132506789224625) (lf 1474612))) (node (node (node (lf 9731956877) (lf 123159932829786) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833321) (lf 10335518746) (lf 132503030833321) (lf 132503030833321)) (lf 1008925627905540248) (lf 139105000128700)) (node (node (lf 14564139161) (lf 720652912367501324) (lf 14564139161) (lf 14564139161)) (node (lf 855785096552530070) (lf 7674701309857208188966) (lf 855785096552530070) (lf 855785096552530070)) (lf 134705812644037) (lf 3260741)) (node (node (lf 99517413531813) (lf 8560117990604973473806) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 108864805060676) (lf 8523341883) (lf 8523341883)) (lf 2056363) (lf 3408255)) (node (node (lf 24741897609229) (lf 7969714098252183502870) (lf 24741897609229) (lf 24741897609229)) (lf 6241787973) (lf 679987) (lf 126456051843126)))) (node (node (node (node (lf 1188989886728962064) (lf 131953878499386) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 130303739076749) (lf 846759199492243478) (lf 130303739076749) (lf 130303739076749)) (lf 131955422724240) (lf 16980582645)) (node (node (lf 10403111059) (lf 16845553686) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 846764697050382368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 68725987057755) (lf 3260681)) (node (node (lf 12684894357) (lf 972854491500707852) (lf 12684894357) (lf 12684894357)) (node (lf 1116994424628740248) (lf 127555160834096) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 66528037642341) (lf 3473755)) (node (node (lf 819750800968704162) (lf 5903633724897170210836) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14161600707) (lf 122060286951512) (lf 14161600707) (lf 14161600707)) (lf 1957999) (lf 138550008840236))) (node (node (node (lf 11476787339) (lf 138552827412566) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 122055857766422) (lf 97318524510351) (lf 97318524510351)) (lf 12618104419557713788950) (lf 2039929)) (node (node (lf 118207768879251) (lf 16845881406) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 122056528855072) (lf 103916265447573) (lf 103916265447573)) (lf 53332555800609) (lf 3277089)) (node (node (lf 4228079639) (lf 82472901722126) (lf 4228079639) (lf 4228079639)) (node (lf 105015911276699) (lf 127555697705016) (lf 105015911276699) (lf 105015911276699)) (lf 136904835899593) (lf 3309929)) (node (node (lf 11342766245) (lf 96766955749396) (lf 11342766245) (lf 11342766245)) (lf 1035945575462789314) (lf 1974385) (lf 136351119769646))) (node (node (node (lf 11678113930) (lf 136354743648356) (lf 11678113930) (lf 11678113930)) (node (lf 1450033) (lf 828747000005984282) (lf 1450033) (lf 1450033)) (lf 66526963769431) (lf 2072827)) (node (node (lf 3825475609) (lf 999877191997177868) (lf 3825475609) (lf 3825475609)) (node (lf 34638307581975) (lf 855774095328395300) (lf 34638307581975) (lf 34638307581975)) (lf 843875) (lf 3277113)) (node (node (lf 12013887651) (lf 87970459942926) (lf 12013887651) (lf 12013887651)) (node (lf 12685107373) (lf 127555966140476) (lf 12685107373) (lf 12685107373)) (lf 13355992209000642658346) (lf 3449251)) (node (node (lf 11611234467) (lf 7010456384819777716246) (lf 11611234467) (lf 11611234467)) (lf 14564270279) (lf 1085498367919390896) (lf 131953475846196))) (node (node (node (lf 10805715085) (lf 136354743648356) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 6936714450018637217824) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1117015867454455960) (lf 1720444884832141422)) (node (node (lf 10404369013426299748362) (lf 7674638245168773726220) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1515577) (lf 11140825126) (lf 1515577) (lf 1515577)) (lf 9003074085041039229092) (lf 3359055)) (node (node (lf 1026919682362613922) (lf 103363622961166) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8523341871) (lf 122058944774212) (lf 8523341871) (lf 8523341871)) (lf 8389533805) (lf 3539327)) (node (node (lf 33538124849165) (lf 6789140491931134230550) (lf 33538124849165) (lf 33538124849165)) (lf 1495254456089575436) (lf 2007251) (lf 139650191573046))))) (node (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 792716003963699222) (lf 103915728511147) (lf 103915728511147)) (lf 1712209) (lf 1859795)) (node (node (lf 14027202705) (lf 16845471756) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 7010555469509138186272) (lf 3959857203) (lf 3959857203)) (lf 1558312547454246938) (lf 140203773386943)) (node (node (lf 14698373275) (lf 7674674273965792755724) (lf 14698373275) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 104465416306736) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 108203214782563297027211302) (lf 3424599)) (node (node (lf 10846928735012546469922) (lf 7305793436785970806798) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 105015844192430) (lf 118760544075846) (lf 105015844192430) (lf 105015844192430)) (lf 7315693613) (lf 8486313016404165951532))) (node (node (node (lf 1646745) (lf 1835104) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 855766398747000854) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6107619411) (lf 16443547829)) (node (node (lf 1243022086067363858) (lf 15235022880) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 33538661720085) (lf 104464342564896) (lf 33538661720085) (lf 33538661720085)) (lf 140202833862875) (lf 3178773)) (node (node (lf 103364831690900) (lf 6493920524759159963662) (lf 103364831690900) (lf 103364831690900)) (node (lf 94905178124558541550665770) (lf 104465953177656) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 108807751488355205487591464) (lf 3375457)) (node (node (lf 1384489) (lf 6493947549655459119124) (lf 1384489) (lf 1384489)) (node (lf 125907571876035) (lf 1818716) (lf 125907571876035) (lf 125907571876035)) (lf 8523735143) (lf 9298194935630231552044))) (node (node (node (lf 1155085) (lf 131956025983066) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 127553416003606) (lf 131403519221903) (lf 131403519221903)) (lf 122610110881991) (lf 136905641238713)) (node (node (lf 963870386017198226) (lf 16846028880) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 103915996881045) (lf 127554087092256) (lf 103915996881045) (lf 103915996881045)) (lf 1585320401323032608) (lf 3440941)) (node (node (lf 6509830169) (lf 7674539167076483022862) (lf 6509830169) (lf 6509830169)) (node (lf 9224218816401005428890) (lf 8560172059089269456956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9150666052579048063144) (lf 3375473)) (node (node (lf 12416524453) (lf 103364025614356) (lf 12416524453) (lf 12416524453)) (lf 5436416071) (lf 13577312605488510795824) (lf 9150611976940543574062))) (node (node (node (lf 5435957263) (lf 136355548954736) (lf 5435957263) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 104463939911706) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 136904298930391) (lf 14020088513050675347548)) (node (node (lf 12416393367) (lf 675616916093714444) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957911) (lf 11006607396) (lf 101717107957911) (lf 101717107957911)) (lf 1876069) (lf 3473723)) (node (node (lf 10773348923201055662114) (lf 7010555459613533536270) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1135011022429913260) (lf 118760007204926) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1941675) (lf 3416479)) (node (node (lf 11745452171) (lf 84672461881366) (lf 11745452171) (lf 11745452171)) (lf 14564335817) (lf 958547) (lf 136351522422836)))) (node (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 7231952421693516349462) (lf 103915728511141) (lf 103915728511141)) (lf 7584096337) (lf 2007157)) (node (node (lf 1812111379) (lf 15234875406) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 96767761055776) (lf 12148170915) (lf 12148170915)) (lf 122610245001371) (lf 1148555359906676926)) (node (node (lf 10805797013) (lf 846753701934104588) (lf 10805797013) (lf 10805797013)) (node (lf 136901614297269) (lf 999913478297354288) (lf 136901614297269) (lf 136901614297269)) (lf 1071984270166999238) (lf 3227993)) (node (node (lf 100617059377319) (lf 114358739402766) (lf 100617059377319) (lf 100617059377319)) (node (lf 139650796011694) (lf 972891874896052304) (lf 139650796011694) (lf 139650796011694)) (lf 16175177957) (lf 117659287601196))) (node (node (node (lf 1006739467) (lf 2031736) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 7674728322658879438870) (lf 34637904994343) (lf 34637904994343)) (lf 14430134419) (lf 8121147479)) (node (node (lf 12147925139) (lf 16845684774) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447603) (lf 7674737335355692335136) (lf 103916265447603) (lf 103916265447603)) (lf 123160269373654) (lf 3293461)) (node (node (lf 2214813719) (lf 5903633721598635327502) (lf 2214813719) (lf 2214813719)) (node (lf 94905178124557991190806554) (lf 108863999754296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 136905372803303) (lf 3391845)) (node (node (lf 7046766631) (lf 6789122476433113088020) (lf 7046766631) (lf 7046766631)) (lf 15302459589) (lf 909359) (lf 1425454))) (node (node (node (lf 11611021453) (lf 125359358771296) (lf 11611021453) (lf 11611021453)) (node (lf 131404458745999) (lf 7674566195271317061658) (lf 131404458745999) (lf 131404458745999)) (lf 122609976533143) (lf 136905574121656)) (node (node (lf 1677910037) (lf 1859806) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 96768029491236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123709622460577) (lf 3244337)) (node (node (lf 123156108083344) (lf 6493974567954688507918) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570860085) (lf 8560226102284798001212) (lf 68723570860085) (lf 68723570860085)) (lf 9150666052578913616040) (lf 3482023)) (node (node (lf 15637881001) (lf 114359142055956) (lf 15637881001) (lf 15637881001)) (lf 5973286981) (lf 132507057856721) (lf 9372026949020989390894))) (node (node (node (lf 3288604689) (lf 139654620758136) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 114359544709146) (lf 132503030849709) (lf 132503030849709)) (lf 136904298930377) (lf 114852565098911132447113276)) (node (node (lf 14563877013) (lf 6493974566855176880140) (lf 14563877013) (lf 14563877013)) (node (lf 105015642841239) (lf 7674674288259443916838) (lf 105015642841239) (lf 105015642841239)) (lf 107598678076771388835266596) (lf 3244349)) (node (node (lf 99517413499043) (lf 6936804512115580141582) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705591) (lf 127556100358206) (lf 69823216705591) (lf 69823216705591)) (lf 1958059) (lf 3539325)) (node (node (lf 1417261) (lf 7010483406417541988374) (lf 1417261) (lf 1417261)) (lf 14698504387) (lf 974899) (lf 117659958689846)))) (node (node (node (node (lf 598033) (lf 117660227125306) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 999900282412793878) (lf 130304812916909) (lf 130304812916909)) (lf 132506252353681) (lf 8389566565)) (node (node (lf 10403094675) (lf 1022405086409916438) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 999900283083882528) (lf 12282388627) (lf 12282388627)) (lf 1126020317460381850) (lf 3178761)) (node (node (lf 12684845205) (lf 107761535320076) (lf 12684845205) (lf 12684845205)) (node (lf 136901614280857) (lf 122057602596912) (lf 136901614280857) (lf 136901614280857)) (lf 62129454243941) (lf 3359067)) (node (node (lf 127005338427555) (lf 1044957168870948878) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624713411) (lf 13959397456) (lf 13624713411) (lf 13624713411)) (lf 15906676909) (lf 126455380754476))) (node (node (node (lf 11476770955) (lf 125358687682646) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 936831192039817238) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1761367) (lf 8523800631)) (node (node (lf 3691192343) (lf 16845865020) (lf 3691192343) (lf 3691192343)) (node (lf 103915996995733) (lf 114359947362336) (lf 103915996995733) (lf 103915996995733)) (lf 139652943790294) (lf 3490079)) (node (node (lf 4228128791) (lf 7231799294908138962958) (lf 4228128791) (lf 4228128791)) (node (lf 103916399648939) (lf 122058139467832) (lf 103916399648939) (lf 103916399648939)) (lf 136905372803301) (lf 3424615)) (node (node (lf 3825606697) (lf 7674584206371291693076) (lf 3825606697) (lf 3825606697)) (lf 127008023044291) (lf 17114718439) (lf 125356003328046))) (node (node (node (lf 95667176464522) (lf 139653010145376) (lf 95667176464522) (lf 95667176464522)) (node (lf 8781505959783715651726) (lf 91269800181786) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 999917878962077846) (lf 1040507)) (node (node (lf 2214797333) (lf 6493893502061884063756) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930791) (lf 846766896073637924) (lf 34638441930791) (lf 34638441930791)) (lf 123709957996704) (lf 3424565)) (node (node (lf 12013838499) (lf 7674566188674247294990) (lf 12013838499) (lf 12013838499)) (node (lf 103916399665325) (lf 1044938474623041596) (lf 103916399665325) (lf 103916399665325)) (lf 909411) (lf 3252619)) (node (node (lf 3959791659) (lf 127553281785876) (lf 3959791659) (lf 3959791659)) (lf 7047159881) (lf 1085498367919587536) (lf 119858847760436))) (node (node (node (lf 10805715087) (lf 125358956118106) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833297) (lf 14899429402) (lf 132503030833297) (lf 132503030833297)) (lf 1117015867454570648) (lf 139105000063164)) (node (node (lf 7969822190145161576596) (lf 999887087601975308) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 828762948696850582) (lf 104464745218086) (lf 828762948696850582) (lf 828762948696850582)) (lf 134705812644005) (lf 3342661)) (node (node (lf 125906229502117) (lf 101164599672846) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 936856480807256132) (lf 4228309039) (lf 4228309039)) (lf 1663147) (lf 3441023)) (node (node (lf 33538393350181) (lf 720658409925640214) (lf 33538393350181) (lf 33538393350181)) (lf 5436383245) (lf 111830139851395718072385586) (lf 131953610063926)))) (node (node (node (node (lf 1253521) (lf 136351925076026) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 999902481436082198) (lf 130304812884109) (lf 130304812884109)) (lf 131956429430928) (lf 16712114405)) (node (node (lf 12013723795) (lf 1022431474957811738) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 999902482107170848) (lf 1482805) (lf 1482805)) (lf 8389369947) (lf 3293449)) (node (node (lf 12684894349) (lf 118756651761676) (lf 12684894349) (lf 12684894349)) (node (lf 1116994424628641944) (lf 7674692312553558081592) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 66527500738633) (lf 3490139)) (node (node (lf 1035923583082487970) (lf 6789077440436839301140) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14161633475) (lf 14496268376) (lf 14161633475) (lf 14161633475)) (lf 7584211047) (lf 139649520484396))) (node (node (node (lf 13624270987) (lf 139652339056726) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 1044917583902113814) (lf 105015240155303) (lf 105015240155303)) (lf 12618104419007622332438) (lf 66527500640313)) (node (node (lf 118209782161559) (lf 15235317828) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702859493557) (lf 1044923081460252704) (lf 134702859493557) (lf 134702859493557)) (lf 53332555735073) (lf 3260709)) (node (node (lf 4228079631) (lf 5903651735997144842254) (lf 4228079631) (lf 4228079631)) (node (lf 105015911211163) (lf 855787289467928636) (lf 105015911211163) (lf 105015911211163)) (lf 136904835899561) (lf 3359083)) (node (node (lf 11879653543) (lf 7674674278363839266836) (lf 11879653543) (lf 11879653543)) (lf 126458200129735) (lf 62129856913457) (lf 138550143057966))) (node (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (node (lf 62125695688749) (lf 101165404979226) (lf 62125695688749) (lf 62125695688749)) (lf 12691792317210438467608) (lf 2089211)) (node (node (lf 5972959257) (lf 78074720927756) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 104464611000356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1876195) (lf 3309881)) (node (node (lf 8338730055520019054755) (lf 6936714440123032567822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091067) (lf 107764890763326) (lf 16980091067) (lf 16980091067)) (lf 1958125) (lf 3187075)) (node (node (lf 12550774955) (lf 7231817313704694988822) (lf 12550774955) (lf 12550774955)) (lf 15638012103) (lf 1085498367650955440) (lf 136351522422836))) (node (node (node (lf 11879456909) (lf 138553901154406) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026295952) (lf 738678305993293856) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1794139) (lf 14093884496544902529086)) (node (node (lf 12550627475) (lf 792710506405560332) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813337) (lf 127554489745446) (lf 31339772813337) (lf 31339772813337)) (lf 8707908163813707907236) (lf 3408207)) (node (node (lf 1026919682631049378) (lf 7969849201842958352398) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 105015911309487) (lf 13154091076) (lf 105015911309487) (lf 105015911309487)) (lf 925805) (lf 95669054717996)) (node (node (lf 59926403915789) (lf 6936714444521079078934) (lf 59926403915789) (lf 59926403915789)) (lf 5436399631) (lf 2007219) (lf 131953610063926))))) (node (node (node (node (node (lf 1335435) (lf 123157785346106) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 999895884366217238) (lf 97318390292621) (lf 97318390292621)) (lf 794705) (lf 1859763)) (node (node (lf 7674638256168252850316) (lf 1022399588314824718) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 7674638256163890004000) (lf 3959873587) (lf 3959873587)) (lf 1558312547387064346) (lf 140204511707358)) (node (node (lf 120409073868947) (lf 828739303424589836) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289750265880) (lf 107763951239216) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 131407277777095) (lf 3473751)) (node (node (lf 10847144907794660253730) (lf 882783598464761870) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1144019321196298414) (lf 122059078991942) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1024109) (lf 100067101294636))) (node (node (node (lf 1646761) (lf 1867876) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 999903580947726358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6107586579) (lf 1135043461982748852)) (node (node (lf 151734215417874) (lf 16845635616) (lf 151734215417874) (lf 151734215417874)) (node (lf 93091568025198314593337380) (lf 7674728328156437577760) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140202833862871) (lf 3195157)) (node (node (lf 103364831690892) (lf 6936642382528994508814) (lf 103364831690892) (lf 103364831690892)) (node (lf 94905178124558541550665754) (lf 7674728341350577111096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 108807751488355205353373736) (lf 3490145)) (node (node (lf 2751782949) (lf 84672327663636) (lf 2751782949) (lf 2751782949)) (node (lf 13423386818) (lf 15570108508) (lf 13423386818) (lf 13423386818)) (lf 909415) (lf 98967723868206))) (node (node (node (lf 1206988890464952330) (lf 136354072559706) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 105015105904807) (lf 6936696432321592819738) (lf 105015105904807) (lf 105015105904807)) (lf 122610110881943) (lf 136905641107641)) (node (node (lf 117659959230615) (lf 16846094424) (lf 117659959230615) (lf 117659959230615)) (node (lf 6936804533563976614036) (lf 6789149506826970382372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123710025179345) (lf 3457325)) (node (node (lf 1297089471455625232) (lf 693632414114856974) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227823600260169882) (lf 107764756545596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8855486620552901755048) (lf 3408241)) (node (node (lf 15637749925) (lf 104463537258516) (lf 15637749925) (lf 15637749925)) (lf 5973286983) (lf 132507192074449) (lf 8855473078959908634670))) (node (node (node (lf 2214731789) (lf 138554572243056) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 882790195534528538) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 123709622509721) (lf 14020088513050675347516)) (node (node (lf 14563877015) (lf 999881590043754508) (lf 14563877015) (lf 14563877015)) (node (lf 105015777091751) (lf 14899511332) (lf 105015777091751) (lf 105015777091751)) (lf 57731139018789) (lf 3506491)) (node (node (lf 10773348927599102173218) (lf 792711605917188110) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1564735) (lf 122058542121022) (lf 1564735) (lf 1564735)) (lf 1958115) (lf 3441021)) (node (node (lf 12550758563) (lf 6493974572352735019030) (lf 12550758563) (lf 12550758563)) (lf 15638077641) (lf 958515) (lf 138550545711156)))) (node (node (node (node (lf 1597603) (lf 136351925076026) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 7674674279463350894614) (lf 97318390243469) (lf 97318390243469)) (lf 7583965201) (lf 8389599349)) (node (node (lf 5570207763) (lf 16845488142) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 6936804522011184791584) (lf 12148170899) (lf 12148170899)) (lf 1126021967331868874) (lf 3416479)) (node (node (lf 10805797005) (lf 8560136003903971360780) (lf 10805797005) (lf 10805797005)) (node (lf 136901614297257) (lf 114361021104176) (lf 136901614297257) (lf 136901614297257)) (lf 1071984270166999206) (lf 3277145)) (node (node (lf 127005338443943) (lf 118756785979406) (lf 127005338443943) (lf 127005338443943)) (node (lf 1144019321196298414) (lf 118761215164496) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 16980517101) (lf 119858310889516))) (node (node (node (lf 1812045835) (lf 2064508) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 882787996511272982) (lf 26941189316623) (lf 26941189316623)) (lf 14698569923) (lf 8121147447)) (node (node (lf 12147957909) (lf 15235153968) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740197) (lf 7969885240535582031904) (lf 101716973740197) (lf 101716973740197)) (lf 1144037465621479638) (lf 3326229)) (node (node (lf 2214813711) (lf 6493929531958414721038) (lf 2214813711) (lf 2214813711)) (node (lf 105016045559987) (lf 936849883737489464) (lf 105016045559987) (lf 105016045559987)) (lf 132506789404873) (lf 3424613)) (node (node (lf 3288670245) (lf 6936696429023057936404) (lf 3288670245) (lf 3288670245)) (lf 1630279) (lf 16175194343) (lf 117659421818926))) (node (node (node (lf 94567664820362) (lf 131956428636256) (lf 94567664820362) (lf 94567664820362)) (node (lf 7010555477762724118670) (lf 720660608948895770) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 999917878962176198) (lf 136905573990584)) (node (node (lf 2214797335) (lf 2056414) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 7674674287159932289060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709958062288) (lf 3260721)) (node (node (lf 2617548835) (lf 6936696425724523053070) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860077) (lf 114361826410556) (lf 68723570860077) (lf 68723570860077)) (lf 909421) (lf 3359091)) (node (node (lf 8560118009301034123428) (lf 118757188632596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7047028805) (lf 132507057856689) (lf 9372080992216517935150))) (node (node (node (lf 5436088337) (lf 139654889193596) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 118757591285786) (lf 132503030849705) (lf 132503030849705)) (lf 136904298930329) (lf 139105000128748)) (node (node (lf 12416458905) (lf 7231844329804901122060) (lf 12416458905) (lf 12416458905)) (node (lf 105015642742935) (lf 101166210285606) (lf 105015642742935) (lf 105015642742935)) (lf 130307766132933) (lf 3350935)) (node (node (lf 125905692565667) (lf 828740402936217614) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228341807) (lf 7674737355146901635140) (lf 4228341807) (lf 4228341807)) (lf 1859787) (lf 3359103)) (node (node (lf 33538393350187) (lf 7231844335302459260950) (lf 33538393350187) (lf 33538393350187)) (lf 14698504331) (lf 811091) (lf 119858981978166)))) (node (node (node (node (lf 335897) (lf 119859250413626) (lf 335897) (lf 335897)) (node (lf 130304007577741) (lf 8560117995003019984918) (lf 130304007577741) (lf 130304007577741)) (lf 131956429430984) (lf 8389566517)) (node (node (lf 12013707411) (lf 138003608682518) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 8560118000500578123808) (lf 12550824099) (lf 12550824099)) (lf 9224371956382669815962) (lf 3211529)) (node (node (lf 12684845197) (lf 108861046964236) (lf 12684845197) (lf 12684845197)) (node (lf 833265998702641304) (lf 11811913776) (lf 833265998702641304) (lf 833265998702641304)) (lf 66527500755045) (lf 3391835)) (node (node (lf 127005875298467) (lf 14899331086) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161584323) (lf 14899871824) (lf 14161584323) (lf 14161584323)) (lf 16980484269) (lf 131952938975276))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 114359276273686) (lf 97318524510375) (lf 97318524510375)) (lf 48934106488855) (lf 7986798679)) (node (node (lf 5838921751) (lf 104460249169982) (lf 5838921751) (lf 5838921751)) (node (lf 99517816152213) (lf 972865486616985632) (lf 99517816152213) (lf 99517816152213)) (lf 1843297) (lf 3211553)) (node (node (lf 4228128783) (lf 675618015605342222) (lf 4228128783) (lf 4228128783)) (node (lf 103916399648923) (lf 12348784696) (lf 103916399648923) (lf 103916399648923)) (lf 132506789388489) (lf 3457383)) (node (node (lf 7046832169) (lf 747678908178284564) (lf 7046832169) (lf 7046832169)) (lf 117661167575234) (lf 16040911023) (lf 126455514972206))) (node (node (node (lf 9664848010) (lf 126459138850916) (lf 9664848010) (lf 9664848010)) (node (lf 8781505959783715618958) (lf 792718202986954778) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 999917328870719638) (lf 1007707)) (node (node (lf 3825410069) (lf 7674485122781442850828) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930775) (lf 999902482375606308) (lf 34638441930775) (lf 34638441930775)) (lf 123709555343520) (lf 3424567)) (node (node (lf 11476983971) (lf 720654011879129102) (lf 11476983971) (lf 11476983971)) (node (lf 12685107381) (lf 12617220156) (lf 12685107381) (lf 12685107381)) (lf 909355) (lf 3408249)) (node (node (lf 3959808043) (lf 5903651740395191353366) (lf 3959808043) (lf 3959808043)) (lf 13490512069) (lf 1085498367919587504) (lf 123157382692916))) (node (node (node (lf 11879456911) (lf 138553095848026) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 127553684439066) (lf 797232803100295312) (lf 797232803100295312)) (lf 1117012018962432152) (lf 1139548161054703804)) (node (node (lf 1269787) (lf 87970325725196) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 114360350015526) (lf 855785096552431766) (lf 855785096552431766)) (lf 128108474179749) (lf 3375437)) (node (node (lf 810742502202319010) (lf 846754801445732366) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 69823216672815) (lf 114362363281476) (lf 69823216672815) (lf 69823216672815)) (lf 9224444023323630321834) (lf 3473791)) (node (node (lf 26941055082509) (lf 999887088273063958) (lf 26941055082509) (lf 26941055082509)) (lf 6241787917) (lf 2056437) (lf 136351656640566)))) (node (node (node (node (lf 1384593) (lf 9372026955618059157562) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 103364159832086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1080987069898621072) (lf 16712114357)) (node (node (lf 14161207443) (lf 1044959918455324698) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 103364830920736) (lf 33538930286629) (lf 33538930286629)) (lf 8389402717) (lf 3195149)) (node (node (lf 12684796045) (lf 9395994636) (lf 12684796045) (lf 12684796045)) (node (lf 1116994424494424216) (lf 846777891189915704) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 66527500738601) (lf 3539291)) (node (node (lf 1035927981128999074) (lf 6936651393026784149524) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8338874188302428700867) (lf 14899937368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8523751535) (lf 117659287601196))) (node (node (node (lf 11476885643) (lf 123159932829786) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221927) (lf 10067083286) (lf 131403519221927) (lf 131403519221927)) (lf 122610110882003) (lf 13872496543863466164312)) (node (node (lf 118209782145171) (lf 16845930564) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 10738171936) (lf 101716973625493) (lf 101716973625493)) (lf 53332287299617) (lf 3309861)) (node (node (lf 4228046863) (lf 6936669404126758780942) (lf 4228046863) (lf 4228046863)) (node (lf 9224227824150620029098) (lf 999903583497863228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 136905372803273) (lf 3391851)) (node (node (lf 12416524455) (lf 101165002326036) (lf 12416524455) (lf 12416524455)) (lf 126458200121538) (lf 62129454063665) (lf 139649654702126))) (node (node (node (lf 1140973581) (lf 131956831289446) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672361) (lf 846761398515499034) (lf 62125695672361) (lf 62125695672361)) (lf 12691900403601495359512) (lf 2056411)) (node (node (lf 5973155865) (lf 81373255860236) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855638) (lf 114360215797796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892579) (lf 3359035)) (node (node (lf 1351717) (lf 90169483231246) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 108864402407486) (lf 12685058221) (lf 12685058221)) (lf 1941731) (lf 3219847)) (node (node (lf 11611234443) (lf 7674539171474529533974) (lf 11611234443) (lf 11611234443)) (lf 14027399365) (lf 1085497268139327664) (lf 138550545711156))) (node (node (node (lf 14026940557) (lf 139654083887216) (lf 14026940557) (lf 14026940557)) (node (lf 1080961228892078224) (lf 90170691190816) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 51133398278171) (lf 1720444884832141374)) (node (node (lf 14698111123) (lf 96766418878476) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136309) (lf 101166881374256) (lf 66524279136309) (lf 66524279136309)) (lf 9003074083391570215076) (lf 3440975)) (node (node (lf 1026919682631073957) (lf 855762000700489742) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 140200551866551) (lf 14899773508) (lf 140200551866551) (lf 140200551866551)) (lf 7584194605) (lf 8486285994806401679404)) (node (node (lf 90673421238059478307651620) (lf 6789149499130388987926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 183625824469062) (lf 2056419) (lf 138550679928886))))) (node (node (node (node (node (lf 1597579) (lf 125356808634426) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 96767089967126) (lf 95119232770189) (lf 95119232770189)) (lf 925777) (lf 1728691)) (node (node (lf 1204243) (lf 1022405085873045518) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 792721501521838112) (lf 12282405043) (lf 12282405043)) (lf 122610245066955) (lf 140204511707326)) (node (node (lf 120409073868939) (lf 101164465455116) (lf 120409073868939) (lf 120409073868939)) (node (lf 101717107974313) (lf 891809489417191472) (lf 101717107974313) (lf 101717107974313)) (lf 131407277777063) (lf 3490135)) (node (node (lf 96218610196643) (lf 107761669537806) (lf 96218610196643) (lf 96218610196643)) (node (lf 139650796044470) (lf 14899789894) (lf 139650796044470) (lf 139650796044470)) (lf 8389500973) (lf 102266124582956))) (node (node (node (lf 109962438312080) (lf 1884262) (lf 109962438312080) (lf 109962438312080)) (node (lf 8707709976289488437388) (lf 104463671476246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698602707) (lf 8523817079)) (node (node (lf 151736094490645) (lf 15235055652) (lf 151736094490645) (lf 151736094490645)) (node (lf 93091568025198314593337364) (lf 882793494069411872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 140202699612375) (lf 3227925)) (node (node (lf 103364428988556) (lf 81373390077966) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178124558541550600218) (lf 882806688208945208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132506789404901) (lf 3514795)) (node (node (lf 3288670247) (lf 6051252713483388846100) (lf 3288670247) (lf 3288670247)) (node (lf 125357748953282) (lf 15571075176) (lf 125357748953282) (lf 125357748953282)) (lf 1040495) (lf 100067235512366))) (node (node (node (lf 9731940491) (lf 138553095848026) (lf 9731940491) (lf 9731940491)) (node (lf 105015105904783) (lf 7010483408616565243930) (lf 105015105904783) (lf 105015105904783)) (lf 122609976631495) (lf 136904835801273)) (node (node (lf 117659959222418) (lf 1859676) (lf 117659959222418) (lf 117659959222418)) (node (lf 9002857885867424759972) (lf 8560036937906308562980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123710025179297) (lf 3457327)) (node (node (lf 15100813465) (lf 999883789201260558) (lf 15100813465) (lf 15100813465)) (node (lf 1548349) (lf 108864268189756) (lf 1548349) (lf 1548349)) (lf 9150634525732254580904) (lf 3441009)) (node (node (lf 12416589993) (lf 107762072190996) (lf 12416589993) (lf 12416589993)) (lf 7047028807) (lf 132507192074417) (lf 9150620984139798331438))) (node (node (node (lf 3288473613) (lf 139654083887216) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 107762474844186) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 136903762043081) (lf 14020088513050675216444)) (node (node (lf 10805780629) (lf 82472767504396) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091735) (lf 792724800056721446) (lf 105015777091735) (lf 105015777091735)) (lf 107598678076773038304280644) (lf 3522875)) (node (node (lf 99517145063587) (lf 999895883829346318) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638576148527) (lf 12751437886) (lf 34638576148527) (lf 34638576148527)) (lf 2056431) (lf 3473789)) (node (node (lf 12550758539) (lf 6789122477532624715798) (lf 12550758539) (lf 12550758539)) (lf 15638143177) (lf 974947) (lf 102266795671606)))) (node (node (node (node (lf 106663500726410) (lf 138550948364346) (lf 106663500726410) (lf 106663500726410)) (node (lf 130304007577765) (lf 7969822184643240591382) (lf 130304007577765) (lf 130304007577765)) (lf 62128917192777) (lf 8121131109)) (node (node (lf 1812127763) (lf 15234924564) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 7969822190140798730272) (lf 12550856883) (lf 12550856883)) (lf 1126021967331868826) (lf 3514795)) (node (node (lf 12684894363) (lf 103363488743436) (lf 12684894363) (lf 12684894363)) (node (lf 136901614297241) (lf 972874282710007856) (lf 136901614297241) (lf 136901614297241)) (lf 1071983720075411622) (lf 3293529)) (node (node (lf 127005875314855) (lf 122055320895502) (lf 127005875314855) (lf 127005875314855)) (node (lf 4765294659) (lf 122059750080592) (lf 4765294659) (lf 4765294659)) (lf 16175177901) (lf 123156845821996))) (node (node (node (lf 9597722763) (lf 2080894) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 107762206408726) (lf 34637904994319) (lf 34637904994319)) (lf 14698569875) (lf 8523800679)) (node (node (lf 98966248267922) (lf 16845766704) (lf 98966248267922) (lf 98966248267922)) (node (lf 101716973740181) (lf 7969930276531855818784) (lf 101716973740181) (lf 101716973740181)) (lf 139653010940122) (lf 3162391)) (node (node (lf 4228128795) (lf 6936651389728249266190) (lf 4228128795) (lf 4228128795)) (node (lf 105016045559979) (lf 114361557975096) (lf 105016045559979) (lf 105016045559979)) (lf 132506789404841) (lf 3457381)) (node (node (lf 3825541157) (lf 7969714097152671875092) (lf 3825541157) (lf 3825541157)) (lf 6912925767) (lf 17114734831) (lf 119858445107246))) (node (node (node (lf 385039) (lf 136354475212896) (lf 385039) (lf 385039)) (node (lf 8781505959783715651750) (lf 999887088541499418) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 999917878962176150) (lf 136904768684216)) (node (node (lf 3825410071) (lf 15571116136) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 101166076067876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1013431976446263456) (lf 3309873)) (node (node (lf 11208532131) (lf 7010483402019495477262) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 972880879779774524) (lf 68723570810925) (lf 68723570810925)) (lf 893027) (lf 3424627)) (node (node (lf 1400875) (lf 9932865556) (lf 1400875) (lf 1400875)) (lf 5973352521) (lf 132507057660081) (lf 102266661453876))) (node (node (node (lf 5436219409) (lf 138552827412566) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849681) (lf 122056126201882) (lf 132503030849681) (lf 132503030849681)) (lf 1117015867454570696) (lf 1139548161054703804)) (node (node (lf 14563942553) (lf 7674566187574735667212) (lf 14563942553) (lf 14563942553)) (node (lf 855785096552530086) (lf 103365233573926) (lf 855785096552530086) (lf 855785096552530086)) (lf 130307766132901) (lf 3547567)) (node (node (lf 125906229436579) (lf 999900281875922958) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705583) (lf 891820484533469252) (lf 69823216705583) (lf 69823216705583)) (lf 1859755) (lf 3383707)) (node (node (lf 26941055131661) (lf 7674566193072293806102) (lf 26941055131661) (lf 26941055131661)) (lf 119860392116362) (lf 811059) (lf 123157516910646)))) (node (node (node (node (lf 598057) (lf 123157785346106) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 101165136543766) (lf 103915460010125) (lf 103915460010125)) (lf 123159329702032) (lf 7852564533)) (node (node (lf 14161191059) (lf 15234940950) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 101165807632416) (lf 12550824083) (lf 12550824083)) (lf 6510321755) (lf 3227913)) (node (node (lf 10805747853) (lf 114358605185036) (lf 10805747853) (lf 10805747853)) (node (lf 1116994424628740264) (lf 14899609648) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 66528037642343) (lf 3440987)) (node (node (lf 127005875364007) (lf 127552879132686) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624729795) (lf 127557308317776) (lf 13624729795) (lf 13624729795)) (lf 1135039063399366828) (lf 136350985551916))) (node (node (node (lf 10403045515) (lf 136353804124246) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155307) (lf 118757322850326) (lf 105015240155307) (lf 105015240155307)) (lf 12618104419557713788998) (lf 7986667575)) (node (node (lf 10256777044238889312274) (lf 138003609010238) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 103916265447589) (lf 118757993938976) (lf 103916265447589) (lf 103916265447589)) (lf 53332555800657) (lf 3244321)) (node (node (lf 1812127759) (lf 999881590177972238) (lf 1812127759) (lf 1812127759)) (node (lf 103916399583387) (lf 14899675192) (lf 103916399583387) (lf 103916399583387)) (lf 132506789388457) (lf 3506535)) (node (node (lf 7046897705) (lf 792714904452071444) (lf 7046897705) (lf 7046897705)) (lf 126457260597442) (lf 17114718383) (lf 131953073193006))) (node (node (node (lf 11678122127) (lf 131956697071716) (lf 11678122127) (lf 11678122127)) (node (lf 8781505959233624260750) (lf 96767358402586) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1777753) (lf 1007675)) (node (node (lf 5972893717) (lf 639588119074684940) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 103365099356196) (lf 31339772698647) (lf 31339772698647)) (lf 827491) (lf 3227961)) (node (node (lf 12013854883) (lf 999887087736193038) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021045) (lf 14899707964) (lf 139100906021045) (lf 139100906021045)) (lf 811051) (lf 3424633)) (node (node (lf 11745468587) (lf 6936669408524805292054) (lf 11745468587) (lf 11745468587)) (lf 14027399367) (lf 8892402629997261095088) (lf 125356405981236))) (node (node (node (lf 14026940559) (lf 138553498501216) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026328744) (lf 6789140497428692369440) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 9150593986187843141784) (lf 2089087)) (node (node (lf 6107389979) (lf 90169349013516) (lf 6107389979) (lf 6107389979)) (node (lf 855784546461073558) (lf 122056931508262) (lf 855784546461073558) (lf 855784546461073558)) (lf 9003074085041039229124) (lf 3457357)) (node (node (lf 1026915284316102818) (lf 999902480899211278) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8523341879) (lf 972885277826285636) (lf 8523341879) (lf 8523341879)) (lf 7584194661) (lf 3506559)) (node (node (lf 33538393350157) (lf 87970996813846) (lf 33538393350157) (lf 33538393350157)) (lf 6241689613) (lf 2007267) (lf 138550679928886)))) (node (node (node (node (lf 1646737) (lf 1753174) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 7674701301061115166742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1080987069898621072) (lf 16980549861)) (node (node (lf 12013756563) (lf 15234973722) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 855771896305139744) (lf 33538930286613) (lf 33538930286613)) (lf 1567320846489067610) (lf 3244301)) (node (node (lf 846764701211852940) (lf 14899314700) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1531963) (lf 103366441533496) (lf 1531963) (lf 1531963)) (lf 66528037642313) (lf 3195229)) (node (node (lf 1035927981531660455) (lf 7969669061156398088212) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1613893) (lf 127557845188696) (lf 1613893) (lf 1613893)) (lf 925807) (lf 126455380754476))) (node (node (node (lf 13624369291) (lf 125358956118106) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 1044957169407819798) (lf 105015240155279) (lf 105015240155279)) (lf 119311441748167) (lf 13872496543863466164280)) (node (node (lf 100065759912082) (lf 16845946950) (lf 100065759912082) (lf 100065759912082)) (node (lf 134702591025317) (lf 1044957170078908448) (lf 134702591025317) (lf 134702591025317)) (lf 1585320401323098192) (lf 3162407)) (node (node (lf 1288063580033433614) (lf 7010456380421731205134) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 9224227824150620029082) (lf 104466221613116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136905372803241) (lf 3457387)) (node (node (lf 15637749927) (lf 7674692292762348781588) (lf 15637749927) (lf 15637749927)) (lf 1646665) (lf 13577312605488510992464) (lf 8486529190285791756334))) (node (node (node (lf 2214731791) (lf 136354877866086) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672337) (lf 103364428267546) (lf 62125695672337) (lf 62125695672337)) (lf 12691900407449987383320) (lf 2056379)) (node (node (lf 10268893333) (lf 6789077436038792790028) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091763) (lf 118758262374436) (lf 105015777091763) (lf 105015777091763)) (lf 1859779) (lf 3391803)) (node (node (lf 55528894341157) (lf 6789149494732342476814) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091061) (lf 999913479236878398) (lf 16980091061) (lf 16980091061)) (lf 2056429) (lf 3375485)) (node (node (lf 11745452195) (lf 693636812161368086) (lf 11745452195) (lf 11745452195)) (lf 14564270277) (lf 974965) (lf 117659824472116))) (node (node (node (lf 11879587985) (lf 138555109113976) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 6789149504627947126816) (lf 1466419) (lf 1466419)) (lf 1558312547454246994) (lf 1720444884832075838)) (node (node (lf 12550627467) (lf 6936804511016068513804) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136297) (lf 103365904662576) (lf 66524279136297) (lf 66524279136297)) (lf 1892455) (lf 3457359)) (node (node (lf 1368103) (lf 999903580410855438) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 114362497499206) (lf 140200551866543) (lf 140200551866543)) (lf 8389501029) (lf 9297942734051098345516)) (node (node (lf 90673421238057828838834188) (lf 7674593214670058078230) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 183625824469006) (lf 2056403) (lf 9150566945342316298294))))))
set_option maxRecDepth 524288 in
private def p24699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9c0d688bd07961a6634c80189157196c32f819f070a22ac45c82d904561e9a659ccb3197302945fac7090d4b1d743524883994617f403e88828d3b1a745fa826699670f2c22f488389c632cc4414cb78032011464f86948e171c2c3a98cb58d6e0512659c3ab117a0fdc464487390e6104c466865d0cb612ba658c499104521ce29f8caf0cba196c013846910e521de43a849710ed1b5e07280be8d97099418286d70d9532be2368cad8826009a36ac7590da932ae30b874f8eb21d3c2f94ca98ea61c2a653c65b0ae2159c32f8387049d329613780268e0b18d421b87050a01327e3ae869c98f703bc5f4c07f004d180665185670bea17542e9864b193e31ea2fecca30ace17d430085fd0a6617542e98c7b0c9517f6651856717d217f40e3853f0ba9328e2b385f50a7a174c1f186488bfb18042fe8ca510b6197c459802704e6328a652c6010bfa15c42b3865f0bb2216c459802700fa088c651c807069a1e42650c081004d2fa630085fd0bea192c29f853d11662fa432f880697d3216c2b8834d0f22009c13988b18096088a300c5fd0c02197c2fa8c9f0a6622cc5f4864d116203ac1648891053e1f5a5f4c53310b614cc5f44c9f8bea1924078864a97d32fa41a5880690e712a446645fd8bfa21cc42d46998d3202943a086a8993b117c60cc01918321c32439c65d1192126c4394c9b84e6009a64ac65b0cbe0e1a2fec5fd0ace197c2fa8533192a175427c820b06c5326603b8026992f03c40134c958bfa1874299864b056e13e2649c26b192316c41294c85864e32142424c8f884e32361cc83b49917026407180c0991302040a5802308390d061ac8340988b196c2db8c44990f195414280f7178e1204642c6e70dde1c72641c65b0b661a1a625c65706d6312a640c07f02951c0e3ac870298ff1c9c3804c7d81e231ee0e38c798106009a63bc6ef0dcd1cd63a58734984b195c1b58c2498eb195c1428369064519ee329867b0bd60c8a639cbd30ebd31c62e08259049d120e32b80f7090531be012827c8edf30e42ba46f98ede1be2281c4d90a0531b631785a30cf131ae0cb825098d301d402a46038ada180c2494c67875e1402632c54318c7071c18e4c6187c2009a62fc5110ba52ece32f8bb106862ecc14a829718792f4632f86710ce617ec5e846b18eb61ac262ecc1900312ec632f857303ca079c5d84c5b8d6e1b5e3a986d68e1f1c3c36dc7210db531662ce87128e7f167433c45598e7e156262bc5af0d09315633885f909191d8632f81030922123c2b9860706891a363468760986719542c28c328d231a443af866498a707842ba47138caa1c9462787130cf21a442ef875f0cc531463b78712989f1954241467f8ca619fa626c5a70cfd312e319867c8e4b19443b8868d0e2a120a347c68f0e49312604c80c688e716745ed446f88de008c2394279839209d213bc279003a09da623c6530c5e168c33d4c4586fe1a1a621c3810d0d1cee348873b0ab11c6e38d8bb517b53106347871a8ceb197c33a4bcb8b0a126c329841b0cc61db63af86910e261db45e5441b8b4e194c2ef85e30cf2106c23f4c3f8ec61c5261ec3ed07d6003a20dc41b0e2930ee01f839b0142003a614cc290ee530e626f84e1001d30de31886788def1d2c37b4c35976e1d0a33ac35b0ce930ce3b8868d0e2a1db4348875f0936198c2f1847e9863194c33d4c2f89b6187c2c884f88343055c14781a0985b136c2c98bfe983f307c3b64c2b809e25a2614c7590e65140e1d785028e0b1cd43a58704984f01ec13d4c25850a0c8a611c40907fd19e632986788deb11fc1fc87130ede1bd2610c713183f1dbc3af46c78d8e1d2c3ba4c1d80b2015c001801b0181306e04880ae8db30c1400c86d918331d0434c4c178526182404e82f08a0f0e441db423d8a0e08f40cd4c158372053c0bc42cf85ce0c52162c2c50bf60b3a609c1bb04760662608c427091d025604b80950c11303e144833c981b0a1c1784aaf87ae1062556c43d0c112aae5558aad07862aba555c3c5079e2aaa605c0e9004d30260a78176980f075c0ec819a980b2ffc2ba865d0211300e0dd81b9043d30061cb83b497ff197c0ed857497fb06f40134bfb870616dc1c34bf9822204544d64bf7891615d25fac75d0d91111e223860897e70f6c0134bf1958616f45594bef8cb618225f6c10b021e0b325f5c11702360b325f2c1b917c92fa618985330fad2f9e076814a97cb053c0ce4be384762f860dd819e8bcb19445ef8483064a1c4c2f286910ebe19aa5efc6510dca1a3c38d848297bb19642c8861f0cdd2f6e329863306ee1a025ecc3e5004d1d365ec866b0ebe1a4436e874d0646155c2f94bd98a9e15442f9832317af1d3c3ac86e097ab006c2384bd38ede1b7220dc68d0ee1105620a801f08352ebe5d78494977f135c30b8583177d2f462b1833c979f0a241664bcd89b613da5e5c6530b4e19e42f4847e97930f7c3244bc781ee0caa5e2c6150b0e0d3c3324bc38ee21b7e3b186de97830a0c1914bbf82be13aa5dec405097d0d060ed83408e7b0a3c1c543198ab21dc43b1873c862f0c640108316977718342c286649773195407b8326976f1dbc3b64bb58d1e1dda5d9c4930c0e0d0a5d8c493175f10b45d6c42f001d2eae26e85b5032e143a5d4c3970779150e00d802104f915062a080250a85) (q (ReplayFast.packedGroup 6 0xcc41c344c3826a130a6a4c2890c11351e1a181e1071535163b8868d0cc5350e2bf86130cc5350601c80589a7f076c6074d3d82d6087a69dc395074934e62d98684875b14441d6850a9a6f307c3324d3582a605d2383c391076912fe24e8cf9080a12fc3b445f38e0e17ca699c5b307b20f9c2854d318b66143c28581bf0a9534be0a484d49a5b04ac5134d2b837e0662694c7690cc5349e07483149a4b30fc23f461f8c92187418a45398b22187c33644f78a7213da691c2f9058d348601b80529a3f026468ec0e3017d346e0e5854498ff183c28a863e8e6f076c1a1473186aa0d0a21dc1c70629100621187310e6e30fc63f8707090a100409b843a9a33094c12a81df0339345e0f0833c9a1334246274d1586e21b9c38a4d13806e0162688cac3156e18ec54b4d0f80321b3c1324d0d82e60b1a685ca27086a2d8a684cc210cd5341e1ad83829a0b18741644d03806e31a2680c03700a933fe2b0866c99fb16dc3424cfb892e11fa67cc49d19ef16143314caf8b0a126c6578c210cc533d603b8056998304b426144bf8d1e12fa657c423093611fa643c5690d0932164ac81331271319e0e0817c98ab18643254c43839215125fcc00b017d2f1e04c80be8857114c226842b017d2f06250842709191c0e2ca82768dfb075419544378dfa1c0c21b4bb980ea015a5d7c1d10ab1220e1c883b88ec7185c660475d8cae321237ac6550de91d36328874c8eb7074c5dc470589b21c123acc411195d1d5e1b48c868ea719745d7423386e608ca27bc4db09ed1d4631a8c668e97197462a47498cae2f1a37fc65b0dfd1d0632d8c428e73195c5e0472d838e220a167c0e3059d1cae0868bf8864f195c19344e789ae139a280c4d90a0119f6329867c8e4f1d8c39546f18e821bc235dc7410d751a863a086a08d9b1d0436646a78ea61a9a383c7270e0d1ace39386b28ab31d2c2ac47218e961d2238fc7590ead1b4e3ac86d28de71d6439646ed8dda1bca388c6ed0e211bbe39087388d9f1c8436746c18e421b0235ec7210d791ba63ae871e8d7f1d74374469b8eb61afa2f9c7510be5006634d80188d2b1a5400c46938d260062373c6e70dde33ce3bc8c308e2b0dc407b83250be2194c19385eb0aaa30c43b887630e2a1212626c65318990c8e32b83228657195c19543258cae0c92194c6570651198e32886628cd7194433546698ca219a25ddc6511775121632a848488ff195423f44818caa1202274c4d709d113ae26b84ea917b196c45e48b789ba22da2fec6590bf90d0632f83409927075c6494c578cb6315a11ec1bb047933c62d38c36982319746084c0f8cbe303a604c1b918111a2632d86888d0f196c34346858cb61a12345c65b0d15124632e8490891f197424743458cbe0d1224ac65d0929123632e848c8927197424946718cb219c20adc4e102b50e7626f839c8a1f137428744f989b613e2286c4dd0a19142e26e850a867b197c19e433f8cbe0cfa1a1c65f06852f163288bc489f7136c27d44fd89b613f2339c6590ce519be32c866e8cdb196433648958b162252301c65d0c052ee61a680f717be2ee2677c1f703e623da540c0b5106900ee0298039007615d2529ca53150204b44b04af595f616f457a4ced932e04b453a4ceb90ca1eec12d879899d315bc0f381e50c12339e214842b001d339654e8b4d097a2d42659c0d71965338e005800307dd33861cd83ef000610c25dac12902461c06018804c8d03194c2d383ff0d022ed43804cdf80ee336a66ec397076d336e01d8054994713740cb8ca28d8f186c26d84f90c96070c66242338b52013c5ed86c70465336630d85330c91335e19d857499ab160c0af81fc974310141ff4af3930208b45794a49861e2922570cba115c213945bc4cd3861e02ec17944f78c362f2427b4a7b954e139453d4cd183b60d640868222999f0e5c1f58cc90965333626a889188d62242665c0e501c61932664c46908a1331e2fd8cc58c92192c078831494930c3401349ed8a7e0c34325495192a227b409b8a48949b29344f9813712a91a4632886909987057c56d46d981aa1b62660c4d70e521b4427482a50a220be43254cbf8c2615fc332c6510cc932f626e8ca28d8b1d2c3624cbb95ae270c1508b1e8ccf19443334bc183aa2f02653c3310241328e29588b697d3080c2ba4bd78a5616b42ea46ff86fa22f236ec74b0dfd1a4634886dc887f10fc30446c38e5a1d6436148c58ad61762461cbd70be522f62d78686916f16b428648a988c6192244ac4db11291cce39987590df9225630d853309ed1cbe3a5872e90e7196c32f823f07111a5e1bb87e68c0312cc26945ff8ea61a5c00c45fd8bea328c300853f0ace17f42ec88a90a56229445b864d0bfe0eec4398075004e038c18788948bff230c2ff88bd10e6114403a88bf81c6009a45ec507117a0fc446448b7916e11a4013807510e6110c46648b78cba196c1dd887300ea009c466846d095122ae11d819a915331ec441864c8d5f1d6c35748958cba196c32f84b3070e225409988b6912311b401347358e6a1c62441c0ed17d121ce46188bf07f622322fec5fd0c02328c44188728f9f1f3c3c3834b0f011f3e1a6834f0f9d21ce2fa88730c9a1744295853f09c622bc46280271816032418980ed01c60c3c44888a51132022403588ab194e067460a800d1152) (ReplayFast.packedGroup 6 0xf846eb4e5b8372396a73dc58f1cf53a8e0728da69d4301e40134e9f8c1a199243bc3950751090e1218877093a21c2121ccb110ed08e611c82430ae93a7603e803500993a6e00d8023082d3a6601080230a1215226edc3e11bb53a5e2798c149d2b039422280c09d2700340bc4e9181162fd606b80a517ea116a04ec449013a0302747c0990dad2f5600f8bd482cb06940a681649d1b072c0e184f88e0f0f543834bd981062f62745c3cb18b93a2634b881106d21fe234bc3710d2d35362ca85f71a99028e14f80d501453a1e28b88549d0b01c4742402d805a01126e0c3171b820c6a736c2bd1cd93a1601780529cf30f6473c4e83811632ca740c5590dc60ca273fc01d00360c7261ac023004a0c7243cc5771869217e43c851310bd39b626d84e11cd91b465e986d09cfb0f9c2a34e7b84e61762377c4db09be0e9a00cc6ef003139e626e84df08860ee273bc3dd074d39d613881cb0ba939ce0788027038e070c1104e7183360bca737c53d0ba539b60e181789cd7185c27282a49cd309ac2ea4e6783960c52732c71d18ee0c92731c10101fa003a6b4c59d0c4e30c260cc6231ad11c3e60c845a860b0c14387845c9cc3156c2b182529cbf0e441d346f18de21c3272ece0d017d306e06f8c1a9cb7053c0ba4e59852a079419e4d2b8a1e34ac2854e5789fa07145e644e78c1e139a72ac5cf0b9215d2729c423090939463198c309c9f070c0be4e4d801205e26c7c5ad0a56174a3a8c58d06ae363a2eecd370cf1176e2ee855b0bb5136626c87509c9703840604bb197620d12610c663184211fa660c4090b3e15e424c86630ece1d7c3b486dd18a21a3c1ff8cc1189d3926253868a9c8f0f5c1dd4e4581c60312721c7670e4216fa720c427089932d62448bb28bff17fc65a4e3f8b26088a31ec5190c79327e2508c108eab1d5427446c9838209d2130c06704c2011464f86c8864730c42aa83229c7b1c7c3a34e3b851e0cf271cc5270b5a174a71bc6f309d12f261d583e1179138d625186849c6707140be4e3187c20eaa678c3af19e21dd4717c6dd07f91c161d787049c5b196c715c2870c1138a620585be9c4f074c19142598a2209642e04e25829e066261ac59d0c4e146461a8c309c4707142a24d238eea1dcc397871f09d218fc0ae8d228e4f1c9c3a24e218a3213a43aa863e89cf146427347558e4e1d5270fc0ef1c3b02040a54e1b851a02ac1644c0d8616303270cc615069619926b4c5931ad135d632f8d74986b30d42df4e179c26039406086d708820bac7084e158a7e009a709c09b013a38463208608830708c40c14e0f8186383604e809b0c11382e28785449c130a540f283428db70c0c36d86aa8a0b14141db40158b9617142ba4011802e0054008870b8e16116a703c2bd015d380e32383e70a8e380c27e4e0587c2379a701c6471bea38062c585468d9f188c27e426380321b3c1314dff8a92008423b461f87ca0f8c01280230c3e0c6a20fc083083d37f600d84769b6700846d94dfb84f6071c0e4864e8f430f6c1dd479d8f4211643ce46ed8dda1ab26fcc0ef08ed37de2de8ba69beb191c2a44df3838208926f8c3c70bfd37be012827a9bdb16d40cb850c9bd715842b9821e9bd30eac23884750a7622426f3c4ed074d371e0388dc69bcb027c3044de380160ed26f0c0890149377e0a981789bbb13cc0bc4ddb89ea152a6ecc2e30c11375e27a83a69bab112c1da44f189e20e9a6e9c02f00e2015233dc5590dc61dd433d4dd18bce17bc6e7cc3117860c8a6e6c1db0e6e0d641448295044608940e081789ac712646b14dcb80fe2f9a6e4c7cf0fba1e641a4880e9b8f00bc0264dc5884e113a406c797069a20325c7c499171d17ae2f583229b8703a415c831c9b8303a4166487380ea08fc439803a9b7f0b9c062452580321bbc292488387aa220a0b0c14d02c108ce0c082329b37197c6cd4db1851e36c26dec19d04a136ee07080c49b7301cc02b494f826e253a6dbc28f05e135e60f08d789b6b18343334da1851e0df46d08da28d431a843544db3803609ea6d8c37b03c20d126d7c6270cf936b630c86489b57065c17b4da98b0a19a26d3c099018134161858d049b4b076c1ac833c9b470df43434da18ad60d126cfc371101536762ca866e9b370a3c3044d898c3a36226ccc6271ae1365e1f3854a9b2b057c30b84e89b230de46c84d9386961ce26c8c5a90cfd34161438d049b1f188433747418b6e1d026c6c6190c99362e148819a8e930db40ea87489b130c2c3264d87850e0c2c1634d8583ae088a6c1c6230c11360607b83289aff057c1524d7d82e60b326bdc3550512351c6bb4d7986aa303a6bbc3551ac935d61448ce9181d35ce0e0827a866b0cd43044d0d8c4634326b8c663183e19f26b7cce9068535b63118bcc9acf18542c38d669ad7161c33147578b4e2f6a38dc0df017d120607b87570902155438d4d6982e613e26b3c34f0cd53596144833e9ac71c9433e4baf8b562eba63ac1d3069a31d22f9cc21090510e62f984389ac315cc1114d5f809e16ac1ff476f81ca0312083c5b70d0d0416083810506761dba6aec103070d356e0778479003e052a6accc21189d355e076831a9aab006c20f4d5385120b2239bc3590e6d2e8607080be8987169c626840509862e826a8c1730b2613f26a7c103176535361b0866e9a97))) (q (q (ReplayFast.packedGroup 6 0xf9c7d24fd586fe345a7e9c287015a0c241644fd18b66142a7bfc3df075513e67bf84f89f9f03a40574fcd820607843984fcb82060d540924fc98b620e2a7e3c61d051233a43984fc59e0e182212cc4631b89064e0c982588e630a243984fc38bf2124a7e0c137131d3efe2d585589f7b188c6a44fbb82063d327dcc3591a9d3ede0a7819a9f6b0d546a74fb38b2613ea7d8c103193d3ebe0818f889ebf0a447af4fad83c6077c0074d878c3a361a7d5c48902493ea621386089f4f12847204b8b8526003a48cc19705dd240e5c583f31231240648183f112013e96010854a9f47101c2df47278e4e16fa7d0cdc702413d3e1458f4e9f3f16cc2864f9d812602ba7cdc6570e2e1c743a78c770aae0caa26cc3df074910061d7840109b13d3e0ec8f4e9f333db408446cf8212024c09443818b6e0e0434544f98d9e3e4c27c4d839aa230646c18f97872a3e4a7cacd5118323e4e1f083a49f23002c0844d7d9bca0422596c6231af9241659683f312093e3e010801b04e93e3603d804c9ddb04441124a93838e09d250dc16b0449284e04c8eec92ef286c098897692df2a4c4b78a129a7f0d4c69f4f8b803a006c18d4f89891e12443038573068538862bb8e209f0f3bb405f80ad05910e4e1c983a89f0b071c18d4f8387be0e9a7c0c12900f62ed254cc975153204c450c4f7f82de003a77cc37b1df13df61c983a49a8f351c19f4f7b82562a1a7bcc0eb015d3dde1d9800e9eeb06f40cd4d2b9a5615a41ce4f73810609f27b8c39b08613dbe1278c6904ad3db600384309ed730dc2118d259a4a1dc27b4c58f0bb13d9e56d81f9122134f60ec8d3c9ecb0a1c0b58f5e84b316d412782590a193d8e0f08c0e8073344c02c803906853d862528cfc9eb716c4135858f0baa087c288815d1eb53d7e0ef819102b53d766f68bab07b6323c60084929eb715fc30984e89e933d640ec828b02d6056c1c0823b030e37ac7a4848d0bf237027accf531cc6123c248842f1eaf0fb40074f55832a056a7a9c42d07d612326acc49b1ab2350a7a8cdc1058d3c5e00683991e2d3d3e0b5815a9e9b0a2439b44e78aee1464397872109ce0fc42df4f499e92181c2464f4b858a37ac10e811109253d26248848d0bf210b4163816b1cc53d1e2c781db043d3d16704873702ed3a0632b8e809e87368c2b58e5098e316d46f681970a2231c2601c1db0b1e300a7a0c1db1c753cfe0eb858f0ae93cf607b867f0cfa15542f4875c9c332eac76a8dec9a13126c684474b8ce615843a54d379a6e30c2656c4111959364e70c8c731b25389e14183491c4d3a1e28c8e869e730bf4316863e9e4f0a3c793430581ba0c1270ac53d1c2937a61ef8de89adf197c6b741058cbe0412667c39b199d35162bc8d449973035c65c42af81d20aba674c65f19d13ace3198f388de30f143784e038cbe3aca678c5a719e137fe0e58e029ba30f9c6ff45538aa6374278bc5b31a5539d61e98f169b07136c6c14df58b1e39d263fc1cb1be918a63148c7e9e5701ec7954179838a05e26f3c3e51bcd37760e28ddc9d6b03bc75a4ebb81be3aea752c4c51d49376e0e28dda9dbf06fc76f4f3b8996387a0b0c1a502c1139e2bb84e69c0f03a4703450587b6141226cc5a509b138e62c58e389bab0f5c6ea44f187c213c26dfc0e31b7d22ae0dd88aa9c4b06e47124e5f87aa397a6a8c6231aa117f61eb8cdc8abf157c2fe450787aa141a79cc36b0dce30924b7c13112dd39461be8e3a9a8b35147284f07851a3c1a6c2c26b1b093cde1b086728ed731dc3b586669e6b15342a88dce9e670f9c23c4f31821604440424f2f838e325a796c3a7000e0132795c1c1041a09f2378c0d1071e10d41d086f108b93ca61f184749e4f0dec39b82749adb05d46b681769e4b009400f82750b6209f2791c61b09f13c860078195017d3c7e03b8d009e3b071c6d9831a82f313d40bc4f1b8116035c0524f198b1e175a78bc0dd0c76117a78ac0751a413c4e2dc84189e2334c42a04dd7801a375a787c55b0ad6087a786c6cd0d713c2e03e804c97b307245ec4f09807e00f42ba4f078516003a782c077082d32860708ca09a93197c6a44c3981fe03ec61c4f03847201d401d4f018bf219326fec3d7076d095600f8dfc849b09542b5824c9dff1de433f4efd8922124c21384b09deb038477a80c1085e123277dc16d02b53be61478d169def01cc6804ef581c23bce04e8da709253bc621384a7091937860658de09ddf112c0604eed81c60b9c05f4de581423792775c021003a052a774c2070ae93b9e1e48c5c9dcb0f640134ee38b721052770c07700a9089e1f38ee0843b08742b182269dc303bc7504cb99972117276fc50903393b761eb83b49db703c418d4eb781e23ada76cc0f10c8e3b5e1f384749dab0f6c1da4d83850e360a769c39107aa0e92768c3df08e13b3e0e580269d9b03bc039814a9d9701e40a54ec9837a0c52763c07300a93b16299858b0ba93b0e70680c085d70bac3044ec181ca030275fc3d907693af635a81449d7702440604eb985be182275bc1cb06393ad61f184cb08ed3ace30e828915590afe15f82ad0c113ac600d801f08f13abe00d801d05be0aac18a4ead9c1a3a52755c081082d3aa61c983a68583072c2a342af815e0abc1608608806b00cc01a85749d4f11147514ea587c6039422284709baf) (ReplayFast.packedGroup 6 0x151c2ed48c38eea364233dc6530b4e19ea142c653050a230c61250898a822e9a843c4d7069a0a9c3b38cbea10b18cc0b150838b3a19fa21cc657050a02d431b8438880318d420050819bde41fe0418418a0fb187441547dd8a261f7248cc62310490aee15d8918a0f70f6c0e2854a923317ec48c50798b9a15d283bc5fb0bf20d5408183430ae6125283ac5af1c693cde2fc84a31e6e38d220fc3e3083d3a1e7c78c8090bf3a1c42f50739052209428c882aa0e3008c01085450c9d148e30d8522a0df14cc2ed45238b5e31f200cc0190a4535f609a89909ac70f641dc4c7d8b1614cc7628cd909ee174c63e864a9163163c4584d299e1235f2392c07f04f91a863508de08a9b1c946278d630cfe31042ef854d1a5141b60fb891ca0d7000c0605069806e0422767c3e51d9d419e4ca813114813dae2d38f6aa0cb163482f506382b20a62331c5e30cc541860dd8155046a066282fc6190cd9417614b8344a0b701ec13e4ff39fe611fa82cc38b1b49415e07a87309fe731047f95055884611fa829c0890d3130be6178e5b0a191c561b887149beb09c46fa501f89b6407a629c65f18a5175e2c585d6a0a318c433e4fbd89b63ef212cc4a104b13d561488f549b2b160c6ca4c7f87ce31fa691c60f1a45413e00e854aa09b0534417504b81a61a62824c1d30ef540fe2518feb205a3fee2b48e349fd7156c71a4f4b8ab61a1279bc56909191c761f184168e2f165479b45578e2e1c743a78c770aae0ca27a4c3df08e931ce2c38c729a1b008c6864f1984763faa16dc35f05b538f61a38f489c5314640c28e3d1895343600d84189897167c71447dd8b3616fa3d2c7d90f4a096c3c046ab99fa0e0c344462d8b1e3cfc13585d50bb240fc6f5432b894a315a0a6c14d18950c8e1358f18829b0cac1918621029a19c2195c32b0ee21b7c1b5862c8c7b1634339462d8f12389c3e8462989423712195c3230b2a05343394323905a18f43c4882d0c520cac1b58775029a19dc18f82d10b0a209426b87dd1052163c19183871ff61eaa195c60d0ee61c7c1b5862d1832144431f82f906561aac410432b829a18b40b982c5015a34343038c191aa20f842c98f4b03923e541f580270656012c0e782248c5320b43148f3d86961f4279cc38716d13ace22c886e9cd3163c2d88e688b8710242e14d25881615ec2e145d78b5a175a3eec60d1a8a35a43ba859d09cd1b062c285588d7b135c2c083228d57161424d8d708c7b0d3431443238cae16a40ea855885b7188433842a78cae074c2be8558830b183c31e41639a4a19f20a6c347030a18a4360814d0d7a1f720a6c34706d60a1431683230e3e1b543698dcf05fa184479c82a7054a0b7416d81ab029a1aac6f0414d829a058a38ac71517863cf2360c3471d651af61ae87988ccb16c412846298c5a1834332418586d619dc31c831f05a2412414d82fd062e0e1c59141638d821af40c2862902c541261af87d0a07314e4336858d10ad3ace0e985a71d6533fe24784910bf233fa79ac0eb02411996142836b1e6a199481c8d36a08f075c12850458ac215a42ea504389a23ca4269420f8402083c2ba5041857a04a281fc1c5195940f60498f78876314b42d683b10a15094e2b882529c7f076c71f40c381be030a5eec35b17b92a0e5418fdea077076c13a44f98b16188c27c4d379e6a34da81cc75f0aaa2f4c612410589160412816d02d0cd940362d685270a15304e2d6900d0a4e304c45b4c758b1e1752639c34d18ea31cc33550378b5a403281ac56904a140ce2fc856109253dde7bb850ea06315e4331502f838e302a807d00f1ad140b62fc848c86570dac142849301ea0cac33e4df583863c3c6fa43ad8b7e0eb41fe419383be064a815c24d037e3462119c1d1046540362c5900ca0530f9420b4d458b3a351239dc1d50e75409e1ad8bd086572f0c1954f9b837e067a0fdc369050a03dc7cd41f183e207ec2ac50258c4e1cfa811c62106ae35d261bc59d186d40861b28d68a03f13742a088cea03b302417946c38aee096c6ca86c319a91b4614181d302be0ca436882a8a0370dc47134dcf86de16a40ea8dcea033109c6cd4a0186b6280280bc71708fd40562b98252a0272f4c39450119f361212807c7710dbe389a806c5270ba91cee2d5873aa01715ac11150098b162f327abcf531eae123233cc5a70cf1401e2c7822291031464440497b86da013c4bd473986961ce2802c123025200c4084500382061cda800c4a707012e2e1488b8a9fff374c1284ffd894e0d747a44f5b83ae3d6a7fdc1d704d6324c6e982229ff33bc42b48fde9fef2d445ac863b163d2a0e2b48a829fcf129c62b4bfb9fce2fec7ef4ff58b1a19b2158c2b10c11280633885f90bf62802541c427094e1252500c103068615cc24949639506280409889629fe71da467b4fad8c063eb42494ff1976e35a27f7c1031b610c8e37087730645154e2ab85528ed70d5477c47398ed61ce2629c5b118a53cfe2d88f3e9fdb17e422a4453889e114c21483b69fd706ec13a4fe9820635da7f3c4a70d1137be00f8dee9fcb2adc4c68131146d3f8e1aa8f429fc30d6c3394fdf894e1a1219bc3370ae9297607b8a5c8baf149c2eb4fdd82060df46bb4fad885a10bc7d685749fb70a241aa8fd4953f25f45118131153d3f661ee83aa9faf03bc0a54fa59e66)) (q (ReplayFast.packedGroup 6 0x162c2998f22a1c30bc445582f2a1bf14b42e950dd8ab615ac11249e5826a04f44f247639c4e057c5e98762a1b732f429588bd05ca192a86ccaff11fa07e456550d78d0e156c3364d7f8c2e35fa56fc15f15bd331e75c86090556331a86ac58d0b5e1752869c6190ce12f3e01c8bce9b9f0a0c6e750d186b6433e2c686190cdd1cd62d6873499570a04655455597a62edc2aa45c18b3a1702866c52b0c910a1631982849cd739ac5df50cb8bd21cfa655c4d7195534262c28d0894ef04dc4fa49eb94ee0a8c546494f948e253c4f54a7b94f62aea864c3b708a9431e01c82870d1534de1b88283069634da29ac535004d43163de90c386e21ea2860c1210246086c02650bf9a720eea181c1b306050c1631d830491971144255489f847e014a44bc8cb112e3a9c44f50bd80d6051285dc0a70d4a3af2857c075215d42e60458698a16f16e413e50b59af60e1a017c02f006e049a130c1cb1815039e073814a845b069c0fb822d04c1426603c8fd6a0a7032c82948cf81c2052a45dd099117522b646788ad118142ce0708da6a163131424650af847e348284bc23f17711a560d58694a12b03bc64048858bee425432545158a2a144c43144e189c204ac0968884912715942ae85d901023852443c4db09ba17dc84b864a89c3224c09b888689bf138426f80370126003a856c1bf03390c6e01180250635427e011802506293ea684f8866987303a47d448a7919e22ec27288a68c0b15bc3028c38994f329c1b1436790220d9c3fc50139b2a404c71350ab837e066a133c1b300d6099a61ccc39068542a61f38e0aa143138426f90a0860701ac18150a78aba17dc33642a585060d2c15250a589b61374851c01f003a1512850ce630c051bbe1ef86eea13f1ef412d879a915b16f4456509d89b61384105909b838205da84cc4db09be0ea284bc64d07ce310a84ac4db09ba17dc2a081bf0c9a0f9c2a2508d853e0a8456950899d62421e1f1841c8d870744361507d88c636b283dc5630ad617526bac0391ae941de2528688a0e701fc549505787c632b423c4c9987c63262572cae5162e07d448f4a7d94fa23d40fa8a8a9ffb1ebc12d878c9fd32af45cd84bd172506560068195076d3f763228aac9f8b12ec7dfc4b917193ea615c83149e8b2e2c3044cf78b0a183428b8e4319ed2e1e5ca8b8707f6265239ac52b0a151c6e048871a8d97040c1a04143828606cc36546d98e6a140a275c1fd054a07fc15484eb079a06d436c431989ae0c62654cca908bd392662885ed08fd38f624d8cf69b833d54279850c9ab304b44bf45038c6a140a2b6c0390cba15b41f68fc49a8712243424cbf97864142348c69106511d362f685e10bce17bc3a64cb189ba136c2a34c2b8b0a126c1fc4a218e5e36524cec50f0a1a0e5c76a497b838a05da492c99d026224924b5c2c7123306f46e0474580720b3416481c31aad1cee50e813112f11bf64b5813114111b9e62282768a071694281468b8cba3ea22f8c5f10bd20dbc37386fc8c473024310c50f20f6143230ec5190a2a2172241c973142e04c454b42bb8cae188201cc62310463ff448c82bb0932350c3af8c510072200424c84828577182c7fe868b19f218743f488210ebe30ac7fe89190afe135c15d873b0f550aee83e8ffd0d160aec305900119611876168907d0d16188c01c82bb0c3a1d1441083830d12129c2378c2b0f560d9c40f8459016a25ec60e8a208e8b1a2c41080390e8a2002658c4bf08b2207a3a2c2bb0b6e41f47fe861d0c16127425f8c7308b21e24724881e8d17188c411467d884603dc242462392323ff42bf86510072135c4008623104219f43d5908d0ece126c6a1467d8c46208415d8039100203dc83e860b0cfa129440f862b084612140fd87410fd119f667e82ba8c4700e440089191ffa15fc15d907d0c4618742519075105241cc203859f0cfa421c2df87ab0f121d142db868d0d1638f465f4c2b807220023a4cd39211119f626b873b0e8619f2310c0f7211a1b8c38c87490be2121201cc5fb0c460aec1aa80391fba3fa483b84a71e8a3f6c6584039857617ec1aa8fdb007218847fe8fbf18563d3407a88211ab22462615c27710521e2412d8c2a9f7f0aec7ed87aa8c4318841aa82bb1fb6188c2fd85af06561a1c37f8f45196300e43d5881f0fd202d46b84621904218846588ffc8c43188441682bb1fb6246426b857f0f56350c3b3875f18a219547df9057189d19f62cf867c85770aec4175093869a1e6a6c2c58f1b091cee32b873a9f47174c2ea8083082d3d6e05681289ae3013c49c4c5b86de0dd43f346c186ee1fb233ec5191f4507fe0ff806703f9139e5ca84cb15810c0e06c814518b60c0a15dd07d0c4e24643058ffd0576424c360882906e21674313867d0eea15fc2738d708d83246483e8ffd0576425c39790950ca6135c1a387890b4e1b040ea8f5aa12f189c848c7752121425615d907d1ffa2464313834d212732fc3af8bb721230dc433e42bb9002188441690910575415e0e79056a1230d546a7908f8936208268bc36506f235e43d542bba0fa189c48c860b0afe350c6b8875f06ca0de41bb8bb718da1eac2fd8d170fd20aec4134f5b9eb61eaa7fec621105917ae31386788aab0dc433f867d0aaa17aa724cffd1c9142360ea8fbe9e8b31246df80c51d7600847a282c4a117) (ReplayFast.packedGroup 6 0x1bb41c749e9837606624ecc28f19d125364a68a45026e27a249fc9d9148e04c449f493186e61ea2495c931027604bc09c892a9263253c096812b1261299e22082ea934b261c53b812b126d091e1238d40930f293c53b895692272f9c87d814a8d431a8402245e381aa1a622d5c5e30b5624741f8891280831864020866d0ab61a14263864d0c92072c076855d0cb2129489484c90d0e19c429c82db0292046c08783150e823ae402b8877130d16ae1f989a48083186432c8c210b5603b47fa866d0a7219c42ad855d0ac2158c2ca811b0d0e37640a5804105b6007c00e8eaf02fa0c5430482e502b6339c8938649191a382a4c3c5e3130e0fcc1f8891c930f261c5338137145d43661ce8f06a0a725a41fd8b088b5730842d586190c9a35ae29c8f7e9843186488545ab8c3216ac86b4b7591b60fec48a4add93162d8409d8a6a8b57186432680ef0ce2052c08d80810b56178e5ba891707ee2e4a2d5c5390c3219b42ca864d01de052c00e867106be05f4039805b02321964325855d1c2e046c64085e30b56308457e8acf142e06b456e4c21984233be0d781b31595308656e83f3145d2b7682983c9134b0fd45bd45e391ce237447e8907122606cc1e4905283eb436467781f483e72c3456e8b2f03e62d322d5c927134a04dc4d041d18b0e074432885ab1842156438c876708fe178c6b54c218bda17846104c7d8c3631f2898c03909ba38aa767c0ed01023b3a897c4db0b2615d2158c039056144b61a98ef8a25705440ba4df1836e03546f840538006014a27ac0830ba20f9420c423d829e08f41f084f518123aa410751299c1a392a893c0ef08e129de0968a768533001414c512582ae0672891c0b1149a04ac0988944954b2a941fb88eea24312f4535511f80ea009a88eca97166212f45974d158c5e345214cc0030531446e0df80269cd71104179476385060d243b144e5869239aa0fcc1f909ca1e4253aca5714d616f453a4c2f8a5230ba735c2832026389c28886e30dc2193c39786d305f239aa88cc025004211c288bc4e5079a149288ac24719be15d25d8c103176115361b880f70a99444e1458176a223109c5f7510f80b2015c002801d0331443601c830b0c95442e0878670a21306cc2ff456d87d615b2717ce2f0e31441e00d83149b630a1c18582ca82bb183c379871f09d218fc0ae82f9058d35562da81e106f6065c6d88f6f006e095a3c0c0231aa9149e6048be50a4e40220f9c1f3053a1e0277dc1d91df544162498097015d440e0e381c3043944062c685af0ba543f66de82c705160662051c0890145316e62d87a706d61ea27dbc1d3054e1b8c1934eed89b6186c3044dbd850e0b1a5b9c0eb1da12cb60e082c68eef1ddc6264b0f83723eda45bc0350099063e0c7852f116d05ce1a98f4d03b60a24596859302e63bb2583c6550ab126de29985d28b23164482f49b588c63362481c07d0831224e68684ce8e1b070c18a4709882634ba302c3550c0913de27b8d3a8e0b0d1c86945d7882609cc2ed445d8b461c1221bc0951ef106061ba818082c7108c3188162859f038c16743fd8c6a0ebc2d28423086e0ff2223c10b021e43f403c807f010201cc6828fc9088e0e2c1c38d8506762f3c1288c090bae2f92223cd051f9243f403c807f010201cc02d801b003a007c01c865b0bb639ec2ec852b1126158c6f28e5d0292111c5e78bed07060a2c6de44479a0a3f242ec85630bb6148c62b865b219e18e401c8e5b12f60944006828b07060e9c16486091a9e191c12184310866111c4db8b0712060f2c51e80d108ba1c2438686a518ba37840d389b4960f2dcc4c283fb16dd26de5838b0f136e280c1e28089197143f601c90fd2202315c3258649098e2f9a880c10f1a0a43f401c8387179e354c0e18be721ff224432450fd8072385418990fb81de19320c0c1810a0507d648781f515ad3f262d78fc8985300fc1f746058c0a3522281c5031852414287cc42d084e0ef2861c5b70b66066a63cc3e318f13216642813d026a27da72dce5b1c4942e607690b8933b0de486145f18ad226722d4c5a90be110062d284008da30d243684bed80722fb2874c28921d1227e03a889e9b8b129c6e24fd380723f4a6a9c0391aa5352601c8d489c3700e470d4e2d807238b2163c039058d0b3601c82cc859300e41644625807218926eec0391bb917d62fa85f70bf20aba691c0391a453e1e01c8f869a5700346954beb80722faa368c6170da11ce630a87389c43183c71050f787ce072463d4e9780723a5a87acac116d204d44ca46758c3219d2879ca3d132204c455e50f1947a04dc4c850ef825a24d2558c12b147928ae4788ab107e62a9a470c8e107ea28aa876c135026624da72dc5b117ca14ac7348e5b181200e463e42cb80720b2a875c4450edd42e673f814a9bb301cc5f343c181c602746ec8e5c8743241c490863b12350e3e1c783c1074139360e182bd1c9a381a714c05d0d25362e1ef83a5072a0aba399c01f003a1522280c5010e660ff217ac2f51b160bc25e9c60d0c2a1f8a1d6c5770c56116471442a58b3e1c8436e8407075907f61a481d30506057c30b85830ece1d943af872f0d8a1b4c5e98bbf03fa07fc15282a906520f340d980d5217143a601c8353058d0b3e17382cf00723972873c0271e5e072432550e581062f64797864aa1c7)))) (q (q (ReplayFast.packedGroup 6 0x3ac12b8ed720b642a475d84c701d616e412b878114ea2fc44508ced1ba6248423a83df02560fdc470492191fa24842de8916a153095c2374d2d9a5a298c09989e29a5b04bc69649d393a626e282dc5b904ae42a42378b91098e04844dd905aa15316e412b878108de131c5f48b910242374c67683e7004e03945264ced97e2248c8ae85bd19d937e66e9812096e7131c6fc478187c613143c0847693a7274c2de89ca92a304b44c042578b72095c262841484af095c5b989509c27423c4164b7388d62dca499d0a712652dce32d811d0b56294e07584d9075634ec0058eed056602ba4a8c25716e604742d54941848622864508b92926718641af843691432c542de8ba484af180c26382570c32417c2ae8a092285226e4a88941025a04ac499488f8c32222603d90e684af180c236846b098e16e444489bb0242371c03d90e70072095a444c60308da1314263865b0242374c8a18e950ede0274005809b1dda3afc44789231c262224450812d1135248e5f88a75025a262a447c4c5098e12d432d91590d060bb48ad89230b7a33b45298e13034e22ec44780d31275248e8ad85b91246034c8ae8e13215222ec0d1893aa2bb29d40968968a2b72fc44518e12a2b3196c34385651c262fc453a812d025e26028a1c1212247374c526d143149a252409889e292a7182432582ab1989250e4a98a4d1285180e2558ad10c0616e420a8f7b0c322824877c4070b2d3dee2dc841514ab101c7388b92949b04b409589389497293455e4a0394063dec52a49ef8ad201ec45b495393de254c09b8a4a935326a452b4ab194922e2c325911b05e529365588a7093bf277c89190ef14992fc65f88a8aa2a329bc0958a38a293181c17949a393e604f44aa456f870609444d1856f1bc944fe1c1911f1b620a1c0b783809f7b0f7c7bf84d91a763c8c7768af11f7a34d288fc355070636c4143901c93f3428424589f8a227040c25550fd812a0ad40bb8609001a10c286cce951251430e88d82490109402e5f2912505953e46164911305893ba678382c8818702440614e71904612744164db7847609ea6b0c5b704f6276a4fcc101091243643044983878627e477381311305275601f89d487030e047384d1987be3df25c8c02517212fa600f801b08e915261f385491723008423a49dfa246277a5b6cdef1b6611d2590c3df1a752bc67a9892a934f269c5c84aeb829e430a568cbd51fad2b361098be8941303945044a298392447a134c1bb229e09a487e4a1f8aba15bc1124a0d840a08542ba4a0b8aba15bc1114a098cb63b0a4ffce7f1c5a3e2a4f5c5611ac1276e2ad900a937f44fc4ed493187b20eea3cbc1d71a811d564988796830b15dc3078755030924c63c2904d0f0d1ee63dc879686d30da449849b38b6e09424d6c5b71a3126ae1be8db687fb03dc7db421984323ba2169c2d30fe21fb41fe87ea90ab202428988069067215441983fd107d269e1e683c716d90a764f589a713560a744d642a393660a8c4df82a115a126ee0908211024526ce151829f053a26ca4a7c40910950a8e56689bb05462c6a477c005129d235646a88ee93f30f0c1e48a2893b745244cc80cf1355237e06680d911be27e45058a1503f2282246ac06b11a923be46a806f00ce23ba4eac3ef1257001c7c842d586721822169c2d31642287c16b8af085a70b5450682d313fd0b5616a82d915d524a6494892a929f0024084472b822a04443954941928204c44ed493b80da4542495c94f125624ec09e89d48e5727ac3955157825604cc530513f81a644fa8aac04b004d454e784800e8fab102c3ea5151879217fa8a7c1bb004d45368a689f9054628224f5c9eb053e0a8453c472b8e5626ac14e89a6a29b0a7c15089fa84af084413b905b06c616dc0dd81e106fe095a8a5c96914ae04dc5034ed1951625a40988a0693532a2c0958a0693470e0c7688108924726a44d1812d124532166428981154604c4513488180d201744c5484f88122204427514981aa034c06589e68d43256447a802b0d41451e02d8026927f16dc6944929925624fc09a813312512dfe8a38b97078e2dfa8a3c3d107862e2220ec0810b721072542c1c1038e0b1247cce2d0d5523ae1fa8b1491ab2354032806d11f1235647580691509234e469894b00ba23aa468c8d5228e01a403188d0a28f23bc02e895291ab0194036805f11a945160b382caa28729444ac813713ed259e0988966a283262c0988a34a27f0364066899a9103145c4404fbf8382071c1654c2198422e8c7df8ab291a7019402f88d28f6b051c0a480268d4323d44d886a113ed1e2e3c6878b08021e4a3d6c7af0f5a10043da513d896613423dcc25b0f7144ce50b8a5b026e25ca2cbca6b156604ac51a44ed89da165a4eec0d322650f561ea80269287250c09889dca27744945f282cc883b0f8c265841ca273018403388d0816f022405b4a3f947e265a3d9c79104b61eca89bca430262265a51fc131147d44d6783800f029e0b32472c13111c944ce06b80cb13e1267e06680db133d1ec63c7825b0f6142ee06990baa217092471250fb84920e0a768c03d04a1325662d87bc8db7035436d80a6979b186c5e64c8d81de3b42610cb9d096e2e8a533cc1b0072299a576c039056a182253bc20d1f19291e64a82ce948b2bb40d38afc8ddb15d42458d28871f) (q (ReplayFast.packedGroup 6 0x191c35583810c0e123467e8d130efa224402d81eb0e751df612190f28e771a84395ce13180917de02586850ab6417c276804b0d1215bc7518d39126216e4094833106c607ac2fb84b508d6134c20c805b00ee2bc426c8ed10d4228fc39581b50bfe034c06689a08e570f341e38b708bef16e420a913889db17dc1f391271e7603bc0a484ec8bef012c79d80410d121a142b2855b0cb62284568846b0bee3cdc70945f78c9617dc2d546ef825a264a2b7c56f02411b9e2dc8415128115be2b7861b1efe3cec2d546b980963cec45086b9172915be090804b0d0a159467e8f3b1b722b440a48a09040615bc32388a109c21ae61fa89208bef191c69d8f7f1d721b1a2b7cad102923cec077864b09db37a42d544df934a29ca19ec4fd2145080e236846b21cd07ce40487830efa364c3d1404b8406012c088804b01d607cc2dc878104d311d410cc3df0b5507ce101804b0222080c02581f309be024c32d8d130ade3114251906883e7012c101809301d602bc01c865b03e61bbc73c89f903e61bbc25584c50b5507ce0f982030096024c32d85b90ade131410c82af21e23e643738f308433012c101865b067a15bc26284a303e61a0c04980eb015e00e408982190b72192c13482c70c0e081427685aa856b0fd41f888ec84d300e404982b5038a182487e8f711f3213bc66b41f38096080c08985b903e6287c5058e6d110d07ce101833d0096024c32d85b90ade13140f98d8b0b5507ce32d856f08d6128c341809301d602bc01c81130c9617dc6948f991256164c3048ebf03e60874134850f188517de01c864b184e05cc71190e88adf024c82d91131f320aba19ec04b0406042c8af42198226434a103c73b1539081630483391a5107ce15a81c51bbd012e0f98dd3040a3b6410181f30b72012c2a48c8308de128c08a83e7172232c46cb8be90e02081c29c8b731d4e0b142418e130fa242344e742078b2616cc018865b1bb6081c279816d04323794376800f187630041be837f1a550b4e78382cc840b080c0f980310096081410acbe9009908160f982031d4e0cf425184c7098a012c38b81a10cb60b4c34182050c4a085410180f50cb616e45b68c4511150816102912f1a3234ca169c2d3067914ee4b88131142914a689b8ac283e70cf410181f3094624ac2dc804b0f023c5a19ec04b08dd07ce8b181f285a7131c8af820283e7444c101404b84063a9c2fb84a3098e1314843804b12563afc32d846b08da00c408481f30c8e191445641f39256196c0188109013e02847768f83022a434c6e9846d08d616e40f986411c2234b42b290a5110a1a1c558856e83e700c408481151c3626fc6e984b50b72228c03d8f2b004e068c35c404b8096191432385f7210e374c101846d08d613142638ea7111206865f891371da216f48a0419f84b61e2a025c04b040617dc2519087098a04546228ea708ae15ac2d98683067a0684169404b8bee16e439584a3210e11b4263846b04060454869819f1c263a9c4d5868700962ed48528c272145012e025911b0fd22cd451e82d715f1067e39585f70946421c10184c5022a34b43208d531d4e26ac622865b08ae136c294853b1bca067c169868306720cec7088f710aea30b4277840703e50b4e4d5840705a51cae10185f70946131484381151aa6434c2638ea7137e374c236846b096a16e4325861b0756228c6348f2b034601ec8a78f9f12621ae6709872b0d7201b402f89888d7305142ff86b91306269a395c72b14f61f5a451ce131141225e681915a911724fc44588970262228a662ccc5087606f42b75163898e04a42638203188a344c7539161866232128afcea71909421e1018ea70bee131c84385b71a2645663418c84a2873e0c2d550878bee131c09482030bee1a1c19884a31256131478bc4d90b55367602f806511b517de2dc85f717aa421a2fbd14317aa080c3809143040617dc32083e7224e3a9c08a8dd31b3a3c5a7ccc4891f31450e2fb91431c6216aa8a1c2030bee0f9c7538bd5224e340429c8f179ce243ca663cd011909309e320865b1bca311419c837d1c223c5c2184c05932204c451e48ad9bca222445645f7840617dc01885b9022a44645ea870121a6309c34184ab0916428407e913904f608dc10a8c04984f080c08a90d3223216e434385b7184e44e22fbd15922861a0c101865b066212ac244848b198e17dc01c861906c62b348a182030956122466386192271331e88c865b2142331c325515ba0d222b46f25141a2822aca8accad10251450e2dc86870ab616dc82f911917aa09ec89cce7111410e561ca8430a1e3191421b8311112126b66418741135942a606580d5142d416e23780eb1ef211c401c83e70c953ece03591389daf033406c8a169287290c50385bd1469180e2de8b6a840716e410186030f0211bc2638123024a03ac75d89429a6708347d9494388ea374c1ef889b9136277c1f889429a5b11b423586411111180e30184c70406048c75d9123024931a603d889091c3449c02083e712812276341857489c3262c53581371469095e8788a7084272fc453a812b0b2e26a42de8a42840716e447082571722416c075847517d211bc25184c71a660f9c1ef8def0b6e3aec32d827d0416084c1018fb306ba3de40018ce310be31a42ba84e1113933b66968a5113ee04e455148e1a0b6) (ReplayFast.packedGroup 6 0x24e24a0c949027a278a49fc981144e04dc531436798b60d9c64a49239a02086e8338ac08427086c109844501ca248c799888a8427086c6ad821289c3101c27042138426248c52a42139246086c2dc85391f4a22b408a8212926706d45cb492d96ce28f409e89909247086c2dc9088921b25dc54d4901837636da47cc2e7148d153624c854c91db01fc36440b7819602da469c6471d6d228e069899e912f118c7d3488783722baa3c0c3e321c918b62d8862c8a031694280472b8c2a34da301c59b19ed157632e8fac8a17264455e812d14e10a664b189e5125a04cc4a5421b84363b8c14c8647227110363018b60866b090c4634299843619143238659214e417c29c856117920a642138ff9091a1a2c24983c10886043c1ce81010e563d1400e84fd198d0a6610d86450a722f2482f85610ab6157485386590c8e119c771888702361e0408a840d078210f42218fdd073a142c155833506b60a6434348878436191c771905f0ab6157485386590c8a11a4443835f06b601043428687024210f475c88971989221e257888a8e573d144a9455d8cb224ca19ac4af2191086e19a81150aba304410d86ef84862e8a10dc55d066a046c77184690cb21864853905f18aa1e042ad821b0d0a293422088a31c2e39843cf8b5f0e562c022aec335022a0cd4222811b22450cd67bd86ef084e1974771846908ce16e430c88d31ff2429c82f8c551ad614e42ae8de5066a156c2b0848d088611141ce88ed021e221a476cd01006e007400781571c15221e82f85630ab6021488d8251110d234e37784270926158482f46ef9dc6234c37748e1871243d2469cee3115b35ac2d548a39b363972443c38919091e7e862899d06da204214cc43d155a3ae4757829921811e061b08dc68efb190470882b3086d1cae20487b08e4f34ec76984548ddf090c373c4071725157632c8c5520be157470843358cbe0cd235cd0151f5917de5208a73026e26522b2c05f00d625922a4c72709d10ad615a8a2a8a8b24041fa83f71649093e2ad8563049d0ad615a8aa489fb0ce41c3438183820e02276c5770afa1e421c0cf9102f90cf68a88ab88407080c560419f833e2af2134c0771a41080e539812b1481067e47a83f71551012e0cf804b040616e44434203833e11bc025826901d6410c0cf826901d616e40258d390a923ca408581190342228c643849083433d2c339419f809616e413480eb1d76067c0d0811119fa1df46f78470834316e40258269033e068467e854483433aec34285650ad6156c67e80eb0cb601fc08c85f7190243c4101419f84d2012c0cf81171ba63aec08884de833f09a419e809301d6012c69c8ebb0d7202bc01c86850ad6156c089822319fa344c2dc81a107c6106400e83810a22428c37384fd02de3d643d6819f09d91b9e26c8f970c0a2bc21c0c09301d602bc01c86850ad6156c32d8113044633f469c864b1f7a381c5e684ed07021ecc0fa85130f3d06861348ebb01d6012c269847107ce068219ec6b900961a142b282690cb604942ad8d390b721b9c07583e70c82294c238843709a60b0c19e84188dcf1ae4025868504d215a4248855b20be3aec67e86e709a633d439589868d7309a4085804b0d0a09a475d85650ad215ac075865b09223cec470846b029243c435c8641223610dc39888f922921aaa206cbf114ea248c8ae85bd0ddd09a613485b9081a0f8c481440d881a012c76082691ba634e40058d63170d1df62368cfd00f609dc13d8211038e080a206c04b19fa1df420685b90a891df645683e3009609a43be840d0f023c4a456c04b04d21df42068d390b72134c6e88dd303411df6134877d07c61f562dc89028efb012c1348dd3081a29340d081150c8e134c4b7877d22822d5c3ea829f13a110361348079009616e420688ad038e33f413d48ad84d201e40258d390b72103463f8fd70996222e5ca8df7162d10362dc804b01de09a403c811b1fae04342068203110f33f45b642038d0a11ac101856b229e17ec17983430d5510361348079021a3f5c2658887009634e42dc8549009634e449889d3172a29d40458b17081a16f40d98b38881b2dfc8548b95081a1a62443c26900f2012c67e8db91fae11ac85f888589962e1a3d1c06300de25a23c0c25500fa134a1c0ca3f157d09a63c082690702012c2dc846f09a60f8c83f478ba22a00ea3c0c5b907021e041f18be908311e0613483810096134c12a87811a0204823c0c04b1a7209a41c085b909a637440d08ea3024109a61c08eb501de09a239dc06700d22c321c0c3810072012c34285650cb61cec68287810d5615ac14483431bca2f3c6a483110c8e156c3d1878b1ada003408184308f47191c1ef8d3b1efe0afc791478b80961a141c0873b19fa1e04188855b0ad616e41118d611bde41fc5ea807f09a51e0e5a183f312191e0602583810e761df66828d530d551cee02586850aca0e0401c8a090702012c67e83550d121cec18583828e770e0402580390c960f9c1aa835d00721a142b2855b19fa1a2469c88f9223e44fc69d8e5689db13b4544456f9f66234a1c0c04b0ade0e04342856b0ab633f42dc85450bef01fc13d8277021e37ca2a2cdef1b6641fc269847089db259c50243818ade012c34484ed02520cc434285f70ad23a8c2ad905f06c615ac1108d3907ce16e40e2854502da))) (q (q (ReplayFast.packedGroup 6 0x20b243fc9dd135e03444cc485390fe1424399483d81b627923f7c7ef10a6421441e49eb88d2119c013479b96861e6a2cacd4d0b291efe28b85190f7d10162028407109916560ed859513b627ac2ba4b6f803a441a5b6c0f108e11ce639c87ae96bf3ff442149b78b1626da2a4c5770a9118de31b8cab202d2d2e211881e85fb1f4441582fd0fd12d0e3c283750ef52c9612d87aa90f3210c41f887910890ee600683b89603161c5d741858a32061257cc90103923e7a298c03915f10b2e14382ca831b0634298850c95f3199c3264af381c6383a578c5eb183e36d2575c61b0c912afe30a87d095630e5c6144557854a1c62242c55709092aa67ba82f68caf14646ca42a58af60a92280c3af0a01155e32b8556954b078481d487190e2176254fc5b104d63da23d8c7b11099254e886864b0622254a54dc57302b52a260f2829502b529ee0068ebe937f15842b485d28f071e0c5a548f38bf2192a206c40d160521ce4df88f315411c0e439858d0e0508b6015822c935f228c4ee89ae94c306a40d98ae892b3367402e895894ab06cc03085e294a7125c4104a23959a173c49f827490ff0f6c74c911a903702847cc461d90be215c30e88628fc73acc43f44599036116440947df8fbe11643f1497192e220b249bca2312fe04e449b4a51a242294229ac5370a69291e0a8909a92c325845604a3f87ba3df2515c0e314920312512ccdf0b9e17247814a23827625fa510c08117cd26fe47989be92ff25fc53081371449287e5378a3902722d924cdc0d101ae03744cd4a1596aa41b458a4a0f850e0b22505cee1000e3b72479c8f322ae2782504c6430c1124be528895902762a8a479c12f02562892472c12d025624ba46cc8f311ca2362502c97f144a04c455049a38a32348a3bbc77713462a7a4fac64f0c9a186c71849f187560ea40128e928703083c1c049ef841a0e024f3c3d3078e2e024f2c0d101ba279a4f1c0d9019a283a4dfca4f027227d24d5c08920951d8e00f904e873f1d8c1cf49a7807238aa4d2c3770fe5267e03e8700819f033c4f847e18c2618543f0499387ba0f5c1ce499182ce0b1a2bfc5870afd12fe0ef84be930f158c128497792ee207a4c1c38712fb0a1c185901d1b0d25de22c882a92e31e241a68800926b24d47f448bb91762e8a4a7c94f1045199e189866692df17e432449659c2a1922358c1b1222d1a4e3588692929f253c2588ba2929f12c445d494196c612e455149359f8a2adc25b8ab291f7090c25448f19cbe16aa460c07d116d0d3e3e9834f0f1922ee56084b9173912a62548ba290fb255c09e89f4829b053443e48a7851645123ecc8630fe60bf43ec488f982a40345f248718b5a1534845484f86e2389c5e18dae908316bc7b4481d81e2318a40bca391f8229ba3e5c8ef125602648a9477d878e0f345b746918b0e074c34847778eee04cc098897c8eef288c09a89348e471c8c543806711e11c8e035806511f515361f383e30bb512fe0c38250866b18443f24205897e081485083350409106e63b8efe840b208c102835b0a9908162a6841b084e1ddc32f820508ce0d6408190950e46129c77e85610ad225043be8fa28e4715340818c1088371ddc2a68205212a106c45e8c570662425c2228a4c88370d1c20d882e8b47263c0968a6e8a9b1ddc8328777040a11a4233832d0a9a1ddc45e820508d2315c21e846706c638b41af83828a9b1ddc832854c86bf09b4652432d84e2326a102c20506b608141af865b0eee16bc45e8c57188a3f7c1968331087a111470885db1c3e33d42aac24313bd081610284bfa0ca1dda146c61912c908161af865b08d2084c25f88290b5e22f462b828d087a11142ea85d90c8214fc70f8c99040a293225fcff906bd0a3662b84430e6a10f42d78ec5117a196c23485610ac6163c7bf8363073a00e47168aad07060aac146828b0c9642b40078e1500a209421afc77720ca0d7c22b85551046109c6a4882d097e1f422aac8230a9b20bc22b8347100215543918e7117790d862b085690bb10d7e1af87cb105d0d7e3bb8347105e15341af858d17ae0d1c4008361104d15362a688170e2a21c22a6c8211002153441643618b4634521afc58d17ae200c4208371188e1dc436f835f06c21f4c713878c8f970d6c1a3841a8edb14cc36346678622009a20dc82d1042208c24c841b0eda199a25fc615097d1dde10988288983130434787768ec7202c1b787b68aff15fc3c844dd8b061d8a0fec76703fa288226dc5a70b12107e0e98e270cf631dc2f38cf2873f20741b687ca8427084c447909d083e136c26e85b911820e7c427901e873f230445d839f09b613742dc84671886229c4a7424184820e224b2cf4b0cd9258e03a8cdb04712506257812113de3bf2456c8ad026a2502456cd5914c1223e2dc821312ca0d844b184670a86223c20f88ac92cf26ec7d0496592ca19741099095083e259c22284a721de340c081848b190a0e241c38241218e2b341b14967883e101c5ca496584261bbc22284af048642544b285b70d0e08fc8794965895e196c2dc827717720d644ef892b1852456456649638a863ac4637847892c304bc5b444bb97462e5425d8ac0929715e462c4941825e251a20fc5b9083e084a49fc237048215d2117cab9147204c44c7422b95e608ac1178960927324fc4a081390276) (ReplayFast.packedGroup 6 0xe2c7e4825081770d140878e3a8173292405d89e4806b419429f853d0f6a2c0441089b50656118c2af88150e12135401385310ba21714104803515f2306c05c80bb18b2048c5da900520b23c7c7a38c15208d00d62e285cb0a7e14f4013852b0abe00d445b8bb5024a302c0548f1f1a2a27940848e1319ba005419d8776806b17142e585d10a7e14f4013855f0466076c3fc9007199e00d2119c53d0a5608cc0ee81d90f2e075c6738389065d08ce2e585d10a56157c00a821f0bfa338c4af8e0713c908262e285cb0a7a14c429f80270a56157c1198363041200542fe8337199e2c8401ac03507dd0cde2af80bb070e16a47098481105d08261b181dd03b21e5c10481d719ce0e24197833398361f2c090432f88a20edc4958928846717142e585d10a7a14c429f80270a56157c1ac88b704660054629833706660cbc0908c1b0f5d08ce1a3853119be17f45908c1b0176332c090860b01ea352c684902b0f3221843fb886d04661eea590c9e5199e09846148120960314f4295889719ba2f0240ac53d0a7e118c3da84d090272024409840110291b2603d86c8956f331c32280f108e929fe4d382871cd527f665886d69367128c49584a50769257e802848b02451fc653f895f026227f20cec26b03ae196c67e88bd0b5e17646a689b30fe20672461cccb1ab119463288b008e7b1cdc39e834087ff0ffc36e88c294db03ac5878db0931b0d6c86947c7912a3bb45908cd88f8b031c04d8db28f872adc536812d13191f061458bf8845708ac58147bf865a163c0ed83591e8e088c0e291548a2b1efc28a87c50a321f1a3dfc7c30f7e1f0264ac803069a1e32408d093102129ce462825092c32584539462f8a9a2ef20fec1fd153e1f4441388010f5618bc64a41fd8fc21f3c2bf866b104a1f4440081fd0f11370e1a587d29b6f00e47a84db5927e17626d9c71b1c8a0b226d7c58f0ff1366e2c585350ba52d0e5a187e89b2f2a7c2d4ccfd19be324a240c8010f561fa407b85a90901364e7c7843a97f305ac16344db8692136a27bc4f71dd9114e1aa8d52885710ac1eb8dfd17f2114a2c4cce70c0916062c085890f2105360a688629b17101c40540b5816a1fda6c3cff10e8535b631a85009ad72a946624d639e3e086a125ccf5049635326b0c2f301e6446a522c0f70bc9231e4638a44913b231c44e4015918e0052563c8c7158d2a364638a8c866f231c19b443f918e10fa579c8c715e5254e46389528e07231c3814a23918e288a504c8c714110bae46382ea944b231c5124aed918e2bb2506c8c71419230646388c0934f231c4d34381918e0e023e5c8c70f9524fe463893e9ab3231c761478b918e1e2a566c8c7159927fe46389fe94cf231c53346ed918e1bb2158c8c7056123e646388f89a9b231c88a4d49918e44a269bc8c7222108f6463823c859f231c16748b7918e22da21bc8c7086d0f0646383c0841f231c1074bef918e2fba699c8c7218d34b64638fdc9a57231c7a2468b918e1a2a694c8c71cb9348e4638d288c5b231c3164c53918e314a690c8c7203134564638f0899fb231c79f4cf7918e380a01ac8c7006908e6463823899e7231c7564cd7918e379215fc8c7057d331e4638eb8855f231c1574cc5918e3952658c8c71c1932ae4638d9a994b231c7164c9b918e385a60bc8c71c2100ee463803a812b231c04a4bff918e305a556c8c715591fe64638bfe8aeb231c2ba4609918e18221b9c3730ff11d5e3ab87e8992b0d2c6e74c878ac615ac2e94a95818e0314001801b00a91ebe54a8344864716c419143758f5e0dd43f64753800e00341f5875298df026472080c08fe3003400283ee85ab231c32d82d48fd71fac3f684010fe131a643487f7209a203a4b1cc491909206689a8f4e8ff72ee44638962829b1fec0a68818954315a41f68f210a19293e17690470711255e526909719d906fe0df900a915b2a844568a4f0276255a550c8ad1541316e46382eb070d31662fd864c98670f6c64747a786ee1e9a57cc8c70c860f02497c365125d291e00e8af8926f03d449b43358c1a0cd20c6c5b5031908061008a468bbf126c619873f0bbe17a47f949f98cba27e235cce610d71315611d90c29887038470e48c7a14e231a616c08307c63cba613c1cb1b85307e3248ecf0c99301603d8026918f428470988c690f71764414420588c60812428c8050f1e0d34428487586e220023adc7890eb62002437c87510f610044374bf7838a0b1a5f8c2b704411b2610686c888ef153423b4bcd88de253a337c58d0cdd2f0e0df82f2977b16bc41e4baf92ee2e6a5c6cb61097a2d8a563c5c720f12aa62c58e051cee176a530c1b7035206bc5634a458cba2fda4a4ca61148924be4978135025e252244ec65f067622724d0c9a10262249a54acd4112512a3e55482f08a7714ec54a4a5194a229b2546c5c70b9a3c2237ec6fd1519278e5aa8b51096e2d324ebcfc30cd924f64eb8131127920f62ed8e010bb1033e41e89e3019e2a3a5c0c21300952b165628b8c96e73dcc012907e96e306544d74b4386ea1eaa4accd9d12b223d2562c5bd173d08c61158b0315d208c44b449e59e0211424eeceb1184123162b188c493830d848149044935f142485548a3835a06cc0d38ac481ab037406a89c0866f197c19b487f914621fa3dcc7b910c5266641788211796)) (q (ReplayFast.packedGroup 6 0x14640c285c10e8e1bcc274815d0fa2057c3c4415d86ae0a240ae41859056189c2bb878904ba096c12f87ab030a1f441ab82891ec6268c81041858a32183c313859d02be365471081850a921ca406e83cf176e30dc387441ba0360dc420d4a6796de399c20c8a6381da135252bc52b215a29ca522d00519ae048a4b2c53100462592224c58d08921e2c2ec4a3787121e7c5514a1b83b2286a511c2e51b791b3e3678124940f0dc484149f7851e32ac179814f187527b601c8d5893c30c1c0b88dbc93731fa4400904d105526d604a80ae935f343426a428d894a0a323c5c0770f15165e4c58db9183a344c2cb49a98b5a104486f434b81ee0a0c1a58e651ca5110e39a852b00724334325844322322f541898ee4833b22f42c783831cd214fc295819c932316bc6d749698b620a2401c865f0b1e36bc1358d3d187618224afccad107925462b5856300ee00ea494cbb7204923f604a8fce91e30adc82044bd946e27dc25e8a34917722ec41148eb9c863a7a467c13d13c122be2d78574915323cc85847dd8aee1f72430c1030965205608890068ff32d841fd8b5c8fef126c52247af8b6229ca3d1cb2f07f62caa3cbc3711899170e2cf85c28edb049481e81288eaf09dc7d480108e33291c13d470380723c1c30446d5800a3c1c33389908d77128c7fd84908d6f20b43e88695869620021ffc5a7009e0ffa340ccc70c9918ce49887a10c91182e38c8775219611fa2fac0d900d644222f1cd47070d175e5c68aa28ba32a8c4a88a6289031ee4008445b82463b2c0934449847e1c0a1d9c4a70095065e01c865b117a315c1c1830b050e44346c4853d19362ab41798a6d08e1064e6388197175616d40c981e307663ddc5c580bd1b55110604c8ba0885713542698aad1db10e3e1e28bf4866f33ac00842ff8b721c920b0c38f0149039e0898a4c8147172451140919d6208145ea407380e6039a008c01115160584051914b066e004454581610146452c0398091162a052c0118f050c15069674d8e1c81472c540088a8b021a23f430580111516043447e810f15fe042c4dc81a508562c240b08a0701223c7c79d8a2112d22c4457e805d078a10d405185e319721a8c17f86af016d069600881a5151510ae0088a8b0bae2c540088a8b01220fd4586808107ae105a1dcce8f14ce3a8a180cebb0e36306c171c441134d0ace1598608838b0f6c4d78509077106960b08a07011e022436a8a5682c3038404888cf1c3a2c3403c88eb11f902462e88a0702c2069458880d71372024406e8afd019222bc057803907822c5a0d2c1610c660b8c545416189021a042e88a0702c226e42248eba82c3120458b85d1140e058407184b5115e13241e08b0d079e071452b8f1b01163a44352842b086623f472580c500120ba4574876d0d321a540d28b191bba2b2a0b0cafd02c23c6c52b8481014e0a7c0878afe838b174450380e1013213247778b0d1dee414a0b2c6b7060232a20b0c48115fa1d5c47e84b50d5a1c4473a8b190d521aec2e88a0701c201e42fa845b07ca328488d81a3038a2ba456582a102ca3a2c0b084e3160a07ac796445b8bea174450380e115fa12d435687111cea2c6435488af161a0f3c22d84331c96031462e894919de0bb474b8bfe8beb1d5c47e85f5161a1db66e987a28eaf10ac00885f51515182e1fa8b0c8ba312042fa8b150c1626e458681170ba1182e3058a57162a023c2fa8b0d096a18cc58883cf17ea10cc21a8b090e0e0fc458246d5821626e2305cb150bea182c5864681962218ce2638b168c170fd42eb45f589922c5a2ebc10d11f9112645785d7140e1c6c60d89a708922c5a2ebc0111516042c58a80b122962c5c2eb8dd30ba22c322ebc4c909032a2c008c141002226a47688f1f161a2c5424085d187ea23f22d4c2e52215120600881411ba63b4209ac4430e0d004658b84811622182c2408b11026a112c58485a9078a0b8c00885fe8b53019402f88fd1ba625a2008c481026a10cc0088b1084671c6c4d38c1a826b050475d85d1161a08cc2408b110ba22c342fa85a90182038c063896900be04d458182ed1292175c305c4b9162917d61e583c5160a2c241c88dd48baf0b8c2ff45d18b52030400d85d1160604bc09a8a571a0225a22e8c48116220f3c25e85a90182038c06382e305da252403685fe8b53026452b812d12d2050404889b900061204588805500b2006c03b8b0d097a0f3c2d484331d2116a6062874109aa12c2240cb171d4e3a5452b8003025a25a46e9805511fa01dc215c8eb16190b8e45780db01b203340698b1115fa281c4dc871b01223aec17185f5088218221d8ce8519be33f46e343379ba623f2198c0491b990cbe25788ba85f30a5c07d873685bb104c73d42818b16438c299861b0abe33643b687c713da22442eb8d3483fb277c1988a98806b0cbc2318035115217e4140864f01da00e42fd89b50abe120416e84a10992176c03f81c70e5a10ec1d881fd154a02ec1678f2708a2043447841fd9042126c0fe42dd88c6133423180350c9e0a040768411082629245fe8cbd08550a0623184d5066e0cbc2508463006a22a432782f90072100c208841314921204410849b0eae1f443f487730ee218cc1bb82810daa30fc34082dd026e313a240c03520fa20b219bc46309a10cbe195882e8467374c78f81208413) (ReplayFast.packedGroup 6 0x17c00989e3002e00041038087168e0f5c00984b51d55021e00b8013096a017c5a88001143a01cc4e1808901960f1434c812f0102021c5a2805f16a2000450e8435078a01cc4e18089019632e40b0851d20522d62043c3dd010d005e009805f002e278a043c1a302ca03b40134017896a374c782890f07ba183a009c01300be2d440008a1d00e6270c04480cb11662fd405283cf07960f4c1e283910d462d345a28b59168e379c3578505016e0b440aa8aef05b20b5c59f8b1f0f163b3c103401380be2d440008a1d00e6270c04480cb086610d45a380a50d52004c74580da8027000450e80731386022406580a50d5a1c4402f8b51086a2d1c5ab84331166005c22f863900262a740438b1f1fee06cc0d483db15fe2bbc60081c510a608d45634087834603b40438b59036a2bfc03f8dcb07aa132404d8b44810f03b476783db169a3a8406e40138282000450e8207025604cc52f8b3f0026344a02fc087153a017c0008a1d00e6270c103812b0266297c59f90af002203544d58087153a000450e812b14be06bc5a68b5707860f245a38135168903560d381b3035a2bbc58f85a915ad021e043806d847a2d3406a806d021a0372036c0d500da0004689820681ab000450e8a5f05d204ac54e406d847a2d340008a1d00e6270c04480cb00da03bc06a8a5f026e04e44bc8b3f190237641248011163e2bbc4a4806f05ae1a6405286db077e05e435440d580da04344878b55047a0352036c23d169a00041038001143a01cc4e18a9d00da08a404480cb014a1aa435281330d9a1ad459f8145047e09240088aef034e412c207826485d303bc039845a82f30a6c0008a1d00e6270c0658b1f19761784008806f0366317477383d1168a05e45ac423d847a01cc79d8122847b3cec0d7cf1f025f000410340dd835e243a009d0970492004c0084087898e2d5a039cb57010e042c52f80dd121e000450e813712f204bc0398086825f132409741af87ea2d520c1c10d14bd037608b808681b71c1c5a240878002287454e808700022d54088890f040e3c7c06a409b969a0fc45aa40878256297a034c9eb1fda115421b84290daa339a032c05f1539018e0618d89183500060008b568027069c577400180ca000426384451d4a2d340099099121d004e1f98c8d1689000603280870002243c0348012800300045a2806516aa0fc4009c0db169900060328001163e026c043811714be270c0458b5100262bfc78d86ad0e22038406d8b4d13c6018c73a897916b20f8451440db8992310a009c9c3002629544bc802f805e3b1a043cb5100ca021c48781170136297c4e1808b00022c7c06e80db168e0f1434c81b3035e059457f8ad7168a27bc271816081b7026c52f808b00ca01e40008b1f01ba038447a8699034606dc5f98b58810f000458f8b5101ba019407080db168e112c47a8eef1d76002c04389c31baa2d341f98b4502ca1a6206dc09b14be000458f8b5101ba0194070809d11660f1406d8c5d0d5208cc78d89c281b7000458f806501c206cc0db816515fe2d6406d8bd91699026e000806521663a9c085843308962d1c086890f1dee25e402e809b188604be5aa80d587ea2d3204dcb51078a2c7c06a84b509921c3c5a6816501b5000603288b3078217ec04d8001167d026e47c8dbf05ce284c77584a50bc5000604d8979000204ec52f4001813625e403288b3078200e407090b308823a9c085810d08960b441748b511386243c5a38aef01ae0f1400081a303560c743218b588003017471486990d3600040c140db87e62d1204dc0651dee22cc070809d1ba63b1c0938003055d019654e80650136268c5a8409b94a63a9c0914065953a0194385809b168e04bc5a888f5153a019402f8ebb01b504be04d8b4707b201946f18e9481372a74459874301ca3a9c52f8a53047a2c7c096812f1d2a43ac04e8979167e0024001809b05a2182444f80110bea0c0c1e38cbb1bba2d6211ec7431d4e297c54e80650479294e0328eba8e87019475d8b51078a2a74032805f01b61c2e6458a5f047b04bc6df8b3e81b7270c06d8b5082cb2c7c0d7823c81b72a7406d85ff163e2a7406d814502ca42ea11ec23d15ad01962228b5108962d1c54e805f13462d441e28a9d01b610cc385405f80ca017c3a1890e934712e45aa48f5879e0e446ea8b4c91b708ec4558be3161e00245118f788c1f183c5a247439ba625e211ecb1f116606a40d981b715de2bfc11e8b588de7131c89342398b6208e42ea44ef89de25ea1c8c3c507962d1c1c88b448c1f0fdc5aa45ef878a17d22f0c1c118f514261f184cb224d05561c885051bce3b7c28481550bfa15d20ddc1bb18f505e66eb817884cf099c78690bc85270a4c30445138c0a269c1c345018a2614022e0c04121a62e0449a44db91ce236c09888f486db0dc426d42bb86da03dc15d85ed0bc2179c2f790108aef0d647a345498b1a174a274c18902b511ce7af819118ce09420aec15d06b618f4414415d8e2e05745ee882482bb05744178c4506af16e412fc277030a004212ed09f14cd0616592878882bb05740c287890a26209c410859d0aee135c12e87750dee1c84529840b160e34940f783f884bb11cc6c887e91aaa1eaa0c2c57718961d1c3a186f3176e420c61b8365030a408c40f41858f1236543e8415d8aee263441586270c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x157c31c85b920ca1c2408c8e1512de192466c82af025e17ec726800b00060ea40b28199042e37240c08a18842f0b646fa90dd195a0cda0ccc34303b641ec0f0907283032b4c5a98b4f12162d044ba80d100ba1ac20b2c70900a903f62c78224814b029465e87350a563b4c07e849b10420594327846d08d60c0c8a784130629059605280fd0936208439a8cbd0abe00d40b281810332007c03f826f191e13541e3864505c218220ccc1811b1e163c65e81bd112233340978a930e5a328c84f41818e6a32f42af80350826104452483b520c20e5c6624165814a32f40de80fd0936208483a852b0e6a00d42ed904520f608d42098a49076a323c006849303323c7c6ae8c90814b029407ed0651059035607e810320c6231a054c41109ea0d7c236864e814b00d406a80a50806207c6b68826814b035424d882120ea157c01a80a90a7a14fc2998e310f421ed466684d508ae190405285b104de0d844628155078a1084417881f08ba209a052c49b1042029483a8035105e207c3f4882703021eaa054c0a501aa126c4109075137e176c0b288f30c9e124c236846b02060d7c05441658bb6029406a849b104241d41c680a91f723ed46c940a9870a0d9c5b540a58936208483a8035014a02a40b2910d137e176c10b81c7061e0ba4032421791e6193c09a849308da040c6d3838905e1059605480a50936208483a855f006a14f429f87b509aa191c32088c305ea0d941c4828f05e605fc417881f0a06209a054c0a50936208483a90650abe00d42098411149202a429f84f50b9617143ac87b518b23c046c48cf502ca2ec408183b1046629320b2c38905de05fc417881f104e1e7c28140a98822104c524855f006a4434327830308da14240b285cf0b920cb4460876c814b126c41080350b6231f410b841308223f6452483bb014a193c181826d0eb102962088413149216c483a90650abe14fc27a85cb1c2a1d643da8c591b12134416e85730916337c0528251076202a412242dd8b9616c400a81550aba077c73142178b6231f424d882120ea41942af8035042e14f429f8e310f421ed426a8ccd08da191c320826f11860d844628155078a181c21782f305e2064462a8047001d085e54f910d1fde0d8c3e7800081ab126c41090650a22085c4df85db05ba071c06a910d061e019408182e90d6e09ac1b1800080cb124c4b7846b00ca0f0a174d10d0502176c4df907520ca00d40818da71f3a0e2417483bd07520f3c2358065065a0e421e7c4d507d21ed21dec00d02aa2a3c2fd8bc885d30ef4319800d0bf62a3a06ac2dd0a22085c4df849b104200d41c682e90776220c87c80d509260f2608685aa871b176c0e38c87137e16c41378ccd11221ed44b7909f0926111c080810f021644ec7b742e98a22085c2ed82dd038e26fc24d882120ea0ba424985f9085a25bc87f84d9062b01ec2d542e9893620840818d13062a0e3417442dd8a22085c2ed89bf0936208483a803511e6193c09a849308da11ac4988ea31a06040c1af838905e20d9c1c482e8842f144424d88210826104416e846d098a22447ac821711e604d4181848d229e070454d4217882622442628c2d042d0b7624d8821006a10441dd84130806144483a86390c9e25bc524866705ba3914417881f104e0ebc67889c914622e0c04483d319710f1e5f089e914f61cd21e2c4930c1204045c584fd224a3dba181c5db208a22a20ddc46b0abe191c2ed841306062ed2032c46b098e132c2f090f703761cb40328f59190e056a1e1c493220a17e44448120848b06441228c3d00290ec66b083b11182329c5da43b19f72293a16ec0e9205e3e7416e439186c63e021b7c64f0a7a14fc3da43378bb6174c2c79072862b040c1b3420fa1c6070c44a855f1d8a26dc0418411147e3314333820f22550ba63fc8980858713641d283dd09990596235846d006a104c65684c51c2a0ba40b2821788da385483d904508d6123430388f303862ff40ad8f5882cb00d4262850902ca3a8c6b14165806a11ac26284130a12157c16181210762059451584de82cb131401a846d08d632b42098e1505d2142409a840320ca115c2af83b109be1dbc76081650f8e000c70988331efe3c2c10b8ae08607199c32284368587157c1809065098a11b42098e15006a11ac65682e9208a1424201845709be282c67a80550e6a16c411c800700063b1455480af0586384c570883285d31424832855f065a30b42e785c9144a230409a82e902420c0426f42e982263a8c7df916106c50b76822849285b316c473482dd1c290a7e1968c7484cb11b4235832d1082131462b423f80de019c48b423d863a318c0e1821e846b0f5c29e85da840f09dc19b41dd9d76369c08f41d58b5e440432785d3038e163c0ea8a63062907566d181c586c6372400041af8a1e3b5428641a9908212ca0d3c0071d8d060e7188fd90bb505e601c8cc7141d0596295818f0eb2176a0b0cc0703ba2e2c1794155885a0e7209cc5850fed04d62fd864a825f00e44b240dd8cbe165206dc57112a1035600f8025199902de01c89f8814b197435c409b9a2e21d2043c1d506de19ea039c9cf053e2cd2032cc590bf643dc325405fa1ee2f64266401796462d8c31d8b6a802703ac7a44001802601940098001143a005c4bc805d026e060c48740179dee374c03981268027) (q (ReplayFast.packedGroup 6 0x7920f3c0811c3a2f9c19b41e581be025c03481bb0332353c3a8828908221ed41d0833f0686384c1238816816b02d441c41bb81be025c07dcd4f0965036e66f807718a6015a04bc65f00720a243048097196a315a04bc65f00720a2430480df0376025c2b1858f0b160d0c72880a10862003406d80e382ee36da06dc0df0f8a0a247ea8269007219bc1d08e1321e5025e06f80390cbe025c06d80e31ab1036e04b80390cde197c14486090b5e037c06d8243144203ec344878b045d03ee06f80390cbe0a2430484ab01b716bc62b88bd19c2132444e80651b5e079c1b740978cbe00e414486091faa16bc33780df1aa6025c75d84311ee2001c0328daf01b63c2c70980fb03ca315c26489de83cb3a6c70e812481f70cec085877681bf0a2401c80df17de35bc2d78d37037633a472880fb03ca0cac33782431faa09a414c8d530e36042c87942999f16070c18d8d5718162ed20f2c28900720b1c48c831281f70a2401c8daf187605ac4b58f4e81bf0a6406f828901f60d0c60789690715037e06f81bb05120a640f2832f058e36dc7c281cb20890cbe14c81e5051203ec1a180df1e3e303c1c58fc905120d0c0348039147e149c128831502060cba14cc28901f60d0c06f80690072197c4d38d21071a0cbc0b38298865f32b470e832f10450e3632f89a705120d0c6078a230627056c14cc0ff19cd079632f80fb198a0a241a18c0f03763f241c585751e3e0af418083131b6d03ee1c6803913b207841c580df007227646b28bc703c2036c0f281e719ce076c2b983b1195a3c2c08180fb001e264c0138081095e0a6450288d9121a07dc3cd43b19aca0a241d883a182160e845f643b19aca037c01c89d9178e078406d8c848743070c164438d8512020c18a8aa481bf037c0f080db071a0cdc07680e319090e3606f81e1007227641c540df8036008c14480390cbe303c1a183a101be0e341c583091446354c4fb8b0f02223314803903718110e3614480230036037c1c683a10716303a06fc2890686303c50980df1aa50e861448343004206ec32f8ef91b6e0c4c05685b1059203b478f8251198a09ac74e812886273be41448343181e08ec0a78be5206e25a40bb41bb83760c4c19bc0ad1aa506ee0dd853f00d20c4432741bb80d20a2401c865f037633a46b7868b0c1210a432f80ff0c920fbc00a41bb8376315c6568069066d05464be8c0902ee05441048e58866f38744a741bb995a0a2401c865f095632d43044069851200e432f806905920b340788c2d038632b464c81bb1a0a191c304907b1cb6303c1a18fc904a20e2c3428d43155a12aa0ddc28900d20b2407882cd0386415a034c0eb00d2415c14480eb03760cdc83d839183962fda19bc0eb00d20f8c19b839108e90cde19b82890686197c60783b9060200741f1838d07150e461958478871b0c24179433785120c0407581bb0b62078477c8fd504a23c7c6a34301837a06e416341bb862a31e2034d0cf01d60f8c14480390cbe182404a83010f020cdc0f08fcd1e761cc408880ff200e06ec67b843f006a01a403b8243045d0cde14483370e6e076c40a43378cbe0a241808039012a182419b80eb071a1cc407f810b020606ec67b842918ae0e2c27c897c83770f8c7b88471002a06ec325438d851200e40f3833b19d214241b7cf0b02490cde07583e30072303c72c81e70b1211c420990e71c2a41ea18ac1c716590c261838309004d0c0e70a85da85eb24bc2e840d181ae03444e78ebb1479083e1968f688153162c2d88533041e3b1405485d285e3006432742e98992193c1d085db1242218a170c8dd054223da16ec04f0f990b662da8c6a857b156c4c3424d9ba60932136c4e7174609161f88b7c847308e47c48717042d08e608680dc846b28e457b82d7166503767d780dc8467134c64c821a81bb037410bce1317450756709822e836303fc2c4894e833313444a7418193b61a120b2c2bd1a4d035651e8abd21e604cc8578b6681870b1416682871db501ae45b876c80cb196c457406386de006600c80ed02923854035812f00c60c3465689bf0bb6419401a84cd09660194081810f0d6e0002035c01901da052470a8c57025e13240ea85da80c7006407681491c2a029401a8639213e10ec764870d1b76176c65e90e309920eec7ec8b79170a28e45cc8ae10de1006626a84130822018c00c853f117e01ac09080a51ba6277a035c4d50826104452480190c8617142e584d10cce157c01a8d1519ae0184084881b01aa2822030c103096622f444e8ce105a9006626a84130822018c00c81c7117e018405290f280c3135478f89668033135420984111492018c01a80191e3e391405290450abe18e425a887f139e018455a8a87157627cc0da808919662a9c0c180c30b161c8c11c8e8480c302945cd80a50c7212d45388e8300c204ac51d4061940606d403580c316f5006603184d508261044524801909aa104c2088a49006a391200cc0a5174a029400c81b5036206ac5648e5b15cd0066052887f09aa00d431c84b50b7201842b280c302ca391c27f801907a60f345bb41658aca21fc31c84b50efa32745cd40c38b723b4c0c184e313ce1492030c87f156a2a1c4aa83d300c23272031c0a5006a03a403184d5082610443338a49018602bc7ce800302ca277a031c10b022e00d403180e9014a) (ReplayFast.packedGroup 6 0x2114401837105b61e3441f87d3201e404c66188430a22319c2ed40d3804214e44c6906505b61c5c08e407381a61c5c03982db004214e408ec849107e1f4c401878d1086406c0a186e281a701cc20180210a7226341ad8bd106ca21e442440d18b3a361c2df40738c7a0b6c010871706b621243e9880306da1e32010c53905b61c5c039858d1fea008467f8f53205a15a40d8805f1e3e061c26880a31d46086a051c3ed0ae617ec1598465195a063c2fe8fed017a13a4007405f89a613341b089bf01de017a010c4a100e618f42c6882f07761c5c16d8539096a198432c8a01023a3f6420984c5099208cc0cf82a30226122c6808d9d014600841fb89c701a6127c3748ebc8043136c6458379120e00840be82e0814736745bd8b9b21e60f2c0688c8b06f221d459a802116ce44240518010854713242c6863d04660b6c4eb812119be306c5264269920e2cd41fb8b288467045474e89d6823b12842c690650e2e14e432c811d09aa3dfc5c8887117d209d42d888b70b55047631e858d021e046c1e189d680e704740c384c900e5061e67f810f0e9501ce29c871707760b6c0c3810f02160434869874b098e16ac00083ab1c6227c40128c3505461c9403983f505d1061e29c83b50236061c33685610926085643b85aa830f17e41e18492823b14e438b8659023a061c64f8cff0242374c11984d51efe226c7608cf30006186410a4233823a04846e98c9f0e2e3c2c6868003018229320c3c11d0a721c5c0c384a1046609a47ec899f033d09a626a8f7f04d20ad408a90d2846714e438b811d030e128411985390e2e04740c384a10772369c7ec8f1f133e131443f84b51b3a051487984db0d6a0fdc35289c71bc228ba1e2c025003a1062119c4d51efe09a411990d2877b15144828b2684d33dfc5f482688773008c00d8d0d075609a65da8233822a16aa0c3c4d31a1a13447ac8a010a721c5c16d8659077a186482f84631ab215842b1848d0c0e0ee40ad84d309a2086c119818704d10ef6269904317820acc2b9856919be11cc470411d85b6306c29c83bd1f3a0ed4882811d0786337c52643c3872616aa1dec0eb135d0eee16d87d08773393c71988f2876b19c48198672876309dc5af8010875f327c250832f865e1a2a1d0c3151b6d0de66d38ebb02410dce0e58eda86df371c54f8e8486870d84462858d00c90cfe0e5862f18fd0cee69982b2866f40fc38b84d7066e1eac083882106ca1e24400859f07f90cde28c903f0e2e14e427686c30f1a0aec3c3432f8c0e0a4404f8f56862716dc6b990dc85670c4c2508fb117822fec64f8cdf056618a4265838721e90c4e1978259006a0c4a197c4a1065e0cdc2678e8f18210cde250844118210cbe1978ff91f620e1a197c32f066e3ec434b433789421a24417432f865e12845e08c9f1ea600fc0858337067618a423087b48677327c250810b178215847d88f59021e229c59e86730d6d0cde6ab83170386043c169432f8942134a189c4a1193e11047478893178d0ace2208e8f09a10abe3108540854f0a0c308874e83f719f421181fa853326cc698426f875e38bc72942538af223aa123c93712fe233c4a3423586aa042c111c2890e8908060c2882883fb15ac2ad8bf1044507e601c82b283cf00e4155860883cb0b9487d41dd86f20dca0dcc7a70f7906c67198c670ba9054632b89290e51053e04982ae82871b1439784d703a60d246ca8cd50b760a9a07dcd3313d9038e0a781b9161e40dc0bb40df8ace094a04bc9c10929018662687bc80270794009854d00c20a2403485db0072197c04b82c901e210ac799409781d63ccc0758475155a134a030c06900262314607836505120d0c2ed87510b7200e432f863920de14fc29e80611ed207943238c1719ae354c163842101d60ee44bd8c090206451c4be800d1c2610c401a8cf718ae0e2c3f7822916662c4c55c8235028501860348013118a303c0308d891f91018603488c5181e16c414483431a2616bc2ed853d0a7e41bc32f86471aa60b1c05687bf07720542009c289062a079c04b801300c201a414480390cbe02b408881dd01be038c70a853d0a6614ac3df8e3104de25f41c58c0f1cb208041638dff085606c2071c0df012e004c030810305120c543a88069190e4434607838b04de333447d40df812e02b4088801300c207740818093051200e432f85af1faa1a1445e852317923c5416a833b08620e6c0068ac71b5e426c25580a503fa24745bd8ba503f22b8a030c2890072197c345860919d235bc214806118ae30a45568ac70c9101866ba80390512197c05680df08ce10fc1af87350716236c1858a7e8027079403482890072197c0098061155a12ec4114061802611bc0f24013848e03fc14481e50cbe00e403484d3155a025c1238093002600340308cb5086101860f282890cbe00e403484d3155a091c18a8299181e0b5407d401385120c5414c8c0f0cbe00e45568093001e004c1f58c3b05aa12ca009c289062a0a6432f8039155a004c0758ac720122fa4772815509663f8c030858f01c50a66144865f00722ab45f48aa4848f0a2418a81e786862a9403d812483cb01a40ddc4d50331025e14482cd012e0d0c0f086c9023d066649a882281bf36241c5826f025d025e14482cd01fe29dc09440698376025c06f80690cbe06640f3814713da))) (q (q (ReplayFast.packedGroup 6 0x33ca046c65d007234cc4618c0c808300e486d8196804332146898cec8017047401080410286023430c87170016419486b841506ca170426e879482871864005906502ba40e2046c08d023a0084020817b02860544008417b80162804832880b02bb10542e041518e2e200c62290d116bd050e38b814310063114868827682872804400408d88f60574400404180161c5c3c7811d0042186483290d30a72435c426835b1702212c1b284e5100900864178021140202341b688008043002c411882f00821674046841b100220bc02088210b3a02342be853900420a6c0a187750ee21bdc3908c3f092e102c67d8d2507f217b40f78b0682870d6c38b873f210617a42f383651cb205ec2ce857d0ca6125c20586f50c1607c43908b0715aa07b46924041808220a2046c7170f110106832811c804320bc00581430042167438b808d09da01040c18787100e185c0af81870eea2f6c8418c6d0fce0d943cf8151032637b43a385111c6d061e010800b011a060c40288070e2e1e1c276872f0e42365442a85c304b606143d441838e2e002c0c1901b0f1e1e44503877508121c843ee81510d7a1dec0c2c5b50549060e63b8779140d05462ce87171012106c3c9408d8b220472020c00b096100860108bdd00421c5c14d811d20ca1e54433880b1b3e406c63b8779188e217461785990cfd008638b829b023a41943ca88670082215c26b86170b06057c01081831016367c141834903a6406c80986e30dc2054439786c50da60a145df8cd503fe35fc154808d079a06d417d86988307002c426871714020d6c72c88430cea05ec24b856315b238ec4d240218e2e04748328795008200841b2886710160e1c80d901305a205460af85830c2e074c1a482830dc61b8439786c50da613aa0a1ca01095d0476020882a81cf111412a404180160104411406b93fa0cbc76040418082039c08e81830286050408e80e70b72010431c829b001619640a884150e2e3bc461085610ad22e04758806a82a30544073414380820474073818702862b042dc863900163bac38b87251ab620846e28415080a30442208b0b200206120a1c0e708f6050a0c3c11d01ce010425381430082047425388208307129c0a8c82102871c5c308815d0f1220042be828301ee0d240e9859f1d0217b42f38484823b14e4073881f075a2092073c0e71052010408e88210082002c31c8fe708de16bc2c6829b0e2e1e2429c882503622b7a08ec63912ee3f9c41040e788f6010414d86590e2e20a42c685af02ba1e24400828301ee074c1a48d810dc61b8436286d3117a0d942248539104a06c43ae815f202635fc66a86d1084a257428d8a54808320bc01087171002213c3c4402180422804410402188f60572005c021001620a2010c15102860084020853905b61c5c32c858d0b5e104c0c188b701ce1d0418b82fd04d1039e16d8021207e3fd42c685af0e2e050c2098659116e3f8462b84c9066622f4224815100820cac08e85fb0a724354208863d1a0e061c0738c2705ca04844d9850e81cf039c6b0418785822f0c2a341518286008416d8717207e196404181510b1a18f42d78ff5117a3f842fd8f19116e315c2648333030e341c54982f2830f24fc4ea89568287061c0a18021008214e438b86590b1a18f419585af117a15240e481a113521ed426a8be904ea3c642f88db48343151c73e83e109aa063e08d85aa830f050c0a8c00b0042010416d871718ca150c13b87411ec21fcc3ec80c51502285a0a1c00b00420d0c414400b8a720b6c0c381a1028e13240a18117015e002c1d485aa828706840a48021008216e429c82db0e2e050c13b827d0e82041c523818e8287008438b82db0a7201040a18151034208cc0c384c90b7200441468e5f04ba091408688a11fa2248430e83f5172d0a362dc83570b6e1d0418b818f05fa188c5988a17165226f45978acf1336378403781ad1d161aa212ec0210082004438b8539028605440d08233030e13242dc84b51cbe091453a89d3158a250c7e88b7f1d2210d430e8b88848b0f8478842339b761d041ab41a1828616e438b84d516e6050c0a884d5046601f40d0801080fb006c03e83788467050c01084d5030e01042dc853905b608cc00f801b00fa01dc3b18a4d0a523e7430e812906b60a62119c14309aa16e438b81a116e600420d0c143004213542dc804105b634341e28419063a050c01084d5008216e429c84b507ae0f947e8861d173e2ce45c485ef1585063e18b85b90a820bf442f8b38830f008469c80410b7214e442f874882a3008438b8f6106ad050e01080410b7214e416d871700963d842528277034200441a3835b0f661ee419b87a480830a34020804b20ca20a2020d05f0ab6008430c90d720ca0a34020853905b6196426a8d8d1b5a0f9412e8d1b0d020b940d783990a1d047626280211e52315c68640d3974609145ca4021804211ec0ae8717105e20043c4811d01a60b6c29c87d681a7034c16d811d0fb6189c0e985a70042195426b85830ab2424208ec0d30a720dc41a485a71c4e047463b85830ef230c43138858823b169c20f40d3804211ec417815d10021c1438a40738b6236d2010c02101a6211438b80730a7204741b282db0fa6212441f878d02a2210c2c68fe110060e2480985b118bd047681380d30e2e01cc01085391092) (ReplayFast.packedGroup 6 0xccc16d434d8d56196c2ed82bf066722841d98242857f0d1c22b87f310160ccc60c821d10ae0afc26b8613084210f421c883486670d343ca41819f6a3f6c2ed83470876060400887b116be0ccc2028b8e887733dc37943f9810201e41c383e5095e0fe2033c30b1ab500ae46980ef1fae007c73f8b6f0c8a0b7c1cc865f15a234b44da872d1bb200444e88ba7132a052c0da801d010201e447c8b95123e29041e8802b03ee032c03344378ae640d2217c10f000110b60528ba288570d1c6a741e9869a1a420acc6410b9a171c29e881b0dda2a3460b815903d1078e32380188173334c5b880b8832f315c221819683bf077c0f183b88853139c26284c715650b5e0e982d686fb0df408344258a0e3464637441f8ae600240068f5509e62a820cac5690ae61154227846119ba06546e0441b929a239449e441986aa00020b2c6ff02c90f960818d7a80831bfc020438d846a35ea0b5c1db0cbe269c1c6816b19cd0f5e034827884e709cc45843c59c7a208207dc65d1fa603ea1bcc499187e1a34331847e817f020c20b8025188a09d417c84150cb6020c20b80251ad6315c74d8c81188a09d41eb86ff0e3a02fc009835906f2353c4dd84ab18520e6c228437985f23a6c057436b8bb613bc2ec42fb845e284c17d4321a0d60152189c1170236283a17dc5a315710b5e1b58cbf18490abe31a85008503008c00d84690a6109de30d855f112a438c2998cd907be192c1408d3b057d098624d8d4f1089097e37c85a1009e308a0a8c5b902a1087e1bf8107820e22f410f8828845b1b6482a4225824204940fc80ae843f41dc0258245043e0bd46429077135e369a10fc25f0d0e41dc1128c830016052410f90b311de043c0868a8f000208b41438342843f051c0a490770096097c005868909921a1c2b5855b048a196c49c8d491c9600e400481c504c2000413b821f110e3774118840d14ea0c843d44277807217ec13b4261a0ee012c12289390cb6097c6a480390bf6051c0a4822500161a2426486870236098413bcdef1bf6453c63182ee84c300e40e290770ad6156c641801104422b7444385bd04621eb212fd077009609143438425083e043c0a4810d045a09dc100422d8626276a112c4a30d1108061008010842b347c82e8d1c82cb0df41478da500163d0c6d0810f01fe040c13b8059030e0ec400887b10932032655e8d7d16cd002e32d84b5188a002c414805d009605941be828f1e8636843438c831b4a10641a38115021e166426a84030192321417d88c2819309dc2b78151190a094c1bc8c8b0a22147c29080c90bfe34420b2c82902ca311412f416590520174025800b188a081c0ed82f906b2031c0b28001042a05246dc8261078a106c34383e5044a087471f80111c4a0abc310885f15ea24841168996844b240478e827b0e3207040e482250b2618745218b3915f60b5c3f543e5821a423c12b43c5988a0d64130882900ba012c26642618992420411c4215848a423c879416586b20be4414805d00963114214821509aa0f1468681651206187c1f2864e82cb04a410e81650c9a00e40574215905201740258261188a10a41ac814704721324086821d1c7e10ac38682150c0910ae02589f50b5509861ac87371e9a0982214d0811a5e37ea20dc3590ab61a0c1a0810d06263342130c5fb18b219245b7909f1cce09840a3812285f70de4645861b20e1002e622800b06fa0a3c20d400b988a10a402e82fb09aa33d40c382f9018e002a17dcc451b7201746dd800b801635c417d442980ba012c16d4279918a09e4643442592c60bd2211c2351aed107e17a8dbb1271004e1aa8012883736940c34419879a344c1a2440f9a663294258440b8cba16c467e81d704d62a7c6cb83eb07da337c128838703220ee21d7c3af056510067a68d3f06aa111c00943fd806a44f21fcc3f917450f761ee814917a90f7608b8fd707ba131c26583f9972a0fd448f43f78f3e2da21eecfd7098e2e8a1edc4c7028209b2107c5af041d0f566a78398879f0c0c23b43cd83c235021e5c3e7192d0f1e32188fc87870c0c70a843b0c9d0eee1aa8f88877319745d68702876b00140048818875b19747e5814f0572079c2448120816b121c2b6400b801602d20eac00b03a90e8600586ee85bb002c16e439980161ada1b6c00b0aa90d8e005885086b7002c4374357801626621a4c00b0fc50d0e0058dc8866b002c19a41f3801607ca19bc00b1c25090e00582428667002c675432f8016216a196c00b0f310bee00587ba85d3002c40742e1801621b216dc00b10c90b0600583628553002c3bf42a580161ff2151c00b10590a7e00587e48533002c312429796de427c20b406780ce32da146c2911eb1003e14b800e850b2d245a783f5121109f609180ed08b507a6196835f03d109a60058846842f002c434405d894a002c7fc8216808b00ac02e869d008909764528899026222320d5c1b703561fc20a7c1250252206c0a742559ace1d9c3af8e490ca1091667a8db909a908ce78f8ef709a9081e08186ba83ff0e8410e41f1801625c20f7c00b102221b20e2c00b038907b6200882683bb002c63441b9801620e20d0c5b106be12fa0c9c00b1ce1061e005820680831d04020418385563162005c00b077505ee0ee81b882bb03946ac415184ee12020a1c5ad004e14bc14f411d8c82)) (q (ReplayFast.packedGroup 6 0x20a2185cc5310510c1e81b8828860b300c41442e799fa20a216fccad10510afe37f88288557331441442a19b1e20a214fce6f10510a7671c8828852b2254414427b917a20a2138cbd7105109be65e882884db157c414426b992620a2133cc571051098e29b882884bf14cc414424f8a5e20a2126c52d105108fe2958828847b173c41442398b9a20a2118c5cb105108b62e488288457171441442298b6220a2113c5af105108862c788288427162c414420d8a7e20a2100c53d105107f62dc827a83ef09ac41441f58b7215020f0c4131051075e13888288397104441441bd8ba620a20dbc5db105106367638600817712e459a400f852a003a005cc4500161eaa029c0c5018e006c029400b8016208c05d818d054608a44148579076210241bc86fb1abd063605d8823031a20a47a6824305462afc818825f0ebd02ee0c68a831052101c20a822901750636414810304861054373408181ee063203ec08100f9018e03184d482ff06dc0bf416b86a605aa0d0c025034106d62d2826e835b122c61441a782060eea0d1c1cb079505561f58154831b2f7c19385510bc9061e4ac86a08303293c1c340d981b2099a0bfc3d3060905ee6e9841a82bf25dc411414d8c4e18c441b414192820322077ca7912b604c44fd40df853a1bf449282a1229a04c44ad40d3934226c2065c80d042d02ee02785968167342c5ae409182fe08b2041c29f065a057c197406f9ed609a2036c2431669019e6428ea705e9016e59889cd170637c45cf403b81062772017cb69132a04f4520402b80560524033803b099603bc0178f2f038e118423583df07ba318c061820d0b5500be017802b00da016c26383f7005600ec077802f00ce131c0a0806f07be09b2037c1490f6a2ff41269102805f00bc01d8067005601b402d838900de075c1c382e705ca131c26580ef0122118c2308727047a16ac2ad8ffe8123233406983df1a762ada017c067005601b402d838702920c1c184846107ba00bc07781491dca131c442406f8056052426384cb1e5e425c1ec8b8680db019c01d802b098e132c077823900fe3cbc0e38ee508d630d418d912d1e9a3c545c3406780760d64015806708d6016c263814914923a2479c4067807603bc033835d18c5019e01d80ef00da016c01584cb00760d6408d806703ae1e7c1c48b6116ce0fd44884067807600ac02d8067037a0d6408d84cb01220074012806f0bb639cc2c980b3208e1e7c1c48b6b04561452059c1a709960e9c2d54091803a0094048803a80df019c01d806f004a00740de850d0123156c2b5811b1ce501be01d80ef00db0d7418e4067807600ac26583e721ee191c0e588d306e6089c1e582b703fa39ec2a58593044215c46c1405b8056131c2658d3900ce016c87b8647067d019e015803b098e019c0e381c31e1e1a12033c02b0f6a0f7c1ed405b807600ac033807f1e5e071c02d40678056132c03385db098e002c036830d0d5501b6015802500ba03bc23a4067805600ec0a487b500b70d744488c34807700ac01d81c300ce00ec0e1802b01de0c746ab82b70f6a016c77c90730a9a080202dc03b038603bc18e82b7008b07c4000403b8056132c01d8461008a1cb40a487b50612072c2ed805b038a0a3c05d81e10401016e0e2837b0401011601584610e5a118c26580ef1f160dcc18b805b008a01741c68386808b041c2118e89081a053201dc045007603bc037403b808a00ec01584c700da0114015846b0f6a132c323872d0bb600ec263800b071606340488dd312622e1a048c7b5034608a46dd84cb0bb6131c0a08011047e2e9c2148a4111162b941e880b280db1aac1c3404580da00ec16f80ef008a2e4418e404580562fac0a48332807703bc022806d0076318c143807f1e5e0f7c01584cb17d616aa01dc02b008a131c2658091003a072c0de83070bb6071432f828f0176158c2b581e1007608c444587b68123011403683dd01de0c740618091003e046c19940918f6a00aa036c02b061a019e23587b4808b00ac077804500fe071c4488f84808b0114114802b07ba132c077806715b62714036806f863611d2036c011035a2d8403788b90c8a191c579840d16d6289c1e880cb1a1d019e0158107098e03bc0a08e891af2234c84f8ec9062e093c36383ab04d9011601584c7008a2da202dc5db06060dca022d0730056041c265879b008a043c08681f4808b041c1b38d7711a6176c100402b9c3e2b441a680ef1902176c0158ecb02963bac766805b076600e40088045045235e406f89ad012201b40338e8913fa2d845b58911144e0f440da81f7081a02ce3f980b304c501160778c8100220ecc01c814b1d960d342ed802b08ae05041098187008a0d541ae82ab0f3e1a2c0c0404581de32047668ecb00da01141cf83f902f501160088b6b122226040da81f70089061e01c865b0d121a1c21e81fd194a27fc4a98605030e0afc03642138022084c206892100da3ac40fb830b1aea3a241b4868713b61e121d9c0ef029600ac85c8b6f0c8a08141d983f993b238ea1d9c39900d90d3607786471e650b6e64085da805700ac16d806d040a2f545f342db85b63f5c0338e7e86670c241f1821885b703bc7c5814a805703bc015814a8303061c5af87570f621264260402b80f201fc040801f0056019c7c586470bb60fe40c086ab069a) (ReplayFast.packedGroup 6 0x10e45f383c301d205820dfc39310ee124a0cbc82300fb099c253800f02f601f413d417d99ca0b0456683d280fb24d45268e9b00fa36fc1b9864e80e7112411c807282f7099c253800f02af25dc3e140b79dd2117a007c2271fbe11bc13d8bd50cb61c7408e800f0e8202dc0db817b1a86340460b843d02ae11220bdc2271fbe2f54237871d016e06dc1e780eb07b22db4133827b023a003c3a090eb08720dfc7eb8161037e37e421e416187320b040bd811e816f089c7ef846f04f62f5438e811d001e0dfc7eb82670cb608dc05b823906e6190421186ed01d60fb40e140b7844e3f7c2378267069a2f547eb8f7f0e3a09ec08e800f06fe1d0421c90eb2232425c11d8237126205540b08b6d213e02dc4ab4161826a192c01c8399058205f420d815b1cc5047611f826f054206dc1108f18801f089c7ef8bd508de015c38e834d1efe3f5c13d865b1262055400783cf07a606dc0728641023a305c0b08383032e0e6414882c11cc6106a0b0c2d5149904766a18a4c801f089c7ef846f17aa3f5c13d82672232196c13a8221037a04741b981a30c8203ac0b0844707da121c0078c1682c30e0c0b086ed137507fe0fe82c11f0107f65668a0d025107561608bb4838704844dd8f8c835715843fd80fe833f06ac530853a82e7051c1b982f082d7039401c82e31ab105162fd828f13f903fe66f836081bb12b4069c4691409029e4f58ea280d70bb40358efb0531010e0218f4d06b2076c053800b1ca20aa2053c0431e9a0a240b981db06b2303c14d82f9063e07ac06e8f87071608d4053835303fe00041a886bf0d6a23c40698fd91efe06ea069c5ab033e3b5c7718f1f096a25640a240a780863d3417c835901ba08d40ed8c0f05123e1c14d831f03d604442298bcf03863b6c43f800106a21bac35380a71ba6034a06ec0431e9a03fc7dd83591df205ac7e98da701ba043474284b303a903760218fbb1e9a03fc0b583591fa603745e684b3208503761ac804313c23d3407f816b1df23eec0ed8c0f05f2197c0858179072a09842d583f906b205240fe84c901b9098603485aa80db088402b80db087101967dc83590442076c39b86071c1209cc17c8ba102963f5c4658023072e0edc007830d0661010e0ed835904c209cc11082f9008601947288fb905fa0c5c191806d0656099c4b980c7142e120c09b84c914b62ac43d1432399b60192036c04303b60d64728831705fa3ee40364043808620aa030ccdb07de116c1cb83ca80870a8c4178627066a09847dc8359078a1d7c5db804300c216145a1882109363662021c335078a1d9438f87670dee0d4c77c804305fa18fc2888323080630ac4104261801620bc1518bd30af216741ba826108e60d94365834101ea0ddc3ff849b0e2511ce1ac847304c3002c1ac828f1df21cf4130900301ea252c422447384c235143fa437586b20a8c5e9847306ea0d6477c83650d961b041a080f50d9616741518579066e1c4a1bac2a306b211dc1b28f410d96177c1ba447786b20a8c5e984739ad21dc434690311a9e0cda030c28f1b4a0d941ac8ef90cee364403043d587aa0002234d0ed10f90b8e01c82e313f9094e2cd851704a507fe1ae81fe88bf0e64000445d858204a219ec243067911460058266828708842288142886b2d944c7813d14710e3e0db83db133d0d2e1c4838705da116a125c2310495026604c85f900d622ea12ec195053104ce55e8a3d02662d9a044c089086a12dc1c7407580ea3c7c87980a5062e086c12e82bf10c1097603a8f1f190a43cc10d825d038a0cdc06ac48b09460d2a03ac4d511a603c40db81c718c6029466680d500ea277a1a5c2e707110aa611a801281a303442bc857d07fe0aa219fc05d020e0cfc00586ab09462084151800b06ca1f4440f834b10010cfe17e80a5069a0cfc32a881f16961f443f4863710490cfe19f882087ab0d1c1ea436f86de20a222dc6651051002e2dc800a85b70b6c4144197832e20a2216c42d105105660ac88288083010441441e383c620a213cc27910510f5e1eb882887fb0ff441443c3878620a2107c20f10510dae1b58828879f0f3c4144013802620a2139c2731051115e4c8882884ef09dc4144401880220a2205c40b105106860d0882886470c8c4144143828620a20d8c1b11051017e02f88288147028c414426584ca20a2052c0a5105101a6034882880cb01944144209841220a200cc0191051018e031882881c7038c4144097812e20a2181c30310510bc6178882881fb03f441440db81b620a2054c0a9105111566438828835306a44144451935220a2227c577105104be0978828833b0674414444b92be20a2224ca571051110e2218828888f36bc4144035806a20a2220cd97105101ce0398828887f366c414443d8f5e20a221dc5b91b1510e654f882888532ef44144015802a20a2211cac7105110565468828882720f44144411918a20a2206d007105110264df8828880b14d441443f98b7232221b0c36110510fde648882887b731d4414435f86be20a21ecc54d10510f4e7b4882887a3210441443cb911e20a21ddc5b920fd0ece3848828876341bc41443a79cb620a21cfd0e310510e362dc873286f7111c4144379a0ae20a21b9ce1510510da62dc8aae86a73614414434d8a4620a219fd07510510cce316882886570cac414430d9826)))) (q (q (ReplayFast.packedGroup 6 0xc5c01f803d021a01c41de407386aa088a01fc32b0052052422884c702e60df410f84c9008609e40278db91b760cfc18b803f021a0ef43838a17137a2cac5988089165d01c614c887705a9013e10f8db906fa36ec0858731067e00fe18b9132807b28444b6813714b100a619581070052051c0a4803d07ba045c08c810b02e601cc027803f0705013e007865b066620840f88a5d100100fe19583dd1d76003c113865b04ce1d042648245087e0a6404a89b5194a0e5401f804f130a26241f988d6809f04dc51988e307e628b201fca6511d20fcc534403d80520cac083800f044e196c01e8267098e132403a8741029205cc0a3804f007e41cc47682750596072416083431fee01e201fc221028606f4288803e809f05240b9814706ca01f402780830442050c0de851100e22082041d07311da09d416581c905823fda027d097009e41cc47682cb0685013e21f8221028606f428882991042204c69180f70f5a013c4a2407d829205cc41540758052041c01e9097065636ec03a807304ad01e6847821680eb00a413384c9020e0e0c21c8149098e05cc0a3803d1f0a089c21f800f021a23bc087909b058a0cfc1a18b1d11fe0fd458d4073801e0cda038c81301020d6a01ec029028e052413384c9036e00f4028c24f049a009a01ec267099206dc1958511001e20840f6881e805300a401e81211ba6003c19b850a807f208424d835a807b00a41958ebb149a00f4083832b1d7600a432d90970496135407583d908ea0294525403d8052041c195800f044e196c01e8dd3212e04940db83db058207e477080ab1ed900f61958ebb149a00a6133800f00a2044401484d50cb624ac0d681130d9e00f4155840d06563b7401f8fd103960ecc0e2865b015a206c0a7802715da073419b881f10420244413405184ce003c495832b007e06b407a810706ca089c32d8051007229141a3881b0c1209fc40083250dca310441081391ca606e2028c1ff071e0f6c22e403f820e099c32d800f044e00a426a82311a46072c49581ad002a00f40848093007217ec3e5832b0766014401f8f0a80a3041c133865b001e089c01484d50462348c49581ad002a00f40848093007217ec3e5832b076604a426a892b035a005401e81090126072c160803f85ce0e0c03a8d608053003c13382270cb61314014803f0b5624ac2788e051a4500fe1338029001e24ac2628227037a084c8a14029807e00a413384c5001e089c32d8115200a291404f80a10072014420481ff036d014601c8dd3001e041c08a84c506563a8c4778ddd00a2207414c829d21c20cfc1c186fd08720d0a028cdd3001e04541958227035221ec380821313fe0d0c54c80df01de020c24d87d2807f00a4133800f044e196c132803f025229147c08641071d00fe195881b04ca11b4262800f11de24ac08382270cb60b0401c8ca50e06254c1c1803702b21122014c267098a003c47781070656089c32d80eb0222044c04986cf20d200fc01480af1036053c01c8ca50c9601cc1c1402984ce003c4778111020e044c367892b0cb6089c68a82131f060884262809320d223441958ea31d7e03ac25a8029082a426c7e888ab08ea053c1df819f056a237c2ff402981d60cac1ec8474801f089c71a82270d0e003c13380711b9600a4087810b00a2122c244845f044e196c65282c507060e04109893e80e3003c014810f00a201140078227034a0f4a007c05104ce00a4245848901ea129c00782270cb6040403c834700fa09ec1a6836500e20b0411082e7159a0f6c4638271070608340e781d903361a042fd864305e602c440083270dca1acc3d5804f027d01f61138687001e099c01481bb094e01f474d8da680fb099c014800f03763c7c41184a70912014403c81150226040424580f5037643cc7f2834908b212e403e87df17a6061c14181e880fb196c652835d0562079c381838301e6264c1af8a7d0f3901e60078267094e00a4244807900fa32943e281bb1e3e057c7f2407d80a2117a03cc0510cb6099c25380290912122c080834d08be01c601c84430e0618cc5e4839c80a3040c014c26700e23ed402884a7001e0afc622802910460bf403c817b1b7644ca03ccdb919ea4472014c07104f6311415f82671f6a0c7c02884a7001e11ec1a68c590c9e3c0411f87a11f36400c719882300f202d4528807d1ba6425c54a805911aa004406784bd0052228c047812b01f22aac34940b5a0063a1c1b0849280e3089c343882300a2003c038864f0c9a00e41cc89f5044e01e40e2800107a608442d540798cb60694125807c80e3064c4118267094e003c5d7405180a20afc3a0800f00e2362432d8227016a208c1cc800f044e196c03c807c816b28846e583d3036e0b041e3827c80f336e40d58cf502f901c602882270d0e0b943a0800f104601c40bd8cf5037501c611380ed1442372c5f38eeb05b6007c4ff84291866143a028c0511f6a2dbc5f38c4500ae065a028c00f00a2208c7c5831b17ce105c49a405184ce129c007865b04f60d341c180e90072110c09780b50c922f24319815503be005402880790b5501460078267094e09ec1c180e90072192405a865b069a2f24221863302aa077c00a82e7025e01c40cb81df06de0794028811f07723c1c15b815a80e30c447228c39126a0eb41b18071083503a6722829716de) (q (ReplayFast.packedGroup 6 0x242508053098a00bc5f48063007a34044ab4053805219740d5802d0466091417380530389018e01480091ba612840178b9117d20f646808f35004d00f607284751de60f9c204402d854600240168071014a00bc1788063046208ac06d80c9020a142a017c02d014a2af400484a10cba12d4262846d005e06ac7798133147a425c06683b1036e3dfc0f1803c80e300fc00484a100be10ac02d406b845207dc0c0826a80bf05343af8bb70cf1016e5dd882a80ab0fd426d40539f6a00640278a4d19da371c1c48387024a0484124828705720bca027cfb500720024250865d00323aec0908dd305ea0e241c3816b05d608a417684d5090e157411e82bc807f0064417403d80222af45c98b3516f606cc49d402fa1e6369c285402d805a040c00484a10992131c016810d021616ac383848921663bdc251865d021e00041cc802f02f20e1a017c92d005e00f451a813d131500f61fa88dd1236245404488e6805f27145138b6316ba02245b0402d80121324250865d005a00fc0a3818f0002353c1cc89ed00121324016803f007900b600484c9005a00bc0c783d4805f00bc01680290012131c26484a1094619747da805f1b12014c02783891eba07d46a885ab02360112029c03907820c4c2d5404f809e24e2017c02d0046007c00484c70992128425183e900a600e47da805500b643e402f8f5d1b7200ba02fd0b51d122d6c5b083f116cd016e00484a1094619742498cdb175224e4898838680ab1974725809d05260312029c02d003e002426484a100a6392c00185ab009a046c7dc845e80a70024264802d007b00f4027cdd30b5500f600484c909c200a2016c009098e06fc1f08aeb001206fc1d183e109421c1c01484c7099219740168d4f00020e647ca81f0805b0efc012801f0232046c01e90b703d60d742c98c350ff61b9c0168b75122d00b64408053005a013c02d869e80a70fd4535404f910200b434f86a71e36249c4e483fb139500f649089d3114229d4008873b01162b1406b83f512661a62014c009098e13240318029007a353c0218149028e046c2d581bf007e0f840db8f25087d00fe69d8f7d092500f6014803d0012132425084a30292051c202843f036e10241148bb904823bd449c403d8052002426484a1094619740df81470b56374c08d8001008a0e6421c89ed005f0e2449c40298206002408684c90b560024014810f0216131c264806309421c1c017803d0f6a0eac13181b7150a071201ec00d004a0e8c0bb81c5021e3e445f682871aad00be00484a12166131c26484a30cba10e406a879f0166207a014c009021a132401483a507c20ea400f802308aa06dc21f8e63021e3c940b680fc8053002408684c90b55002632e803f1eb205240a38f53000a00f40278055001210cc159833b084e34ac5e08c1105a20e6402982990ac2043c086841f080a109427d81690f6a0b7c18e846100d60ef2004c055009e00a401f8f59000a3b1c00481471c96017c26682df03420e24017405f9ea60154027803f1eb2001479d802b07ba017c248810f016d01560278029007e3d640028ec71ea6051c7dc87610206069c24784910bf215a42b0805f05860b7c0d08e57071606c40c48a88809f00fc7ac80051d8e00240278fb102060152027c03f007a00a47ac80051d8e3d4c0a48071083a01cc1c383891ebe0644027833b1eca059c0b78e19216e07d44454073807e00ac7ac80051d8e00240178ba11c960a34177846103121ed2038c03f1eb20014763800902921334038802f1c960da47204071807e00a47ac80051d8e0e1c1c48f5f032201c4027c399038a0004105810f009d01c67ac803f00520e1c1c481911ebe00147638f6502ce0bfc21b849103e210ba014c03f1eb20064103805d0d76012c0148feb021a00041cc8a1b03e100f601f803d003201740258f37183e133201ec03f1eb200240a4803d1c9600d4231889706d21332035c78302fe0a1201ecf5900d6353c01f807107320a2c0028ec71ea601cc01e8ee90f820b1c085816f1306091a039c06b1a9e00fc03883991eb2001476384cb1b120e1c0174071800201ae01f8f59000a3b1c004810f193e015672585f680a70ebc5e08f59084e0acc12c825c807f00fc1d78f5317823d6426984d108c6119414c8053014605a41bc4053807e13442328bc11eb20acc1d7846306760a642138195083e134c1f18cdf0806327c07a8009051a3ec47fc865d0faa0eec789859f071a43d43b6801106ca0bb40358347086e15ec0a88053101207cc7db825b0aa61f22029c51704a6265c06882dc807f3d64002803f00aa01dc269403f807e086a027c437092100fe7ac80091d82134201ec02b099900a635d84a3021e134200dc2a3104220ac00d80290c1a1d0440f87e90c5607ea014c57905761eaa00dc05d104220ac41182a30c1a330200cc32b00520df410f8451007a004c19f801b014a00fc00c86450c8e2dbc078909f098a439c0db401b80520df401e84510656010c00d804f21d61c6c62480c709aa04840018f0a809f004c1be8317067e120a00dc21f06fa0cac11380571772443c02c801f003a006c00381af089500fe548803f12da344c0298a590256284201fc12d026229646248a10807b041c014845106fa087c1958227028e05246dd8db9098e13240b9843f008609e40278073067e) (ReplayFast.packedGroup 6 0x6ac5268445126a01cc74d8e9d017a089202bc00f00c2014c77e4021801e014c022803b00c219740048823038a01640d582e707121e7c02b8cf50042039c2eb4059801e0024526806305e9014e00780450076018432e80091046040c080848b038a0b9c1c4879f00b2019c0a0404580c20114081810f08bd0116007806100120694022811b1dfa16ac1f58f93081101160008bb3073100ee030803b008a304401d8d5b00ea208a022c103021e042c0008f590732014c022403b801e018432e800900ca43d410d803b020602641c4806b18b600e40e2403b80ca086c411803b1d360394610403b801e018441180790076019410d90f50cba002403684950ac215a403e8c21082e00941678b3701023c9c2b6838900d60712040c00f216a0bf203ecf330e3a06f203cc0650436002403c80e507b211e203cc00f00c21d4c032821b21ea1974004882318423a6c0368495012e15cc00f801d06960b3c0098b3705fa0bac0ab844d05320c1c1db406d8cba17e42138d5880cb018432e8009104601b484b80ff00ca080c24a85f9084e057403ac97717390196032882280db208c4b080659a023c7c4ee4061801e12bc1d0404f8ed21a3c3af8bb70ece1b742618041801e20ba01ecfb900350066134804f1b86010c401400f8546002400c88230012003c24e806100ca0d3403e8019008206742bf81f1001201b4007865b0cd200043af820518a200f4210847f104101960048061069a1f8403e827b06ca127403a80650102200203ac009001e19dc3a0819d00ea01e43c68c730fd9020679e808080cb0024007806500f101f6004806100da09ec007849d00360dfc03e88210fa21e2412a87aa80fb004c1bd8fc680c30024007849d00c2208400d878903a231143d5406180c220aa03cc009001e200a030c60d093a018467c85f310010186004800f104101266e380c1113500ae00480f1005601242378f2900320044300404980123b6403c81b700da071c204807d0c8a01242d5807b21fe3bf40304079801203c40414049801203c403c804901070f8c23884c50859012603c807d00da012203ec00901e20f7c23882771efd01260048ed9036e071c03c864501e216ac03d8701009229dc08a811121fe3b9403b800100c20554169839880f300240788ed917222fa47948475036e0f7c40e85ab0e02012453b81150222030a03bcd4f005901ce17e8317152e02ec5984071992a09a2036c0090032003c255826680cb09a439c87d280c3090c254405d829205ca027c34f04d100b6004804f04f612cc02e8bd515a200b475180e5064222b202ec27b0966197c0528b6500aa0514751834514de0f3409d898e80ab12cc21a8a1f1e3e00dc0c6404f8012013c00c80a509662e8a027c00922322f5402780a70ede03947938054809f12ac5688bd512460cf2016c8731a02037200ac01509a9006e00480430036013c00c8035014a00b40ed800906b209cc17c80c700da01c41c58776809f006c02181db00120d641398221009e099c22b822704f60d3403980bf053e3aa402e83c900c901760278009044e076c1ac827300e602fc00d82f900ba1b5c0cc405d80ba1cdc021804f0012099c113845703b60d641398073017e088414f820f04f604742558cdd18520e6c664405d8086013c004822703b60d641398073017e088414f820f064609ec2fd833919960db2027c01b03b600241ac82730086013c2fd84af00ba018427e8d0118b2244c10a80d280c3006c02782890012076c1ac827304421cf40fb830b06a6113c024806080bb00240ed835904e60be436b8fd703b600241ac827300da01c41c580d2809f002403890588037076c004835904e6010c17c865f051e3be40b2805700ba090c00d80771fae01e44f58467041a075c4798417009d01e62588ec1045d01de004827300ee12a200dc00900ba010c0ed835904e63be402b81651e820c3c00d40778c9e0dcc10080b880bb0d6477c804302ca00b41fe804303b60d64139804b149200d414782f911223b0418282f28097080423582f08037090c0a584af05f5002e27b8294801301dc03c805d00120cdc005801b1042207c41390550b66155a005c0790016200200dc05d103e101c00d807900ba012c03e80f7036901f60048d6d055e1444575883e8037002419b807900160a8c415801b0876180a02ec05d00f30d5c004c00900ef064c77186e680130024017840707fe207c3d58c3719e21dd40c28826801300244174075868620bc13d836501022002004c4a3001101ce1e8902907b501c60fb83590cbe0b9c6f58ef903b609cc021844100da0e9c104405f8802010a02dc27712f901561ec847080a700341da404f982e06da01fc4d31d4e135201ec03903061822017c4a10011005600a82f0805b051c0a4804302e622441b984cb03ae06da008c029005a00fc00484a1005e00f402a83470022013c6248d890546017c02d401180121284016803d1d7600bc1d980530032004417a81d500c701ac1c44011807a00242508c8b09163aec01783b309aa00b401f865d003212d40ea81eb05ce03544ce8011146d015675d80010246312407d8398807b014c004802d190a0064526865d01aa07142448512805f014c016800909421974262802f17d2019c01e8a4d21e6450402a80d50e01004659180d9002208b40fe40538052))) (q (q (ReplayFast.packedGroup 5 0x4785804d0292135400580130822371c00783f700ea00ac055811121b2134a015c00908220fdc005828700320d1c50782cd01c600ac17b88b905c5003e0048001001600f401a800f0126004c016805c801f0024000803d006a00641a3800b00ca1f140048001014a00d46e987770052003a01ec00b007701cc0404021801201cc1aa876b07ae1cc200cc00b083200844158801054618342c28019211e19ac3af8bb700761e5c047403b8e2a0102010c04100120004010803b014a00d44108163103d00ee04d800a8043002c7da8801001200040058021006a0dc401d80a9007a000400480a50e9a160433d81d30f1100f62c0865303720cb419790510b4e074c18c403b801200040058fb5014a00d4031808d116a00ec15281b905ae0cb201dc585010e412433d4021800200247da80a506ba0244010400b80161f4200bc07500c6005a010c07500c62cea00cc00900220002005c0410016207c1518001005e002c01086270076169c00c872b1005006600085a7053600bc31c80190c4e1844021878d0b0e177201dc00b0042189c32986110c72169c2f587730ee21b7c346803b0d2a2bc42ee85510a9e200414182a708fa0ca201dcbc500861e22010c001004200ec41b8217005e2f2c422403b8012000401a81b900222f2c418402180120004029803500b1002e00080090866004402b829b001618542c28caf011e10b431885a700321772005c00900020044022833700de06e2000c009004200ec030865d104601ac0058103091600f41cc81c500020b9c102810f00ea018c4a08098807b01840058103007601ac213865d081e020c044805516cd002e010803b00d60184213865d00da002c01c840f0502020c6948cec8017008441182a30326002c41182a30326013c6d4400b873201fc01e800a80ff1f840278cf880db0024030803b00d6008403f814b17ce3f5c01180e10c9e279411f8cdd00d901fe0048061034a01fc1b0806c813301d40318b66812f026c3ad400b801209b412f861b073e084c005864b02a60ab4746817480e70024144801306aa08d4039401b8512400c00d4055866e064c0048010801f003c02a4095801e0d2a049c00f07c90246007840a811f003c424408b801e07ba044c00f1d11020e00785128103003c4dc407d801e1d5203cc00f06cd01d6007879e80e7003c6a3406d801e3bf2035c00f0961019e007838480cb003c1c34063801e0e2202cc00f10d5015e00784b280a7003c41d4045801e0b8201dc19317450086007882300c200ec25880211f6a34cc1c38e8916ce12740ee4021801e018401d84b1084e19740048823008a014c010804300ae) (ReplayFast.packedGroup 4 0x3e14143876b059a23bc84d4007801200641a3800306a6002c02a801b013100160048001000600641a3800b000a072c003821d02e20b7c3da8f5a800f002400c83470016001403481f0800b00240008019068e000c208840d001600141448287000e01f400883371429001e004803907622f242d540058012000400c83470006104420681b706c2002c1c88005006a012c13681e307621ed400a8e1b058e05dc60b84d3001a3eac2184005801200040db800b00320d1c1c88003000a0f643da8013000e021409280370d9e00bc5f4400f80e20062003c391004e068c05682c8800b000400481b7001600641a3839109aa051c0a48c610b56000e004800100320d1c005800f1fa6000c02f805513c20b7c21c809880070024000800b00320d1c0078fd3050e00747c6807b062a001c00280030062301416f8f25087e05dc1d48beb03761184024401d80020024005801d006600c43988047000a371c00c8347001e3f4c143802b005a072c16f830906020bba016c009000200740238005001600641a3800f1fa60a1c18181b7080a01441c881771cfa2fac26a402b800200240058019068e3f4c031822904a2062c51182df06d5007600080091b8e003c00c834700163c2c0268411003e00740a480130056018c04a822905b2016c209402b8012)) (q (ReplayFast.packedGroup 3 0x140018019068e002c00681e1039613d4034800f015a40bc16f835f062a070409a828700fa01e40338f66801b00240008007000a00641a3800b001a003c056835f002213541d990730f6a042c02e81c90042005c065401180120004002800d001600641a38007001e02b41af8003002200d4052807707ba049401f805b00f2019c5b3401180120004005800d000600442d583371a7623244d3803a801f000454287b51f01003600182190012000400f8023000e0014792843f004a09d4025801900161354014800d02160cdc0108a710116003c07b809705d100360008009001600a40038005000600641a381271f22) (ReplayFast.packedGroup 0 0x8009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24699 : (runProg 6 (evenMask 217) (s24699,get4 s24699 0) p24699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h79 h96 h102 h103 h106 h110 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4429 u32 32) u42 42) u96 96) u106 106)
  have u66 := (R (R (R (R Z4430 u32 32) u42 42) u96 96) u106 106)
  have u3 := (R (R (R (R Z4431 u32 32) u42 42) u96 96) u106 106)
  have u67 := (R (R (R (R Z4432 u32 32) u42 42) u96 96) u106 106)
  have u38 := (R (R (R (R (R Z5588 u32 32) u42 42) u96 96) u102 102) u106 106)
  have u39 := (R (R (R (R (R Z5598 u32 32) u42 42) u96 96) u103 103) u106 106)
  have u37 := (R u53 (R u39 (R u38 Z1874 38) 39) 53)
  have good : Claims4 f s24699 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5511 u32 32) u42 42) u96 96) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,Z7229,Z1103,Z1103⟩,(R (R u39 (R Z2003 u37 37) 39) u47 47),(R u121 Z2941 121)⟩,⟨⟨(R u68 Z378 68),Z5838,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),(R (R Z7422 u64 64) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2318 u47 47),(R Z3237 u47 47)⟩,⟨⟨(R u78 Z634 78),Z6831,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1409,(R Z7657 u47 47),Z1409,Z1409⟩,Z2634,Z3686⟩,⟨⟨Z935,(R (R Z7008 u64 64) u128 128),Z935,Z935⟩,⟨Z1597,(R Z7823 u110 110),Z1597,Z1597⟩,(R u53 (R u38 Z2759 38) 53),(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R (R Z5609 u32 32) u42 42) u96 96) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,Z7260,Z1125,Z1125⟩,Z2083,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z431 65),Z6326,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,(R Z7458 u47 47),Z1302,Z1302⟩,Z2428,Z3376⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z6883 u64 64) u128 128),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1450,Z7699,Z1450,Z1450⟩,Z2684,Z3756⟩,⟨⟨(R Z969 u67 67),(R (R Z7052 u64 64) u128 128),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1736 u2 2) u42 42),(R (R Z7849 u47 47) u110 110),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,(R u53 Z2810 53),(R (R Z5154 u42 42) u106 106)⟩⟩,⟨⟨⟨Z225,(R (R Z5627 u32 32) u96 96),Z225,Z225⟩,⟨Z1164,(R (R (R Z7291 u47 47) u64 64) u128 128),Z1164,Z1164⟩,Z2219,Z3092⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z6670 u64 64) u128 128),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1330,(R (R (R Z7487 u47 47) u64 64) u128 128),Z1330,Z1330⟩,(R (R Z2477 u47 47) u64 64),Z3505⟩,⟨⟨Z758,Z6924,Z758,Z758⟩,⟨Z1497,(R Z7744 u110 110),Z1497,Z1497⟩,Z2713,Z3823⟩,⟨⟨(R u68 Z1008 68),Z7132,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u4 Z1822 4),(R Z2881 u64 64),Z5299⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5645 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R Z7367 u47 47),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2273,Z3158⟩,⟨⟨(R u68 Z577 68),Z6756,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1369,(R (R Z7561 u47 47) u110 110),Z1369,Z1369⟩,(R u121 (R u117 Z2551 117) 121),Z3593⟩,⟨⟨(R Z885 u2 2),(R (R Z6970 u64 64) u128 128),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u78 Z1546 78),(R (R Z7786 u64 64) u128 128),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u117 Z2740 117),Z3874⟩,⟨⟨(R u117 Z1064 117),(R Z7185 u47 47),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u68 Z1860 68),(R u57 Z2916 57),(R (R Z5376 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5516 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,Z7238,Z1110,Z1110⟩,(R u39 Z2038 39),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u1 Z389 1),Z6078,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z7431 u47 47),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2334,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z651 u79 79),Z6843,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1423,(R (R Z7672 u64 64) u128 128),Z1423,Z1423⟩,Z2649,Z3726⟩,⟨⟨Z945,(R Z7023 u110 110),Z945,Z945⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z7832 u64 64) u128 128),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 (R u38 Z2763 38) 53),(R (R (R (R Z5117 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z5613 u32 32) u42 42) u96 96) u106 106),Z175,Z175⟩,⟨Z1129,Z7265,Z1129,Z1129⟩,(R u121 Z2123 121),(R u57 Z3001 57)⟩,⟨⟨(R u78 Z467 78),(R (R Z6400 u64 64) u128 128),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1313,(R (R Z7467 u64 64) u128 128),Z1313,Z1313⟩,(R Z2448 u103 103),Z3417⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z6901,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1472,(R (R Z7711 u64 64) u128 128),Z1472,Z1472⟩,Z2694,Z3775⟩,⟨⟨(R u4 Z978 4),Z7070,(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R (R Z1763 u66 66) u102 102) u106 106),(R u53 Z2821 53),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5631 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1172,Z7299,Z1172,Z1172⟩,Z2228,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z546,(R (R (R Z6700 u64 64) u110 110) u128 128),Z546,Z546⟩,⟨Z1337,(R Z7508 u110 110),Z1337,Z1337⟩,Z2489,Z3546⟩,⟨⟨(R u78 Z799 78),(R (R Z6931 u64 64) u128 128),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1505,Z7754,Z1505,Z1505⟩,Z2717,Z3829⟩,⟨⟨(R u68 Z1015 68),(R (R Z7157 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u4 Z1831 4),Z2895,Z5306⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5650 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1211,(R Z7384 u110 110),Z1211,Z1211⟩,Z2278,(R Z3182 u64 64)⟩,⟨⟨(R u68 Z586 68),(R Z6775 u110 110),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1375,(R (R Z7577 u64 64) u128 128),Z1375,Z1375⟩,Z2582,Z3599⟩,⟨⟨Z894,(R (R Z6981 u64 64) u128 128),Z894,Z894⟩,⟨(R u15 Z1565 15),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2744 117),Z3878⟩,⟨⟨Z1070,Z7192,Z1070,Z1070⟩,Z1865,(R u57 Z2921 57),(R (R (R (R Z5433 u32 32) u42 42) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5520 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,(R Z7244 u110 110),Z1116,Z1116⟩,Z2073,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z6168 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z7440 u110 110),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2345 u110 110),Z3341⟩,⟨⟨(R u78 Z683 78),(R (R Z6855 u64 64) u128 128),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1435,(R (R Z7681 u64 64) u128 128),Z1435,Z1435⟩,Z2666,Z3732⟩,⟨⟨Z954,(R (R (R Z7033 u64 64) u110 110) u128 128),Z954,Z954⟩,⟨(R u65 Z1689 65),(R Z7838 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2784 117),(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5617 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,(R (R Z7277 u64 64) u128 128),Z1146,Z1146⟩,(R Z2131 u106 106),(R u57 Z3011 57)⟩,⟨⟨Z493,(R (R Z6532 u64 64) u128 128),Z493,Z493⟩,⟨Z1319,(R Z7475 u110 110),Z1319,Z1319⟩,(R (R Z2452 u79 79) u103 103),Z3441⟩,⟨⟨(R u15 Z710 15),Z6908,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1476,(R (R Z7726 u64 64) u128 128),Z1476,Z1476⟩,Z2701,Z3786⟩,⟨⟨(R u4 Z986 4),(R (R Z7081 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1799,(R u117 Z2836 117),(R (R Z5240 u32 32) u96 96)⟩⟩,⟨⟨⟨Z310,(R (R Z5636 u32 32) u96 96),Z310,Z310⟩,⟨Z1178,(R (R Z7306 u64 64) u128 128),Z1178,Z1178⟩,(R Z2239 u123 123),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z555 4),Z6716,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1341,Z7525,Z1341,Z1341⟩,(R (R Z2503 u110 110) u128 128),Z3563⟩,⟨⟨(R u65 Z843 65),Z6938,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z7762 u64 64) u128 128),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u53 Z2725 53),Z3840⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u4 Z1837 4),Z2904,(R (R (R (R Z5342 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R Z5761 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1221,(R (R (R Z7394 u64 64) u110 110) u128 128),Z1221,Z1221⟩,(R Z2290 u106 106),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u68 Z592 68),(R Z6789 u110 110),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1390 u123 123),Z7599,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2600,Z3637⟩,⟨⟨Z901,Z6990,Z901,Z901⟩,⟨(R u15 Z1569 15),(R (R Z7802 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u117 Z2750 117),Z3882⟩,⟨⟨Z1082,Z7197,Z1082,Z1082⟩,(R u38 Z1935 38),(R u57 Z2928 57),(R (R Z5438 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5547 u42 42) u106 106),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1121,(R Z7253 u110 110),Z1121,Z1121⟩,(R (R Z2079 u102 102) u103 103),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z6232 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,(R Z7449 u110 110),Z1282,Z1282⟩,Z2351,Z3355⟩,⟨⟨(R u78 Z690 78),(R Z6874 u110 110),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1443 u96 96),(R (R Z7687 u64 64) u128 128),(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2677,Z3738⟩,⟨⟨(R Z964 u67 67),Z7038,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u65 Z1700 65),(R (R Z7843 u47 47) u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2806,(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5623 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R (R Z7287 u47 47) u110 110),Z1158,Z1158⟩,(R Z2212 u47 47),Z3052⟩,⟨⟨Z523,(R (R Z6600 u64 64) u128 128),Z523,Z523⟩,⟨Z1326,(R (R Z7483 u47 47) u110 110),Z1326,Z1326⟩,Z2467,Z3472⟩,⟨⟨(R u15 Z717 15),(R (R Z6916 u64 64) u128 128),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1485,(R (R Z7732 u64 64) u128 128),Z1485,Z1485⟩,Z2706,Z3799⟩,⟨⟨(R u68 Z999 68),(R (R Z7117 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z1815 u67 67),Z2859,(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),(R (R Z5640 u32 32) u96 96),(R (R (R Z333 u67 67) u79 79) u103 103),(R (R (R Z333 u67 67) u79 79) u103 103)⟩,⟨Z1182,(R Z7349 u110 110),Z1182,Z1182⟩,Z2248,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z563 4),(R Z6728 u47 47),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1358,(R Z7535 u110 110),Z1358,Z1358⟩,(R u57 (R u53 Z2518 53) 57),Z3585⟩,⟨⟨(R u65 Z854 65),(R (R Z6945 u64 64) u128 128),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u78 Z1534 78),(R (R Z7768 u64 64) u128 128),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 (R Z2736 u37 37) 53),Z3861⟩,⟨⟨(R u117 Z1056 117),Z7179,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u68 Z1853 68),(R Z2909 u128 128),(R (R Z5348 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z371 68),(R (R Z5776 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1232 u96 96),Z7401,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2294 u106 106),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z624 u14 14),Z6823,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1394,(R (R (R Z7629 u64 64) u110 110) u128 128),Z1394,Z1394⟩,Z2608,Z3680⟩,⟨⟨(R Z914 u66 66),(R (R Z7000 u64 64) u128 128),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u15 Z1573 15),(R (R Z7812 u47 47) u110 110),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2755 53),Z3886⟩,⟨⟨Z1093,Z7204,Z1093,Z1093⟩,(R u38 (R Z1948 u37 37) 38),(R u121 Z2933 121),(R (R Z5442 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5513 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,(R Z7234 u110 110),Z1104,Z1104⟩,Z2030,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z6028 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),Z7425,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2319 u37 37) u47 47),Z3257⟩,⟨⟨(R u78 Z635 78),Z6833,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1415 u32 32),(R (R Z7659 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2639,Z3719⟩,⟨⟨(R Z938 u3 3),Z7009,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z7826 u64 64) u128 128),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u53 Z2760 53),Z5083⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R (R Z5610 u32 32) u42 42) u96 96) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R Z7261 u110 110),Z1126,Z1126⟩,(R u57 Z2095 57),(R u121 Z2981 121)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z6346 u64 64) u128 128),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1305,(R (R Z7460 u64 64) u128 128),Z1305,Z1305⟩,Z2430,Z3412⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z6889,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1469,(R (R Z7704 u64 64) u128 128),Z1469,Z1469⟩,Z2691,Z3758⟩,⟨⟨Z970,Z7056,Z970,Z970⟩,⟨Z1741,(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),Z1741,Z1741⟩,(R u53 Z2817 53),Z5185⟩⟩,⟨⟨⟨Z228,(R (R Z5628 u32 32) u96 96),Z228,Z228⟩,⟨Z1165,(R (R Z7292 u64 64) u128 128),Z1165,Z1165⟩,Z2220,Z3093⟩,⟨⟨(R Z543 u67 67),(R (R Z6672 u64 64) u128 128),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1331,(R (R Z7488 u64 64) u128 128),Z1331,Z1331⟩,(R (R Z2478 u47 47) u64 64),Z3530⟩,⟨⟨(R u15 Z765 15),Z6926,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1498,Z7746,Z1498,Z1498⟩,Z2714,Z3826⟩,⟨⟨(R u68 Z1010 68),(R (R Z7136 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u4 Z1825 4),(R Z2883 u64 64),Z5300⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5647 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1205,(R (R Z7369 u64 64) u128 128),Z1205,Z1205⟩,Z2274,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z6760 u110 110),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1370,(R (R (R Z7563 u64 64) u110 110) u128 128),Z1370,Z1370⟩,Z2560,Z3594⟩,⟨⟨(R Z887 u2 2),Z6973,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R Z1548 u96 96),(R (R Z7790 u64 64) u128 128),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u117 Z2741 117),Z3875⟩,⟨⟨(R u117 Z1065 117),(R (R Z7187 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u68 Z1862 68),(R u57 Z2917 57),(R (R Z5379 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5517 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z7240,Z1113,Z1113⟩,(R u38 Z2044 38),Z2946⟩,⟨⟨(R u1 Z392 1),(R (R Z6098 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z7433 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2336,(R Z3263 u123 123)⟩,⟨⟨(R u78 Z679 78),(R Z6844 u110 110),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1424,(R Z7675 u47 47),Z1424,Z1424⟩,(R Z2660 u123 123),Z3727⟩,⟨⟨Z948,(R (R Z7026 u64 64) u128 128),Z948,Z948⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z7833 u110 110),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u117 Z2780 117),(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R (R Z5614 u32 32) u42 42) u96 96) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,Z7266,Z1134,Z1134⟩,(R u121 Z2125 121),(R u57 Z3002 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z6448 u64 64) u128 128),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1315,Z7468,Z1315,Z1315⟩,(R (R Z2449 u79 79) u103 103),Z3418⟩,⟨⟨(R u15 Z706 15),Z6902,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1473,(R (R Z7717 u64 64) u128 128),Z1473,Z1473⟩,Z2697,Z3776⟩,⟨⟨(R u4 Z980 4),Z7071,(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R (R Z1764 u66 66) u102 102) u106 106),(R u53 (R u39 Z2822 39) 53),(R (R (R (R Z5237 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z5632 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1175,Z7301,Z1175,Z1175⟩,Z2233,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R (R Z7511 u64 64) u128 128),Z1338,Z1338⟩,Z2498,Z3547⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6934,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1507,Z7757,Z1507,Z1507⟩,Z2718,Z3830⟩,⟨⟨(R u68 Z1016 68),(R (R Z7162 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u4 Z1833 4),Z2897,Z5309⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5651 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1212,(R (R Z7387 u64 64) u128 128),Z1212,Z1212⟩,Z2285,Z3183⟩,⟨⟨(R u68 Z587 68),Z6781,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1379,Z7582,Z1379,Z1379⟩,Z2585,Z3601⟩,⟨⟨Z895,Z6982,Z895,Z895⟩,⟨Z1566,(R (R Z7796 u64 64) u128 128),Z1566,Z1566⟩,(R u117 Z2745 117),Z3879⟩,⟨⟨Z1076,Z7193,Z1076,Z1076⟩,(R u117 Z1914 117),(R u57 Z2922 57),(R (R Z5434 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5542 u42 42) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,(R Z7245 u47 47),Z1117,Z1117⟩,Z2076,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z418 65),Z6174,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z7441 u47 47),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2346 u110 110),Z3351⟩,⟨⟨(R u78 Z684 78),(R (R Z6862 u64 64) u128 128),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1436,(R (R Z7682 u47 47) u110 110),Z1436,Z1436⟩,Z2667,Z3733⟩,⟨⟨Z956,(R Z7034 u47 47),Z956,Z956⟩,⟨(R u65 Z1692 65),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2786 117),(R (R Z5122 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5619 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R Z7279 u110 110),Z1155,Z1155⟩,Z2189,(R u57 Z3012 57)⟩,⟨⟨(R u15 Z499 15),(R (R Z6568 u64 64) u128 128),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1320,(R (R Z7478 u64 64) u128 128),Z1320,Z1320⟩,(R (R Z2453 u79 79) u103 103),Z3465⟩,⟨⟨(R u15 Z711 15),Z6909,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1478,(R (R Z7727 u47 47) u110 110),Z1478,Z1478⟩,Z2703,Z3787⟩,⟨⟨(R u4 Z987 4),Z7089,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1805,(R u117 Z2843 117),(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z5637 u32 32) u96 96),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1179,(R (R Z7331 u64 64) u128 128),Z1179,Z1179⟩,(R Z2240 u123 123),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z557 4),Z6719,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1346,(R Z7527 u110 110),Z1346,Z1346⟩,(R (R Z2504 u110 110) u128 128),Z3566⟩,⟨⟨(R u65 Z845 65),Z6940,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1531,(R Z7764 u110 110),Z1531,Z1531⟩,(R u53 Z2726 53),Z3854⟩,⟨⟨(R u53 Z1032 53),(R (R Z7172 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u4 Z1838 4),(R Z2906 u128 128),(R (R Z5344 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z365 68),(R (R Z5762 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1224,(R (R (R Z7396 u47 47) u64 64) u128 128),Z1224,Z1224⟩,(R Z2291 u106 106),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z595,(R Z6790 u47 47),Z595,Z595⟩,⟨(R Z1391 u123 123),(R (R Z7604 u64 64) u128 128),(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z2601,Z3641⟩,⟨⟨Z908,(R (R Z6991 u64 64) u128 128),Z908,Z908⟩,⟨(R u15 Z1570 15),(R Z7804 u110 110),(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u117 Z2751 117),Z3883⟩,⟨⟨Z1087,(R Z7198 u110 110),Z1087,Z1087⟩,(R u38 Z1937 38),(R u57 Z2929 57),(R (R Z5439 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z5548 u42 42) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,(R Z7254 u47 47),Z1122,Z1122⟩,(R (R Z2080 u102 102) u103 103),(R u121 Z2974 121)⟩,⟨⟨(R u65 Z427 65),Z6270,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z7450 u47 47),Z1288,Z1288⟩,(R u38 Z2356 38),Z3357⟩,⟨⟨(R u78 Z692 78),(R (R Z6877 u64 64) u128 128),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1445 u96 96),Z7691,(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2680,Z3739⟩,⟨⟨(R Z966 u67 67),Z7042,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u65 Z1703 65),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2807 53),(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5624 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R Z7288 u110 110),Z1160,Z1160⟩,(R Z2215 u47 47),Z3072⟩,⟨⟨Z529,(R (R Z6626 u64 64) u128 128),Z529,Z529⟩,⟨Z1327,(R Z7484 u110 110),Z1327,Z1327⟩,Z2469,Z3493⟩,⟨⟨(R u15 Z719 15),Z6917,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1487,(R Z7737 u110 110),Z1487,Z1487⟩,Z2707,Z3801⟩,⟨⟨(R u68 Z1002 68),Z7122,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z1816 u67 67) u103 103),Z2866,(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,(R (R Z5641 u32 32) u96 96),Z334,Z334⟩,⟨Z1186,(R (R Z7352 u64 64) u128 128),Z1186,Z1186⟩,(R Z2264 u42 42),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z6730 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1363,(R (R Z7538 u64 64) u128 128),Z1363,Z1363⟩,(R u121 (R u117 Z2538 117) 121),Z3586⟩,⟨⟨Z859,Z6949,Z859,Z859⟩,⟨(R u78 Z1536 78),(R (R Z7775 u64 64) u128 128),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u117 Z2737 117),Z3866⟩,⟨⟨(R u117 Z1058 117),Z7180,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u68 Z1854 68),(R Z2910 u128 128),(R (R Z5349 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z372 68),(R (R Z5781 u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1233 u96 96),(R Z7407 u110 110),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2295,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z631 78),(R Z6825 u110 110),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1397,(R (R Z7632 u64 64) u128 128),Z1397,Z1397⟩,Z2609,Z3682⟩,⟨⟨(R Z915 u66 66),Z7004,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1590,(R (R (R Z7814 u64 64) u110 110) u128 128),Z1590,Z1590⟩,(R u53 (R u38 Z2756 38) 53),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z1095,Z7205,Z1095,Z1095⟩,(R u39 Z1984 39),(R u121 Z2934 121),(R (R Z5469 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5514 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z7235 u47 47),Z1105,Z1105⟩,(R u39 (R u38 Z2032 38) 39),(R u121 Z2943 121)⟩,⟨⟨Z384,Z6034,Z384,Z384⟩,⟨(R u57 Z1248 57),Z7428,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2321 u37 37) u47 47),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z644,(R Z6835 u110 110),Z644,Z644⟩,⟨(R Z1419 u32 32),(R (R Z7666 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2645,Z3721⟩,⟨⟨(R Z940 u3 3),(R Z7012 u110 110),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1601 u96 96),(R (R Z7827 u47 47) u110 110),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 (R u38 Z2761 38) 53),(R (R Z5089 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R (R Z5611 u32 32) u42 42) u96 96) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,(R Z7262 u47 47),Z1127,Z1127⟩,(R u57 Z2102 57),(R Z2998 u106 106)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R Z6348 u64 64) u128 128),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1310,Z7462,Z1310,Z1310⟩,Z2433,Z3413⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z6891,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1470,Z7706,Z1470,Z1470⟩,Z2692,Z3762⟩,⟨⟨(R u4 Z973 4),(R (R Z7067 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z7851 u64 64) u110 110) u128 128),(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,(R u53 (R u39 Z2818 39) 53),(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z5629 u32 32) u96 96),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1166,Z7297,Z1166,Z1166⟩,Z2222,Z3094⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z6688 u64 64) u128 128),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1335,Z7490,Z1335,Z1335⟩,Z2485,Z3531⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z6928 u110 110),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1499,(R (R Z7747 u64 64) u128 128),Z1499,Z1499⟩,Z2715,Z3827⟩,⟨⟨(R u68 Z1012 68),(R (R Z7144 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u4 Z1827 4),Z2891,Z5303⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5648 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),(R Z7373 u110 110),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2275,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z581 68),(R Z6761 u47 47),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1372,(R (R (R Z7565 u47 47) u64 64) u128 128),Z1372,Z1372⟩,Z2576,Z3595⟩,⟨⟨(R Z888 u2 2),(R Z6978 u110 110),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1553,(R (R Z7791 u47 47) u110 110),Z1553,Z1553⟩,(R u117 Z2742 117),Z3876⟩,⟨⟨(R u117 Z1067 117),Z7190,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u68 Z1863 68),(R u57 Z2918 57),(R (R Z5380 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5518 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z7242,Z1114,Z1114⟩,(R u38 Z2046 38),(R u57 Z2947 57)⟩,⟨⟨(R u1 Z396 1),(R (R Z6100 u64 64) u128 128),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),Z7434,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2342 u110 110),Z3331⟩,⟨⟨(R u78 Z680 78),Z6846,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1429,(R (R Z7677 u64 64) u128 128),Z1429,Z1429⟩,(R Z2661 u123 123),Z3729⟩,⟨⟨Z950,(R (R Z7030 u64 64) u128 128),Z950,Z950⟩,⟨(R Z1605 u79 79),(R (R Z7836 u64 64) u128 128),(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R u117 Z2781 117),(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R (R Z5615 u32 32) u42 42) u96 96) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R Z7268 u110 110),Z1135,Z1135⟩,(R u121 Z2126 121),(R u57 Z3003 57)⟩,⟨⟨(R u78 Z478 78),(R (R Z6490 u64 64) u128 128),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1316,Z7469,Z1316,Z1316⟩,(R Z2450 u79 79),Z3420⟩,⟨⟨(R u15 Z707 15),Z6905,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1474,(R Z7719 u110 110),Z1474,Z1474⟩,Z2698,Z3778⟩,⟨⟨(R u4 Z982 4),Z7072,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1765,(R u117 Z2833 117),(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u102 102),(R (R Z5634 u32 32) u96 96),(R (R Z277 u66 66) u102 102),(R (R Z277 u66 66) u102 102)⟩,⟨Z1176,(R Z7303 u110 110),Z1176,Z1176⟩,(R Z2236 u123 123),(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,Z7516,Z1339,Z1339⟩,(R (R Z2501 u110 110) u128 128),Z3548⟩,⟨⟨(R u1 Z814 1),Z6936,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1509,(R (R Z7758 u64 64) u128 128),Z1509,Z1509⟩,(R u53 Z2721 53),Z3833⟩,⟨⟨Z1018,(R (R Z7166 u64 64) u128 128),Z1018,Z1018⟩,(R u4 Z1834 4),Z2898,Z5312⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z5652 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1215,(R (R Z7391 u64 64) u128 128),Z1215,Z1215⟩,Z2287,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u68 Z589 68),Z6785,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1384,(R (R Z7587 u64 64) u128 128),Z1384,Z1384⟩,Z2598,Z3613⟩,⟨⟨Z897,(R Z6988 u110 110),Z897,Z897⟩,⟨(R u15 Z1567 15),Z7797,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u117 Z2747 117),Z3880⟩,⟨⟨Z1078,Z7194,Z1078,Z1078⟩,(R u117 Z1917 117),(R u57 Z2926 57),(R (R Z5435 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),(R (R Z5543 u42 42) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1118,Z7246,Z1118,Z1118⟩,(R (R Z2077 u102 102) u103 103),(R u57 Z2953 57)⟩,⟨⟨(R u65 Z421 65),(R Z6224 u47 47),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z7442,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2347,Z3352⟩,⟨⟨(R u78 Z686 78),(R (R Z6868 u64 64) u128 128),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1441 u96 96),(R (R (R Z7684 u64 64) u110 110) u128 128),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2668,Z3735⟩,⟨⟨Z958,(R (R (R Z7035 u47 47) u64 64) u128 128),Z958,Z958⟩,⟨(R u65 Z1694 65),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2788 117),(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5621 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1156,(R (R Z7282 u64 64) u128 128),Z1156,Z1156⟩,Z2198,(R u57 Z3013 57)⟩,⟨⟨(R u15 Z512 15),(R Z6585 u110 110),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1322,(R Z7479 u110 110),Z1322,Z1322⟩,Z2454,Z3470⟩,⟨⟨(R u15 Z713 15),(R Z6913 u110 110),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1479,(R (R (R Z7729 u64 64) u110 110) u128 128),Z1479,Z1479⟩,Z2704,Z3789⟩,⟨⟨(R u4 Z989 4),(R Z7103 u110 110),(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R Z1813 u67 67) u103 103),(R u117 Z2845 117),(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),(R (R Z5638 u32 32) u96 96),(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨Z1180,(R Z7339 u110 110),Z1180,Z1180⟩,(R Z2241 u123 123),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z560 4),Z6725,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1347,(R Z7528 u47 47),Z1347,Z1347⟩,(R (R Z2506 u110 110) u128 128),Z3575⟩,⟨⟨(R u65 Z849 65),(R Z6942 u110 110),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1532 78),(R (R (R Z7765 u64 64) u110 110) u128 128),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2729 53),Z3859⟩,⟨⟨(R u53 Z1038 53),Z7173,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u68 Z1848 68),(R Z2907 u128 128),(R (R Z5345 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z366 68),(R (R Z5766 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),(R (R Z7397 u64 64) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2292 u106 106),(R Z3209 u110 110)⟩,⟨⟨Z599,(R (R Z6792 u64 64) u128 128),Z599,Z599⟩,⟨(R Z1392 u123 123),(R (R Z7622 u64 64) u128 128),(R Z1392 u123 123),(R Z1392 u123 123)⟩,Z2602,Z3671⟩,⟨⟨(R Z911 u66 66),(R Z6997 u110 110),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1571,(R (R Z7807 u64 64) u128 128),Z1571,Z1571⟩,(R u117 Z2752 117),Z3884⟩,⟨⟨Z1088,(R Z7199 u47 47),Z1088,Z1088⟩,(R u38 Z1939 38),(R u121 Z2931 121),(R (R Z5440 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z5583,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R (R Z7256 u64 64) u128 128),Z1123,Z1123⟩,(R Z2081 u103 103),(R u121 Z2976 121)⟩,⟨⟨(R u65 Z428 65),Z6286,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,(R (R Z7452 u64 64) u128 128),Z1299,Z1299⟩,(R u38 Z2362 38),Z3373⟩,⟨⟨(R u78 Z695 78),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1446 u96 96),(R Z7693 u110 110),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2681,Z3741⟩,⟨⟨(R Z967 u67 67),Z7043,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1706,(R (R (R Z7847 u47 47) u64 64) u128 128),Z1706,Z1706⟩,(R u53 Z2808 53),(R (R Z5148 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5625 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1162,(R (R (R Z7289 u64 64) u110 110) u128 128),Z1162,Z1162⟩,Z2216,(R Z3073 u64 64)⟩,⟨⟨Z535,(R (R Z6628 u64 64) u128 128),Z535,Z535⟩,⟨Z1328,(R (R (R Z7485 u64 64) u110 110) u128 128),Z1328,Z1328⟩,Z2472,Z3495⟩,⟨⟨(R u15 Z722 15),Z6922,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1495,(R Z7738 u47 47),Z1495,Z1495⟩,Z2709,Z3803⟩,⟨⟨(R u68 Z1004 68),(R (R Z7127 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R Z1817 u67 67) u103 103),Z2878,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5643 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1195,(R Z7358 u110 110),Z1195,Z1195⟩,(R Z2266 u42 42),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z566 4),(R (R Z6747 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1364,(R (R Z7556 u64 64) u128 128),Z1364,Z1364⟩,(R u121 (R u117 Z2544 117) 121),Z3589⟩,⟨⟨Z864,(R (R Z6958 u64 64) u128 128),Z864,Z864⟩,⟨(R u78 Z1543 78),(R (R Z7781 u64 64) u128 128),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u117 Z2738 117),Z3868⟩,⟨⟨(R u117 Z1059 117),Z7182,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u68 Z1857 68),(R Z2911 u128 128),(R (R Z5350 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z373 68),(R (R Z5785 u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1234 u96 96),(R (R Z7410 u64 64) u128 128),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2302,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u78 Z632 78),(R (R Z6828 u64 64) u128 128),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1398,(R (R Z7642 u64 64) u128 128),Z1398,Z1398⟩,Z2611,Z3683⟩,⟨⟨(R Z916 u66 66),(R Z7005 u110 110),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1592,(R (R (R Z7816 u47 47) u64 64) u128 128),Z1592,Z1592⟩,(R u53 Z2757 53),Z5068⟩,⟨⟨Z1098,Z7216,Z1098,Z1098⟩,(R (R u39 (R Z1998 u37 37) 39) u47 47),(R u121 Z2939 121),(R (R Z5471 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5515 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R (R Z7237 u64 64) u128 128),Z1108,Z1108⟩,(R u39 (R u38 Z2033 38) 39),(R u121 Z2944 121)⟩,⟨⟨Z387,Z6042,Z387,Z387⟩,⟨(R u121 Z1265 121),(R Z7430 u110 110),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2332,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z645,(R (R Z6838 u64 64) u128 128),Z645,Z645⟩,⟨Z1422,(R Z7669 u110 110),Z1422,Z1422⟩,Z2646,Z3722⟩,⟨⟨Z944,(R (R Z7015 u64 64) u128 128),Z944,Z944⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u53 Z2762 53),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R (R (R Z5612 u32 32) u42 42) u96 96) u106 106),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1128,(R (R Z7264 u64 64) u128 128),Z1128,Z1128⟩,(R u121 Z2121 121),(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R (R Z6398 u64 64) u128 128),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨Z1311,(R Z7464 u110 110),Z1311,Z1311⟩,Z2439,Z3415⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z6900 u64 64) u128 128),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1471,(R Z7708 u110 110),Z1471,Z1471⟩,Z2693,Z3763⟩,⟨⟨(R u4 Z976 4),Z7068,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u53 (R u39 Z2820 39) 53),(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z256 78),(R (R Z5630 u32 32) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1169,Z7298,Z1169,Z1169⟩,Z2226,Z3098⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R Z6698 u64 64) u110 110) u128 128),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1336,Z7499,Z1336,Z1336⟩,Z2487,Z3540⟩,⟨⟨(R u78 Z797 78),(R Z6929 u47 47),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1500,(R (R Z7753 u64 64) u128 128),Z1500,Z1500⟩,Z2716,Z3828⟩,⟨⟨(R u68 Z1013 68),(R (R Z7151 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u4 Z1828 4),Z2892,Z5304⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5649 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1208 u32 32),(R (R Z7376 u64 64) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2276,(R Z3181 u64 64)⟩,⟨⟨(R u68 Z583 68),(R (R Z6763 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1373,(R Z7574 u110 110),Z1373,Z1373⟩,Z2581,Z3596⟩,⟨⟨Z892,(R Z6979 u47 47),Z892,Z892⟩,⟨Z1564,(R (R (R Z7793 u64 64) u110 110) u128 128),Z1564,Z1564⟩,(R u117 Z2743 117),Z3877⟩,⟨⟨(R u117 Z1069 117),Z7191,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u68 Z1864 68),(R u57 Z2920 57),(R (R Z5418 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5519 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1115,Z7243,Z1115,Z1115⟩,Z2047,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z6166 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z7439,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2344 u110 110),Z3337⟩,⟨⟨(R u78 Z681 78),(R (R Z6847 u64 64) u128 128),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1430,(R Z7678 u110 110),Z1430,Z1430⟩,(R Z2665 u123 123),Z3730⟩,⟨⟨Z952,(R (R Z7031 u47 47) u110 110),Z952,Z952⟩,⟨(R u1 Z1663 1),(R (R Z7837 u47 47) u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2783 117),(R (R Z5120 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R (R Z5616 u32 32) u42 42) u96 96) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R (R Z7271 u64 64) u128 128),Z1137,Z1137⟩,(R u121 Z2128 121),(R u57 Z3010 57)⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z6492 u64 64) u128 128),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1317,Z7474,Z1317,Z1317⟩,(R (R Z2451 u79 79) u103 103),Z3422⟩,⟨⟨(R u15 Z708 15),Z6907,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1475,(R (R Z7722 u64 64) u128 128),Z1475,Z1475⟩,Z2699,Z3780⟩,⟨⟨(R u4 Z984 4),Z7077,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u39 Z1782 39),(R u117 Z2834 117),(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u39 (R u15 Z301 15) 39),(R (R Z5635 u32 32) u96 96),(R u39 (R u15 Z301 15) 39),(R u39 (R u15 Z301 15) 39)⟩,⟨Z1177,(R Z7304 u47 47),Z1177,Z1177⟩,(R Z2238 u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R Z6710 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,(R (R Z7521 u64 64) u128 128),Z1340,Z1340⟩,(R Z2502 u110 110),Z3550⟩,⟨⟨(R u65 Z840 65),Z6937,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1518,(R Z7759 u110 110),Z1518,Z1518⟩,(R u53 Z2722 53),Z3837⟩,⟨⟨Z1023,(R (R (R Z7169 u64 64) u110 110) u128 128),Z1023,Z1023⟩,(R u4 Z1836 4),Z2901,(R (R Z5327 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R Z5759 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1218,(R (R Z7392 u47 47) u110 110),Z1218,Z1218⟩,(R Z2289 u106 106),(R Z3206 u128 128)⟩,⟨⟨(R u68 Z590 68),Z6787,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1389 u123 123),(R (R Z7596 u64 64) u128 128),(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2599,Z3620⟩,⟨⟨Z899,(R Z6989 u47 47),Z899,Z899⟩,⟨Z1568,(R Z7799 u110 110),Z1568,Z1568⟩,(R u117 Z2748 117),Z3881⟩,⟨⟨Z1079,Z7196,Z1079,Z1079⟩,(R (R Z1919 u102 102) u103 103),(R u57 Z2927 57),(R (R Z5436 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),(R (R Z5544 u42 42) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,(R (R Z7247 u64 64) u128 128),Z1119,Z1119⟩,(R (R Z2078 u102 102) u103 103),(R u57 Z2955 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z6230 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z7443 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u38 Z2350 38),Z3353⟩,⟨⟨(R u78 Z689 78),(R (R Z6873 u64 64) u128 128),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1442 u96 96),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z1442 u96 96),(R Z1442 u96 96)⟩,Z2671,Z3737⟩,⟨⟨Z961,(R (R Z7036 u64 64) u128 128),Z961,Z961⟩,⟨(R u65 Z1698 65),(R (R Z7842 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2805 u102 102),(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5622 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1157,(R (R Z7286 u64 64) u128 128),Z1157,Z1157⟩,(R Z2210 u47 47),(R u57 Z3015 57)⟩,⟨⟨(R Z517 u3 3),(R Z6592 u47 47),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1325,(R (R Z7482 u64 64) u128 128),Z1325,Z1325⟩,Z2465,Z3471⟩,⟨⟨(R u15 Z716 15),(R Z6914 u47 47),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1481,(R (R (R Z7731 u47 47) u64 64) u128 128),Z1481,Z1481⟩,Z2705,Z3791⟩,⟨⟨(R u4 Z990 4),(R Z7114 u110 110),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z1814 u67 67) u103 103),(R u117 Z2847 117),(R (R Z5243 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),(R (R Z5639 u32 32) u96 96),(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,⟨Z1181,(R (R Z7342 u64 64) u128 128),Z1181,Z1181⟩,Z2242,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z561 4),(R Z6727 u110 110),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,(R (R Z7530 u64 64) u128 128),Z1349,Z1349⟩,(R u57 (R u53 Z2512 53) 57),Z3583⟩,⟨⟨(R u65 Z851 65),(R Z6943 u47 47),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1533,(R (R (R Z7767 u47 47) u64 64) u128 128),Z1533,Z1533⟩,(R u53 Z2732 53),Z3860⟩,⟨⟨(R u117 Z1053 117),Z7178,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u68 Z1851 68),Z2908,(R (R Z5346 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z367 68),(R (R Z5772 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1230 u96 96),Z7400,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2293,Z3211⟩,⟨⟨(R u15 Z615 15),(R (R Z6805 u64 64) u128 128),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1393 u123 123),(R (R Z7627 u47 47) u110 110),(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2607,Z3675⟩,⟨⟨(R Z913 u66 66),(R Z6998 u47 47),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u15 Z1572 15),(R Z7808 u110 110),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2754 53),Z3885⟩,⟨⟨Z1090,(R (R Z7201 u64 64) u128 128),Z1090,Z1090⟩,(R u38 Z1942 38),(R u121 Z2932 121),(R (R Z5441 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R (R (R (R Z5608 u32 32) u42 42) u96 96) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,Z7259,Z1124,Z1124⟩,(R Z2082 u102 102),(R u121 Z2977 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z6290 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,(R Z7457 u110 110),Z1300,Z1300⟩,(R (R Z2371 u14 14) u42 42),Z3375⟩,⟨⟨(R u78 Z699 78),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1447,(R (R Z7696 u64 64) u128 128),Z1447,Z1447⟩,Z2683,Z3743⟩,⟨⟨(R Z968 u67 67),Z7048,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1712,(R (R Z7848 u64 64) u128 128),Z1712,Z1712⟩,(R u53 (R u39 Z2809 39) 53),(R (R Z5152 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5626 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R Z7290 u47 47),Z1163,Z1163⟩,Z2217,(R Z3074 u64 64)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z6652 u64 64) u128 128),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1329,(R Z7486 u47 47),Z1329,Z1329⟩,(R (R Z2475 u47 47) u64 64),Z3498⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z6923,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1496,(R (R Z7740 u64 64) u128 128),Z1496,Z1496⟩,Z2710,Z3806⟩,⟨⟨(R u68 Z1006 68),Z7131,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1818,(R Z2880 u64 64),Z5298⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5644 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1198,(R (R Z7361 u64 64) u128 128),Z1198,Z1198⟩,(R Z2268 u42 42),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z574 68),Z6753,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1368,(R (R Z7560 u64 64) u128 128),Z1368,Z1368⟩,(R u121 (R u117 Z2550 117) 121),Z3591⟩,⟨⟨Z882,Z6960,Z882,Z882⟩,⟨(R u78 Z1545 78),(R Z7784 u47 47),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u117 Z2739 117),Z3873⟩,⟨⟨(R u117 Z1062 117),(R Z7184 u110 110),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u68 Z1859 68),(R u57 Z2914 57),(R (R Z5373 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z377 68),(R (R Z5786 u42 42) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,Z7412,Z1235,Z1235⟩,(R (R Z2316 u37 37) u47 47),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u78 Z633 78),Z6829,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1403,(R (R Z7651 u64 64) u128 128),Z1403,Z1403⟩,Z2613,Z3684⟩,⟨⟨Z917,(R Z7006 u47 47),Z917,Z917⟩,⟨Z1594,(R (R Z7822 u64 64) u128 128),Z1594,Z1594⟩,(R u53 Z2758 53),Z5071⟩,⟨⟨Z1101,Z7221,Z1101,Z1101⟩,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R u121 Z2940 121),Z5485⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24699 ok24699)
