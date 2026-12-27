import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s29573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 774711505958748292) (lf 12080578612) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638143177) (lf 1022424878290599968) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 1153042462697816112) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 126456320278586) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092016033906830) (lf 1044959921273897028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040911055)) (node (node (lf 10403111059) (lf 13825531982) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 15435874404) (lf 1499191) (lf 1499191)) (node (lf 1549291054346862616) (lf 1153018271159943182) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 8523800631)) (node (node (lf 14832328845) (lf 810742498980167724) (lf 14832328845) (lf 14832328845)) (node (lf 1564859) (lf 1022405085873045518) (lf 1564859) (lf 1564859)) (node (lf 53332690018337) (lf 1153042461221421082) (lf 53332690018337) (lf 53332690018337)) (lf 3178765))) (node (node (node (lf 1597575) (lf 3342681) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 1135006070466347060) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 1022435873675477028) (lf 44535388921925) (lf 44535388921925)) (node (lf 909355) (lf 1153035866567475262) (lf 909355) (lf 909355))) (node (node (lf 9887797121270329483268) (lf 11543830572) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11476983951) (lf 119860458373196) (lf 11476983951) (lf 11476983951)) (node (lf 132505178595529) (lf 140751448006736) (lf 132505178595529) (lf 132505178595529)) (lf 132507057856721)) (node (node (lf 1253527) (lf 16107217008) (lf 1253527) (lf 1253527)) (node (lf 7010591510958326464662) (lf 9298167939321234718810) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1153006176934510612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007675)) (node (node (lf 14966595735) (lf 8486421102795223040044) (lf 14966595735) (lf 14966595735)) (node (lf 4765294659) (lf 1022399588717477908) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490593) (lf 8191291205416773091360) (lf 141302345490593) (lf 141302345490593)) (lf 3326229))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 119858981978166) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 1130507971886301232) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 1153042464174211142) (lf 2056363) (lf 2056363))) (node (node (lf 13892706443) (lf 1080962875676033076) (lf 13892706443) (lf 13892706443)) (node (lf 16174686353) (lf 123159127523406) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 6493929530858903093260) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 811091)) (node (node (lf 5973155865) (lf 1080983766396960858) (lf 5973155865) (lf 5973155865)) (node (lf 101717040857240) (lf 139646433427556) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980386013) (lf 6493974572352735019030) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902398014)) (node (node (lf 999903581619568790) (lf 1080958476085919788) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1630279) (lf 140754333892628) (lf 1630279) (lf 1630279)) (node (lf 827491) (lf 1153049058962374692) (lf 827491) (lf 827491)) (lf 3178789))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1532075) (lf 1035927977907241014) (lf 1532075) (lf 1532075)) (node (lf 100949364644900102929465414) (lf 1022439173552586808) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16175177901)) (node (node (lf 11879456911) (lf 12483354682) (lf 11879456911) (lf 11879456911)) (node (lf 3825639461) (lf 1135020364117508174) (lf 3825639461) (lf 3825639461)) (node (lf 14564253847) (lf 1153030365653811212) (lf 14564253847) (lf 14564253847)) (lf 1859763)) (node (node (lf 1269907) (lf 139647037456484) (lf 1269907) (lf 1269907)) (node (lf 483373) (lf 1022413881831981068) (lf 483373) (lf 483373)) (node (lf 1843423) (lf 8191291199919214952470) (lf 1843423) (lf 1843423)) (lf 141304291786976)) (node (node (lf 2885984291) (lf 9297996781644673400884) (lf 2885984291) (lf 2885984291)) (node (lf 7047028807) (lf 1022407285701640218) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 7674701315354766327856) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875)))) (node (node (node (node (lf 548871) (lf 3359055) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 981883682867068980) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107537483) (lf 1022438072430329888) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404873) (lf 1153025970560024632) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 139650460008506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 1022438074980466758) (lf 62127843434573) (lf 62127843434573)) (lf 1958095)) (node (node (lf 1243006692703223812) (lf 1135020364855738446) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638307581975) (lf 17046683748) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 1153029266276384782) (lf 15101272265) (lf 15101272265)) (lf 2023655)) (node (node (lf 14832279693) (lf 7527091331768779194412) (lf 14832279693) (lf 14832279693)) (node (lf 2089151) (lf 1022418280012775438) (lf 2089151) (lf 2089151)) (node (lf 53332555735073) (lf 7010555469509138186272) (lf 53332555735073) (lf 53332555735073)) (lf 3293453))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 102266795671606) (lf 3288670247) (lf 3288670247)) (node (lf 59929625501773) (lf 140752723410980) (lf 59929625501773) (lf 59929625501773)) (node (lf 1958125) (lf 1153043563148984382) (lf 1958125) (lf 1958125))) (node (node (lf 11611021453) (lf 1080958476085460999) (lf 11611021453) (lf 11611021453)) (node (lf 855780697633505422) (lf 131955086458956) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085556937) (lf 1044959922616074328) (lf 123709085556937) (lf 123709085556937)) (lf 141303419314353)) (node (node (lf 12282159251) (lf 1106040) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 9372081016405773746266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1153009475469443092) (lf 1810525) (lf 1810525)) (lf 2056379)) (node (node (lf 10403111055) (lf 8486430109994477797420) (lf 10403111055) (lf 10403111055)) (node (lf 13624713411) (lf 1022408384810631188) (lf 13624713411) (lf 13624713411)) (node (lf 141302345474257) (lf 1153042461624074272) (lf 141302345474257) (lf 141302345474257)) (lf 3277079))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 131953610063926) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 1022435874480783408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 8560280156475442823248) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 837769595309211702) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 138552290541646) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 7010483400919983849484) (lf 1794259) (lf 1794259)) (lf 2056437)) (node (node (lf 14563877015) (lf 123154228609120) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 1135033558257041510) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 1153012774138593302) (lf 53332690034767) (lf 53332690034767)) (lf 9445881521099734106334)) (node (node (lf 1318945) (lf 9372080991117006307372) (lf 1318945) (lf 1318945)) (node (lf 12027736542807803314182) (lf 1022408384944848918) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859779) (lf 1153025969352065062) (lf 1859779) (lf 1859779)) (lf 3309861))) (node (node (node (lf 1646727) (lf 3408249) (lf 1646727) (lf 1646727)) (node (lf 1417261) (lf 918836585276473402) (lf 1417261) (lf 1417261)) (node (lf 122609573945543) (lf 1022425979815510078) (lf 122609573945543) (lf 122609573945543)) (lf 1957999)) (node (node (lf 14026940557) (lf 1080966174210916410) (lf 14026940557) (lf 14026940557)) (node (lf 93091568007182266614972436) (lf 14630551642) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14966907031) (lf 1153043559793541132) (lf 14966907031) (lf 14966907031)) (lf 8389599349)) (node (node (lf 12550627475) (lf 1144046255808168048) (lf 12550627475) (lf 12550627475)) (node (lf 8389091373) (lf 1022425976460066828) (lf 8389091373) (lf 8389091373)) (node (lf 17114587355) (lf 1153042460952985622) (lf 17114587355) (lf 17114587355)) (lf 3227907)) (node (node (lf 11476967587) (lf 8265060178308352278580) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 1022425977399590938) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 8560145030894435418160) (lf 1908841) (lf 1908841)) (lf 3457347)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 10847144912192706764806) (lf 1035926877187637300) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14698520779) (lf 140754333990944) (lf 14698520779) (lf 14698520779)) (node (lf 1080992019110232232) (lf 1153035866164822072) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403045515) (lf 126452897726469) (lf 10403045515) (lf 10403045515)) (node (lf 11879669927) (lf 9298167921729048674362) (lf 11879669927) (lf 11879669927)) (node (lf 62127843418129) (lf 1022435876628267088) (lf 62127843418129) (lf 62127843418129)) (lf 13577312605488510992432)) (node (node (lf 12147925139) (lf 15033491552) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730988573316399126) (lf 139653412798566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52233044189211) (lf 1153040261392826382) (lf 52233044189211) (lf 52233044189211)) (lf 66527500640313)) (node (node (lf 120956615032972) (lf 7600896322462261133356) (lf 120956615032972) (lf 120956615032972)) (node (lf 4228325425) (lf 1022431474152505358) (lf 4228325425) (lf 4228325425)) (node (lf 12986944728738600452128) (lf 7010591498306157215776) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244303))) (node (node (node (lf 303109) (lf 3277151) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 9297996782744185028662) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947084) (lf 1022424878693253158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 1153030369411907652) (lf 1941675) (lf 1941675))) (node (node (lf 1215980696489771014) (lf 1144008872412823596) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1071961176731336846) (lf 1008918473428697164) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178579089) (lf 140752723869788) (lf 132505178579089) (lf 132505178579089)) (lf 9445818464107210014896)) (node (node (lf 2214797335) (lf 17046683653) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 8855473106447699329120) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 8117423157731438084116) (lf 68725987057741) (lf 68725987057741)) (lf 1153060609606975724)) (node (node (lf 14966546575) (lf 11543543852) (lf 14966546575) (lf 14966546575)) (node (lf 55530505183301) (lf 1022424877485293588) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 7010555471708161441828) (lf 123709622460577) (lf 123709622460577)) (lf 3195163))) (node (node (node (lf 204807) (lf 3457387) (lf 204807) (lf 204807)) (node (lf 3959791659) (lf 8265123229802647207990) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898083468) (lf 140752723509296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 1153042465382170712) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 100064484425782) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 9298140911126400680014) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1153011673955860492) (lf 14698569875) (lf 14698569875)) (lf 2056439)) (node (node (lf 14563942553) (lf 1144037459715145824) (lf 14563942553) (lf 14563942553)) (node (lf 3959775259) (lf 9372081028500401651824) (lf 3959775259) (lf 3959775259)) (node (lf 1576312652513886286) (lf 7969786155846221561878) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 9408965512754617893054)) (node (node (lf 1319065) (lf 8264961099116549947444) (lf 1319065) (lf 1319065)) (node (lf 13893165251) (lf 1022425977131155478) (lf 13893165251) (lf 13893165251)) (node (lf 107598678076773038304280612) (lf 1153035864956862502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309863))) (node (node (node (lf 1646725) (lf 3187075) (lf 1646725) (lf 1646725)) (node (lf 3288703013) (lf 8043708259921224646714) (lf 3288703013) (lf 3288703013)) (node (lf 131405666967695) (lf 1022439173955239998) (lf 131405666967695) (lf 131405666967695)) (lf 8523735143)) (node (node (lf 7674638256168252850316) (lf 927853682484691020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 138553095848026) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917878626533526) (lf 1153006176531857422) (lf 999917878626533526) (lf 999917878626533526)) (lf 8389566517)) (node (node (lf 14698111123) (lf 6715425585324827770924) (lf 14698111123) (lf 14698111123)) (node (lf 1423205655862738988) (lf 1022438071088152588) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 17114587343) (lf 1153018271965249562) (lf 17114587343) (lf 17114587343)) (lf 3514795)) (node (node (lf 55528357437477) (lf 8486430114392524308532) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 1022438072027676698) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642343) (lf 1153030368069730352) (lf 66528037642343) (lf 66528037642343)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 8855473082258443518004) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197963) (lf 1022421580024102948) (lf 13893197963) (lf 13893197963)) (node (lf 909421) (lf 1153049060304551992) (lf 909421) (lf 909421))) (node (node (lf 9887652990688889487364) (lf 837764097751072812) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879637135) (lf 1135009369001230394) (lf 11879637135) (lf 11879637135)) (node (lf 101553901350691461164236816) (lf 1130525566220091472) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132507192074417)) (node (node (lf 10256632912558071889926) (lf 15435874309) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091735) (lf 16912449656) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584816600607743361050) (lf 1153049057485979662) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 13872496542763149099064)) (node (node (lf 12819112091) (lf 837764096744439852) (lf 12819112091) (lf 12819112091)) (node (lf 466977) (lf 1022439170734014478) (lf 466977) (lf 466977)) (node (lf 123710025179345) (lf 1153025968949411872) (lf 123710025179345) (lf 123710025179345)) (lf 3195157))) (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 8265069186607118663734) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 1044959919260631078) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958059) (lf 1153043563551637572) (lf 1958059) (lf 1958059))) (node (node (lf 9731956875) (lf 12080701492) (lf 9731956875) (lf 9731956875)) (node (lf 7583703085) (lf 8855473095452583051340) (lf 7583703085) (lf 7583703085)) (node (lf 8265082710607389065360) (lf 140754334498910) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9445818463007429755056)) (node (node (lf 3825410069) (lf 1008926172358901850) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974313) (lf 1144040757645852772) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832853197) (lf 1153040261795479572) (lf 14832853197) (lf 14832853197)) (lf 2089087)) (node (node (lf 14966841495) (lf 138550008840236) (lf 14966841495) (lf 14966841495)) (node (lf 918844288368394372) (lf 1022438071625023508) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445746397716005191840) (lf 1153035864822644772) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211553))) (node (node (node (lf 598033) (lf 3441009) (lf 598033) (lf 598033)) (node (lf 11611234467) (lf 9371954895824997842998) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 1022425979412856888) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 1153043565162250332) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 927843786880041018) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 8855473096552094679118) (lf 12282388627) (lf 12282388627)) (node (lf 14967054535) (lf 1153022669072302092) (lf 14967054535) (lf 14967054535)) (lf 2056419)) (node (node (lf 1270046982567772170) (lf 8053882887) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1126004372998013082) (lf 1022401787203895308) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025195727) (lf 8117423158830949711894) (lf 123710025195727) (lf 123710025195727)) (lf 141304224686305)) (node (node (lf 15100813457) (lf 7600896326860307644468) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 1022438071759241238) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 7010591507102250238000) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424567))) (node (node (node (lf 1384601) (lf 3416479) (lf 1384601) (lf 1384601)) (node (lf 97318390292645) (lf 9371873833230728282170) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 1022431477776384068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114734831)) (node (node (lf 1812127763) (lf 1035940073541779532) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319124) (lf 131956428636256) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108007568218308758) (lf 1153011674090078222) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 8523817079)) (node (node (lf 10805797005) (lf 98967589650476) (lf 10805797005) (lf 10805797005)) (node (lf 8523341879) (lf 140754333827084) (lf 8523341879) (lf 8523341879)) (node (lf 53332690051161) (lf 1153029267081691162) (lf 53332690051161) (lf 53332690051161)) (lf 3227913)) (node (node (lf 88255274414891845003001860) (lf 123157382692916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270277) (lf 1022408385615937568) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 8560262124484747264048) (lf 66528037642341) (lf 66528037642341)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 810740302977712260) (lf 138550545711156) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8560262142083443769540) (lf 1022425977802244128) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 1153043562209460272) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 131953878499386) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 140752723673156) (lf 1712209) (lf 1712209)) (lf 1958119)) (node (node (lf 7748434236364146507923) (lf 981897977524863054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 16107044964) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549304248486395928) (lf 1153022669206519822) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 17114783975)) (node (node (lf 10805747853) (lf 9297969755648862617644) (lf 10805747853) (lf 10805747853)) (node (lf 1564855) (lf 1022407284896333838) (lf 1564855) (lf 1564855)) (node (lf 53332689952801) (lf 1153043560733065242) (lf 53332689952801) (lf 53332689952801)) (lf 3195149))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1144013269855305780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140427) (lf 1022438072698765348) (lf 51132727140427) (lf 51132727140427)) (node (lf 811083) (lf 1153040264614051902) (lf 811083) (lf 811083))) (node (node (lf 9731940491) (lf 981879285827190828) (lf 9731940491) (lf 9731940491)) (node (lf 12819193999) (lf 123158993305676) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353743) (lf 140754334384208) (lf 132506252353743) (lf 132506252353743)) (lf 141303419347153)) (node (node (lf 12282175639) (lf 16107233392) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 1035947767908565082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 6493974571253223391252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2072827)) (node (node (lf 12819112079) (lf 918828890037256236) (lf 12819112079) (lf 12819112079)) (node (lf 5570601027) (lf 1022401787740766228) (lf 5570601027) (lf 5570601027)) (node (lf 123709890961617) (lf 1153035864554209312) (lf 123709890961617) (lf 123709890961617)) (lf 3162391))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 123157516910646) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 1022424879364341808) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 1153043563685855302) (lf 1663147) (lf 1663147))) (node (node (lf 13892706443) (lf 1135006071204577332) (lf 13892706443) (lf 13892706443)) (node (lf 132503030833321) (lf 126457662455886) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 1153003977374351372) (lf 1728595) (lf 1728595)) (lf 679987)) (node (node (lf 10268893333) (lf 119855828107354) (lf 10268893333) (lf 10268893333)) (node (lf 833265998702641304) (lf 1144052852273938532) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353229) (lf 7969714098252183502870) (lf 16980353229) (lf 16980353229)) (lf 14093884496544365527102)) (node (node (lf 999903581619568782) (lf 94566053871660) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 56630151028807) (lf 1022401787874983958) (lf 56630151028807) (lf 56630151028807)) (node (lf 843875) (lf 7969786164642314584102) (lf 843875) (lf 843875)) (lf 3195173))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 1400971) (lf 1135007169977974838) (lf 1400971) (lf 1400971)) (node (lf 100949364644900102929465358) (lf 1044959920468590648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980484301)) (node (node (lf 14026940559) (lf 981886982408585274) (lf 14026940559) (lf 14026940559)) (node (lf 3825639445) (lf 1144027563506466894) (lf 3825639445) (lf 3825639445)) (node (lf 16577667223) (lf 1153035863212032012) (lf 16577667223) (lf 16577667223)) (lf 1728691)) (node (node (lf 1269899) (lf 126452897874022) (lf 1269899) (lf 1269899)) (node (lf 1024059) (lf 1022418279878557708) (lf 1024059) (lf 1024059)) (node (lf 15101321423) (lf 1153035863883120662) (lf 15101321423) (lf 15101321423)) (lf 141304157569248)) (node (node (lf 3422855203) (lf 9371783757939645825076) (lf 3422855203) (lf 3422855203)) (node (lf 5436416069) (lf 1022413882771505178) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 7969849220534656024624) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309885)))) (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 10846928731713944436742) (lf 9298140896832749518900) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107553867) (lf 1022439171941974048) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404841) (lf 1153029269094957112) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693907596) (lf 8265123232001670463546) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 1022439174492110918) (lf 62128917192783) (lf 62128917192783)) (lf 1974385)) (node (node (lf 10182836929063844724740) (lf 1144027564110495822) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 131956831289446) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272217) (lf 1153030365788028942) (lf 15101272217) (lf 15101272217)) (lf 16577781943)) (node (node (lf 87971266199692) (lf 100067101294636) (lf 87971266199692) (lf 87971266199692)) (node (lf 516153) (lf 1022421578547707918) (lf 516153) (lf 516153)) (node (lf 53332287299617) (lf 7674638256163890004000) (lf 53332287299617) (lf 53332287299617)) (lf 3326221))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 8043618185729653817398) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 1022413883576811558) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941731) (lf 1153049060707205182) (lf 1941731) (lf 1941731))) (node (node (lf 13758734477) (lf 94567060668460) (lf 13758734477) (lf 13758734477)) (node (lf 1071961176731369638) (lf 13691191372) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178579145) (lf 140752723837016) (lf 132505178579145) (lf 132505178579145)) (lf 132506789224625)) (node (node (lf 1499287) (lf 16912523388) (lf 1499287) (lf 1499287)) (node (lf 9076653868811560468630) (lf 1035951066443448416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 8191147083631627206676) (lf 53332555817037) (lf 53332555817037)) (lf 2072701)) (node (node (lf 12819062935) (lf 8855364991469339918380) (lf 12819062935) (lf 12819062935)) (node (lf 14161584323) (lf 1022413882368851988) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 1153043561135718432) (lf 123709890896033) (lf 123709890896033)) (lf 3293463))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 12214796342) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 1022438073504071728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 1153042464845299792) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 927841587856785462) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 139651802185806) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 7674566187574735667212) (lf 1728707) (lf 1728707)) (lf 2007267)) (node (node (lf 12416393365) (lf 123154362826848) (lf 12416393365) (lf 12416393365)) (node (lf 4228341803) (lf 1144040757646000230) (lf 4228341803) (lf 4228341803)) (node (lf 69825498701915) (lf 7231916392896497319958) (lf 69825498701915) (lf 69825498701915)) (lf 9445881521099734106302)) (node (node (lf 6509830169) (lf 7600878312461798129716) (lf 6509830169) (lf 6509830169)) (node (lf 12027736546106405347334) (lf 1022413882503069718) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859747) (lf 8191246172719034187814) (lf 1859747) (lf 1859747)) (lf 3162407))) (node (node (node (lf 1187973) (lf 3424633) (lf 1187973) (lf 1187973)) (node (lf 26941055131685) (lf 8855355991966666555450) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858267791) (lf 1022431477373730878) (lf 114912858267791) (lf 114912858267791)) (lf 7584211047)) (node (node (lf 11879587985) (lf 102263642062906) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 126458467762266) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577716375) (lf 1153002877996924942) (lf 16577716375) (lf 16577716375)) (lf 8121131109)) (node (node (lf 12550627467) (lf 138547525812344) (lf 12550627467) (lf 12550627467)) (node (lf 434221) (lf 1022431474018287628) (lf 434221) (lf 434221)) (node (lf 1827035) (lf 1153043560464629782) (lf 1827035) (lf 1827035)) (lf 3260675)) (node (node (lf 12013854883) (lf 9298077846437966217268) (lf 12013854883) (lf 12013854883)) (node (lf 7047094345) (lf 1022431474957811738) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 1153025970023153712) (lf 62129454243941) (lf 62129454243941)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1080962874132430900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980235) (lf 1022408385884373028) (lf 13758980235) (lf 13758980235)) (node (lf 128108541313192) (lf 1153040264211398712) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11476885643) (lf 8926461959) (lf 11476885643) (lf 11476885643)) (node (lf 12819243179) (lf 1080966172667314234) (lf 12819243179) (lf 12819243179)) (node (lf 101553310987325458780586000) (lf 1022438075651555408) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13577312605488510795824)) (node (node (lf 12147957909) (lf 819205) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091763) (lf 16107110512) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357961290) (lf 8191345238716696985614) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 13872496543863466164312)) (node (node (lf 120957017686156) (lf 102266124582956) (lf 120957017686156) (lf 120957017686156)) (node (lf 4228325409) (lf 1130517865209397262) (lf 4228325409) (lf 4228325409)) (node (lf 123710025212121) (lf 8117396142730743578656) (lf 123710025212121) (lf 123710025212121)) (lf 3260687))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 112162400469046) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 1022425978204897318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958115) (lf 1153035866970128452) (lf 1958115) (lf 1958115))) (node (node (lf 9961593089371192508422) (lf 819754097288069172) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176328683662) (lf 1035940071327170636) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353737) (lf 140754334482524) (lf 132506252353737) (lf 132506252353737)) (lf 8892402629997261095088)) (node (node (lf 3825410071) (lf 17046741118) (lf 3825410071) (lf 3825410071)) (node (lf 8120639543) (lf 1080990361923141732) (lf 8120639543) (lf 8120639543)) (node (lf 1567320846489067610) (lf 1153025968144105492) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 1153060609606975708)) (node (node (lf 14966841499) (lf 126455380754476) (lf 14966841499) (lf 14966841499)) (node (lf 11953832472922519257092) (lf 1022425976996937748) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345441441) (lf 1153018272636338212) (lf 141302345441441) (lf 141302345441441)) (lf 3244315))) (node (node (node (lf 598023) (lf 3285391) (lf 598023) (lf 598023)) (node (lf 3020251147) (lf 981884782378696758) (lf 3020251147) (lf 3020251147)) (node (lf 1695823) (lf 140754334122032) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 1153043564893814872) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 1035927978779656246) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 9298167932724164952142) (lf 12148170899) (lf 12148170899)) (node (lf 14967054547) (lf 7010555458514021908492) (lf 14967054547) (lf 14967054547)) (lf 2023651)) (node (node (lf 14564139161) (lf 126452763508836) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 1022395190134030348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1576329145255452762) (lf 8191147084731138834454) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 141304359002353)) (node (node (lf 1319057) (lf 819754094939258932) (lf 1319057) (lf 1319057)) (node (lf 15503777987) (lf 1022431474689376278) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076771388835266596) (lf 8560262118987189125158) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244331))) (node (node (node (lf 1253521) (lf 3219847) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 927843784531230778) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 1044959920871243838) (lf 113813078204559) (lf 113813078204559)) (lf 7449927759)) (node (node (lf 1204243) (lf 13691314252) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 139652607492186) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621060246) (lf 8191075022739054264334) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 7852564533)) (node (node (lf 14698111115) (lf 6862999537914772619308) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 1022439170599796748) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 8191183115727181119514) (lf 1827023) (lf 1827023)) (lf 3383707)) (node (node (lf 55528894341157) (lf 927840487338524724) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 1044959918455324698) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243881) (lf 8117504237917893689392) (lf 62129454243881) (lf 62129454243881)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1138823) (lf 1138823)) (node (lf 12282290339) (lf 1035926878395613236) (lf 12282290339) (lf 12282290339)) (node (lf 14698504387) (lf 1022424878559035428) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 1153029269497610302) (lf 893003) (lf 893003))) (node (node (lf 9887797105876965343236) (lf 927836090298646572) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040468647) (lf 9372080998813587701818) (lf 16040468647) (lf 16040468647)) (node (lf 123709085573325) (lf 1044959922079203408) (lf 123709085573325) (lf 123709085573325)) (lf 141303419363537)) (node (node (lf 1252013892092182534) (lf 15436128358) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 135802505339063) (lf 17046683768) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825607806998102042) (lf 5903633724897170210836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1024123)) (node (node (lf 14966595739) (lf 9297996777246626889772) (lf 14966595739) (lf 14966595739)) (node (lf 401441) (lf 1044959917650018318) (lf 401441) (lf 401441)) (node (lf 141302345490649) (lf 1153029267484344352) (lf 141302345490649) (lf 141302345490649)) (lf 3227925))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 927841586850152502) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 140752723427366) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859787) (lf 1153035867104346182) (lf 1859787) (lf 1859787))) (node (node (lf 1187983) (lf 981883683873701940) (lf 1187983) (lf 1187983)) (node (lf 11879686289) (lf 1035940072535146572) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 140753059471464) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 974965)) (node (node (lf 5972893717) (lf 119855693725786) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974297) (lf 1135039055815114852) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353243) (lf 1153042460818767892) (lf 16980353243) (lf 16980353243)) (lf 69826438225983)) (node (node (lf 14966841487) (lf 139649520484396) (lf 14966841487) (lf 14966841487)) (node (lf 109964384813188) (lf 1022439171136667668) (lf 109964384813188) (lf 109964384813188)) (node (lf 9445746397716005126304) (lf 1153040262869221412) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244321))) (node (node (node (lf 335897) (lf 3457393) (lf 335897) (lf 335897)) (node (lf 12550774955) (lf 1035927976699265078) (lf 12550774955) (lf 12550774955)) (node (lf 61029271347279) (lf 1022431476971077688) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315497005) (lf 1153049062720471132) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 12482723845) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 9298194954321929224270) (lf 12550824099) (lf 12550824099)) (node (lf 16577716441) (lf 8117423153333391573004) (lf 16577716441) (lf 16577716441)) (lf 2056403)) (node (node (lf 1270064574753816586) (lf 9060679780) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1126002723126591642) (lf 1022405085738827788) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321435) (lf 1153025968278323222) (lf 15101321435) (lf 15101321435)) (lf 141304291885296)) (node (node (lf 15100813465) (lf 102266661453876) (lf 15100813465) (lf 15100813465)) (node (lf 4899528773) (lf 1044959918186889238) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 8117396151526836600880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178809))) (node (node (node (lf 1646745) (lf 3441021) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 119859250413626) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 1022435875822960708) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16175194319)) (node (node (lf 3422773267) (lf 112159246712908) (lf 3422773267) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 15033368672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 8191102044336818536462) (lf 1777753) (lf 1777753)) (lf 8121147495)) (node (node (lf 14832378011) (lf 8043591158634331406380) (lf 14832378011) (lf 14832378011)) (node (lf 69823216705591) (lf 1022398488803180558) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051153) (lf 1153030366593335322) (lf 53332690051153) (lf 53332690051153)) (lf 3260681)) (node (node (lf 99517413499043) (lf 12080414772) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012101) (lf 1022413883174158368) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227497) (lf 1153040263674527792) (lf 62129454227497) (lf 62129454227497)) (lf 3260743))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 810742502000967812) (lf 139650057355316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 1022431475360464928) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 1153049059767681072) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 792728653582860428) (lf 12483231802) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523156041) (lf 1022431477910601798) (lf 44535523156041) (lf 44535523156041)) (lf 17114718415)) (node (node (lf 1220629) (lf 1008919575289135182) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 983140) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900407449987383320) (lf 8117423154432903200782) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2089207)) (node (node (lf 14832378005) (lf 9371756731943835041836) (lf 14832378005) (lf 14832378005)) (node (lf 17114325175) (lf 1022408384407977998) (lf 17114325175) (lf 17114325175)) (node (lf 53332555800657) (lf 1153049058291286042) (lf 53332555800657) (lf 53332555800657)) (lf 3244301))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 9372080995515052818484) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 1022439172210409508) (lf 51132727140421) (lf 51132727140421)) (node (lf 614443) (lf 8191345265104976052286) (lf 614443) (lf 614443))) (node (node (lf 11610988683) (lf 1008900883591462956) (lf 11610988683) (lf 11610988683)) (node (lf 12819161231) (lf 13691027532) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573265) (lf 1022438076188426328) (lf 123709085573265) (lf 123709085573265)) (lf 132507057660081)) (node (node (lf 12282159251) (lf 1089656) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1135026961187274842) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224362949183415074970) (lf 7969714097152671875092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2089211)) (node (node (lf 14966595727) (lf 9298077842039919706156) (lf 14966595727) (lf 14966595727)) (node (lf 97322144410151951708749891) (lf 1022405086275698708) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345474265) (lf 1153040262600785952) (lf 141302345474265) (lf 141302345474265)) (lf 3211543))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 12214632502) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 1022425978875985968) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 1153049061244076102) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1695887) (lf 1144013270325116980) (lf 1695887) (lf 1695887)) (node (lf 132503030833297) (lf 131955220676686) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 1153006176397639692) (lf 6107586627) (lf 6107586627)) (lf 111830139851395718072385586)) (node (node (lf 10805780631) (lf 1135026961925505114) (lf 10805780631) (lf 10805780631)) (node (lf 101717040758936) (lf 9298240003512342544486) (lf 101717040758936) (lf 101717040758936)) (node (lf 1135030266232520908) (lf 1153009475603660822) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 115457101795695841518534718)) (node (node (lf 999903581619536014) (lf 8855473077860397006892) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 12027628456416746422278) (lf 1022405086409916438) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811075) (lf 1153018272770555942) (lf 811075) (lf 811075)) (lf 3227941))) (node (node (node (lf 1253511) (lf 3252619) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 1144014369366933558) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945547) (lf 140752723574840) (lf 122609573945547) (lf 122609573945547)) (lf 16980484269)) (node (node (lf 10805715085) (lf 1008908580172857402) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 9372081009808703979598) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967005335) (lf 1153040261258608652) (lf 14967005335) (lf 14967005335)) (lf 9224480056518695862450)) (node (node (lf 1532059) (lf 1135033558995271782) (lf 1532059) (lf 1532059)) (node (lf 3959857197) (lf 1022421578413490188) (lf 3959857197) (lf 3959857197)) (node (lf 17114603743) (lf 1153040261929697302) (lf 17114603743) (lf 17114603743)) (lf 3187075)) (node (node (lf 2886000675) (lf 112162266251316) (lf 2886000675) (lf 2886000675)) (node (lf 5973286981) (lf 1022418280818081818) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 8117423173124600873008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3490127) (lf 286731) (lf 286731)) (node (lf 10847144904496058220550) (lf 9371927873127721943092) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 1044959918857977888) (lf 13893214411) (lf 13893214411)) (node (lf 131957033582792) (lf 1153030368606601272) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10403029131) (lf 1105925) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 9298140900131284402234) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 1044959921408114758) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665)) (node (node (lf 1243022086067363844) (lf 14630838362) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 93696104730989123407855638) (lf 15436021862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866572952) (lf 8191291195521168441358) (lf 123159866572952) (lf 123159866572952)) (lf 2023607)) (node (node (lf 120957017735316) (lf 8855256905078282829868) (lf 120957017735316) (lf 120957017735316)) (node (lf 516145) (lf 1022424877082640398) (lf 516145) (lf 516145)) (node (lf 12986944728738600517712) (lf 8117360113933724549152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162383))) (node (node (node (lf 106501) (lf 3342685) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 837769592960401462) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 1022418281623388198) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056429) (lf 7674737355146901635140) (lf 2056429) (lf 2056429))) (node (node (lf 7527046280383705464964) (lf 1135001673158066220) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071953479747289230) (lf 138552156323916) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132506252353741) (lf 1022439175968505948) (lf 132506252353741) (lf 132506252353741)) (lf 141303419117745)) (node (node (lf 1253401) (lf 16912449543) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 1080987063388242016) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1153018271562596372) (lf 68725987057755) (lf 68725987057755)) (lf 14020088513050675347548)) (node (node (lf 14966546583) (lf 119858310889516) (lf 14966546583) (lf 14966546583)) (node (lf 8338874188302428700867) (lf 1022418280415428628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345474209) (lf 1153049058693939232) (lf 141302345474209) (lf 141302345474209)) (lf 3326231))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 138550679928886) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 1022439173015715888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 1153043564356943952) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 12214902838) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 8486484171881704013902) (lf 12282405043) (lf 12282405043)) (node (lf 1728659) (lf 1153009474932572172) (lf 1728659) (lf 1728659)) (lf 2007251)) (node (node (lf 14563877013) (lf 1035951068658057312) (lf 14563877013) (lf 14563877013)) (node (lf 4228341787) (lf 9372081023002843512934) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701903) (lf 7305703369191469744150) (lf 69825498701903) (lf 69825498701903)) (lf 9445881521099733975230)) (node (node (lf 6509830161) (lf 100067638165556) (lf 6509830161) (lf 6509830161)) (node (lf 13893181639) (lf 1022418280549646358) (lf 13893181639) (lf 13893181639)) (node (lf 57731139018789) (lf 1153030367398641702) (lf 57731139018789) (lf 57731139018789)) (lf 3211559))) (node (node (node (lf 1253509) (lf 3449251) (lf 1253509) (lf 1253509)) (node (lf 3020251173) (lf 9298077849736501100602) (lf 3020251173) (lf 3020251173)) (node (lf 131406606508239) (lf 1130517868430622782) (lf 131406606508239) (lf 131406606508239)) (lf 8523751535)) (node (node (lf 14027071633) (lf 1135009369739460666) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 131956025983066) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577519767) (lf 8191029986742780477454) (lf 16577519767) (lf 16577519767)) (lf 8121131061)) (node (node (lf 14698373275) (lf 1144052852743716988) (lf 14698373275) (lf 14698373275)) (node (lf 1024053) (lf 1130517865075179532) (lf 1024053) (lf 1024053)) (node (lf 14967070927) (lf 1153049058022850582) (lf 14967070927) (lf 14967070927)) (lf 3293443)) (node (node (lf 8338730055520019054755) (lf 113261777895476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 1130517866014703642) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 1153029268558086192) (lf 66527500755045) (lf 66527500755045)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1138821) (lf 1138821)) (node (lf 12282306727) (lf 98964100382772) (lf 12282306727) (lf 12282306727)) (node (lf 13893198019) (lf 1022413883442593828) (lf 13893198019) (lf 13893198019)) (node (lf 1080992019110232232) (lf 1153042463234687032) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7453250302387237781643) (lf 810742499986800684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879669903) (lf 102262635266106) (lf 11879669903) (lf 11879669903)) (node (lf 101553901283135817486237712) (lf 1130524466708447312) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 13577312604388730732592)) (node (node (lf 810731505810817156) (lf 1089636) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957927) (lf 138554572243056) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1153042460416114702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 13872496543863466164280)) (node (node (lf 10805797015) (lf 8264979109117012951084) (lf 10805797015) (lf 10805797015)) (node (lf 4228259873) (lf 1022435872199081998) (lf 4228259873) (lf 4228259873)) (node (lf 123710025212113) (lf 1153022670414479392) (lf 123710025212113) (lf 123710025212113)) (lf 3326223))) (node (node (node (lf 1155205) (lf 3342687) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 113261912113206) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301387) (lf 1022431475763118118) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056431) (lf 1153040265016705092) (lf 2056431) (lf 2056431))) (node (node (lf 1216014781417381894) (lf 12080685108) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 1450033) (lf 1080976068271964236) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 1044959923018727518) (lf 132506252353681) (lf 132506252353681)) (lf 9445818464107209818288)) (node (node (lf 5972893719) (lf 17046683655) (lf 5972893719) (lf 5972893719)) (node (lf 8120639541) (lf 126451891093604) (lf 8120639541) (lf 8120639541)) (node (lf 123709890977997) (lf 1153030366190682132) (lf 123709890977997) (lf 123709890977997)) (lf 1153060609606910172)) (node (node (lf 12819030159) (lf 131952938975276) (lf 12819030159) (lf 12819030159)) (node (lf 97926681079912863791333380) (lf 1022431474555158548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345375905) (lf 1153025969217847332) (lf 141302345375905) (lf 141302345375905)) (lf 3277083))) (node (node (node (lf 204817) (lf 3375473) (lf 204817) (lf 204817)) (node (lf 10994520700901422022666) (lf 9298140897932261146678) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535523139599) (lf 1022421581366280248) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693613) (lf 1153049062452035672) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 1035927978913873974) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 1080977167783592014) (lf 12550856883) (lf 12550856883)) (node (lf 14564352199) (lf 7674638245168773726220) (lf 14564352199) (lf 14564352199)) (lf 2023635)) (node (node (lf 1269787) (lf 126452897726564) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 1022398488668962828) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12913288357932669026382) (lf 1153018271696814102) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 141304359002337)) (node (node (lf 1843361) (lf 9297978767246163886132) (lf 1843361) (lf 1843361)) (node (lf 15503843527) (lf 1130517865746268182) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 1153040263003439142) (lf 1892455) (lf 1892455)) (lf 3424565))) (node (node (node (lf 1384593) (lf 3375485) (lf 1384593) (lf 1384593)) (node (lf 3288702989) (lf 8855364999165921312826) (lf 3288702989) (lf 3288702989)) (node (lf 122609439662223) (lf 140752723623998) (lf 122609439662223) (lf 122609439662223)) (lf 8523735119)) (node (node (lf 1543675923) (lf 981896878013235276) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 15033204832) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108004269683425430) (lf 1153009475066789902) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16980549813)) (node (node (lf 14698373275) (lf 7527082324569524437036) (lf 14698373275) (lf 14698373275)) (node (lf 4228341815) (lf 1044959917515800588) (lf 4228341815) (lf 4228341815)) (node (lf 2089183) (lf 1153022670011826202) (lf 2089183) (lf 2089183)) (lf 3178761)) (node (node (lf 88253503491431971867082756) (lf 9298086853637220974644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 140754333941786) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 8191291214212866113584) (lf 66527500755017) (lf 66527500755017)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 9371981916323250487348) (lf 15503515811) (lf 15503515811)) (node (lf 14698504331) (lf 1022425978070679588) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 8117459209618201296958) (lf 909411) (lf 909411))) (node (node (lf 81000834017446539126980612) (lf 11543085061) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243151) (lf 113263388508236) (lf 12819243151) (lf 12819243151)) (node (lf 132505178595533) (lf 140751447810128) (lf 132505178595533) (lf 132505178595533)) (lf 132507191877809)) (node (node (lf 1252030384833748998) (lf 15435874311) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 101717107859607) (lf 139654889193596) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 7969669061156398088212) (lf 122610379350171) (lf 122610379350171)) (lf 1040507)) (node (node (lf 10805764239) (lf 9371783753541599313964) (lf 10805764239) (lf 10805764239)) (node (lf 3825606689) (lf 140752723230734) (lf 3825606689) (lf 3825606689)) (node (lf 141302345490641) (lf 8191246169420499304480) (lf 141302345490641) (lf 141302345490641)) (lf 3277077))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 9298086854736732602422) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 1022418282294476848) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 1153040265150922822) (lf 1859755) (lf 1859755))) (node (node (lf 13892722831) (lf 1008905281637974068) (lf 13892722831) (lf 13892722831)) (node (lf 16174686381) (lf 9298239989218691383372) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 1152999579327774732) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958547)) (node (node (lf 3825475609) (lf 119855827943514) (lf 3825475609) (lf 3825475609)) (node (lf 833265998702641304) (lf 1144046255204073572) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139103322218701) (lf 1153043560330412052) (lf 139103322218701) (lf 139103322218701)) (lf 14093884496544902529118)) (node (node (lf 855771900466610318) (lf 9298140892434703007788) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 112163408068740) (lf 1044959918052671508) (lf 112163408068740) (lf 112163408068740)) (node (lf 9445746397715736690848) (lf 8191345250811324891172) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3277089))) (node (node (node (lf 598041) (lf 3482023) (lf 598041) (lf 598041)) (node (lf 11611234443) (lf 1135007169977810998) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784527) (lf 1022435875017654328) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980517101) (lf 1153049062854688862) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956877) (lf 12483338298) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 9371981930616901648462) (lf 12550824083) (lf 12550824083)) (node (lf 14967054487) (lf 1153025967607234572) (lf 14967054487) (lf 14967054487)) (lf 2056371)) (node (node (lf 1270064576834265106) (lf 138547525812324) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227823600260169882) (lf 1022407284762116108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321423) (lf 8191246163922941165590) (lf 15101321423) (lf 15101321423)) (lf 141304291885280)) (node (node (lf 15100813457) (lf 8264979113515059462196) (lf 15100813457) (lf 15100813457)) (node (lf 5436416071) (lf 140754333909014) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 1153022671488221232) (lf 128108608413863) (lf 128108608413863)) (lf 3391803))) (node (node (node (lf 1646761) (lf 3473789) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 123157785346106) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 1022438074846249028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1974511)) (node (node (lf 10134659219) (lf 1135019265344110668) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 138553498501216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769417) (lf 1153012773601722382) (lf 66526963769417) (lf 66526963769417)) (lf 8121147447)) (node (node (lf 10403094669) (lf 8264952087519248678956) (lf 10403094669) (lf 10403094669)) (node (lf 12819325111) (lf 1022399588314824718) (lf 12819325111) (lf 12819325111)) (node (lf 53332690051105) (lf 1153035864151556122) (lf 53332690051105) (lf 53332690051105)) (lf 3293449)) (node (node (lf 99517413531813) (lf 126455917625396) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564335817) (lf 1022418281220735008) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 8191345257408394657840) (lf 66527500738633) (lf 66527500738633)) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 8265123228703135580212) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1022435873407041568) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 8117423177522647384120) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812062219) (lf 3473791) (lf 1812062219) (lf 1812062219)) (node (lf 1062946280693907620) (lf 138550948364346) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412365) (lf 1022435875957178438) (lf 53331750412365) (lf 53331750412365)) (lf 2089199)) (node (node (lf 10182836929063844724740) (lf 1035941173053407310) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 16912449636) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900407449987383320) (lf 1153025967741452302) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 17114783927)) (node (node (lf 14832377997) (lf 6863008545114027376684) (lf 14832377997) (lf 14832377997)) (node (lf 17114325175) (lf 1022413881966198798) (lf 17114325175) (lf 17114325175)) (node (lf 53332555800609) (lf 6789194540624220913696) (lf 53332555800609) (lf 53332555800609)) (lf 3260685))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 7600896327959819272246) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1044959919126413348) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 1153042463637340222) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758472331) (lf 1035922481355735084) (lf 13758472331) (lf 13758472331)) (node (lf 16040583311) (lf 126457528238156) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595473) (lf 1022439175700070488) (lf 132505178595473) (lf 132505178595473)) (lf 141303419314385)) (node (node (lf 1237139) (lf 983047) (lf 1237139) (lf 1237139)) (node (lf 9076626847213796245654) (lf 1144034160576233562) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 8191075026037589147668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056411)) (node (node (lf 14966841505) (lf 927836087949836332) (lf 14966841505) (lf 14966841505)) (node (lf 13356277955) (lf 1022407285298987028) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 8191345248612301635616) (lf 123709890961569) (lf 123709890961569)) (lf 3227927))) (node (node (node (lf 1171591) (lf 3408231) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 126456051843126) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 1022431476434206768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1153040265822011472) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 1144013270459334708) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 13825409102) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107586579) (lf 6493974566855176880140) (lf 6107586579) (lf 6107586579)) (lf 2023669)) (node (node (lf 12416393367) (lf 1144034161180262490) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 9372026979807314968678) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 1153011674626949142) (lf 1826911) (lf 1826911)) (lf 141304358756543)) (node (node (lf 999903581216882830) (lf 1135001672419835948) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 98531217785703672605851654) (lf 1022407285433204758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892579) (lf 1153022670817132582) (lf 1892579) (lf 1892579)) (lf 3260709))) (node (node (node (lf 1384583) (lf 3375481) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 112162668904506) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 1022424880303865918) (lf 114912858300559) (lf 114912858300559)) (lf 15906480301)) (node (node (lf 11879456909) (lf 102263641899066) (lf 11879456909) (lf 11879456909)) (node (lf 3557072917) (lf 123159932829786) (lf 3557072917) (lf 3557072917)) (node (lf 14161600663) (lf 1153042460281896972) (lf 14161600663) (lf 14161600663)) (lf 2007157)) (node (node (lf 1794203) (lf 1144040758250029158) (lf 1794203) (lf 1794203)) (node (lf 8389091381) (lf 1022424876948422668) (lf 8389091381) (lf 8389091381)) (node (lf 14967070927) (lf 8191345243114743496726) (lf 14967070927) (lf 14967070927)) (lf 3195139)) (node (node (lf 11208532131) (lf 8043699249423435006004) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 1022424877887946778) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 8191210149419573297200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 9298167918430513791028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 140752723378208) (lf 13758980291) (lf 13758980291)) (node (lf 131957033582760) (lf 8191291218610912624696) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 13624254603) (lf 9060515845) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693858444) (lf 9371927876426256826426) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395921) (lf 140752723689542) (lf 53331750395921) (lf 53331750395921)) (lf 13577312605488510992464)) (node (node (lf 10268876947) (lf 15033171975) (lf 10268876947) (lf 10268876947)) (node (lf 93696104703966975552176150) (lf 138553901154406) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1794139) (lf 1153035863346249742) (lf 1794139) (lf 1794139)) (lf 66528440295513)) (node (node (lf 120957017735308) (lf 7527109346167288709164) (lf 120957017735308) (lf 120957017735308)) (node (lf 516129) (lf 1022425976594284558) (lf 516129) (lf 516129)) (node (lf 12986944728738600517664) (lf 1153018272367902752) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211535))) (node (node (node (lf 172037) (lf 3244383) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 837769594302578742) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 1022421580158320678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941707) (lf 8560181070686570725444) (lf 1941707) (lf 1941707))) (node (node (lf 1171471) (lf 1144008872278605868) (lf 1171471) (lf 1171471)) (node (lf 1071961176731369614) (lf 139651667968076) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085556881) (lf 1044959922884509788) (lf 123709085556881) (lf 123709085556881)) (lf 9445818464107210014928)) (node (node (lf 1677910037) (lf 16912539772) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 123153356193888) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605901) (lf 1153022669609173012) (lf 68725718605901) (lf 68725718605901)) (lf 9445872513900345131228)) (node (node (lf 12819062927) (lf 123156845821996) (lf 12819062927) (lf 12819062927)) (node (lf 1613893) (lf 1022421578950361108) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 1153012775078117412) (lf 141302345441489) (lf 141302345441489)) (lf 3162395))) (node (node (node (lf 139271) (lf 3391851) (lf 139271) (lf 139271)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1044959919931719728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 1153049061915164752) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 12214919222) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 981897976518230094) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 7010501415318493364236) (lf 14698569923) (lf 14698569923)) (lf 2007219)) (node (node (lf 12416458905) (lf 1135030260460388448) (lf 12416458905) (lf 12416458905)) (node (lf 3959840795) (lf 1135039055815180400) (lf 3959840795) (lf 3959840795)) (node (lf 69825364451407) (lf 7674638250666331865110) (lf 69825364451407) (lf 69825364451407)) (lf 9445881521099197104318)) (node (node (lf 1297089471455625232) (lf 8043600170231632674868) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15503794375) (lf 1022424877619511318) (lf 15503794375) (lf 15503794375)) (node (lf 107598678076773038304280644) (lf 8191291208715307974694) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227943))) (node (node (node (lf 1384581) (lf 3473785) (lf 1384581) (lf 1384581)) (node (lf 24741897609229) (lf 113262180548666) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609573945487) (lf 1022438074443595838) (lf 122609573945487) (lf 122609573945487)) (lf 7584211023)) (node (node (lf 14027202705) (lf 1144016568994218042) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 14630715482) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621060294) (lf 1153003977508569102) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 8389566565)) (node (node (lf 12550627475) (lf 1144052852877934716) (lf 12550627475) (lf 12550627475)) (node (lf 1024045) (lf 1022435872064864268) (lf 1024045) (lf 1024045)) (node (lf 17114587355) (lf 1153009475872096282) (lf 17114587355) (lf 17114587355)) (lf 3416479)) (node (node (lf 1351717) (lf 927840485996347444) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1022435873004388378) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498665) (lf 8191246178216592326704) (lf 57731273498665) (lf 57731273498665)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 1144013269855141940) (lf 15503532199) (lf 15503532199)) (node (lf 14698537163) (lf 1022418281489170468) (lf 14698537163) (lf 14698537163)) (node (lf 131957033337000) (lf 1153043562746331192) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1155085) (lf 819749699241558060) (lf 1155085) (lf 1155085)) (node (lf 12819243175) (lf 1144016568390025274) (lf 12819243175) (lf 12819243175)) (node (lf 101553901350691461298454544) (lf 1022439175163199568) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 141303419363561)) (node (node (lf 1237015) (lf 1106020) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 139654083887216) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357895706) (lf 1153043559927758862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 13872496543863466033208)) (node (node (lf 10805797007) (lf 8855274919476792344620) (lf 10805797007) (lf 10805797007)) (node (lf 466993) (lf 1022438071222370318) (lf 466993) (lf 466993)) (node (lf 141302345490653) (lf 8117423164328507850784) (lf 141302345490653) (lf 141302345490653)) (lf 3178773))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 8043708257722201391158) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 1022438072832983078) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 1153042464039993412) (lf 1958091) (lf 1958091))) (node (node (lf 1216014781350232070) (lf 12080021511) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 3288702993) (lf 112158239916108) (lf 3288702993) (lf 3288702993)) (node (lf 8855446076609906966728) (lf 140752723886174) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 9445818464106941382832)) (node (node (lf 2214797333) (lf 17046757502) (lf 2214797333) (lf 2214797333)) (node (lf 94300641405253634983526424) (lf 1135033558256894052) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101305051) (lf 1153035863748902932) (lf 15101305051) (lf 15101305051)) (lf 1139548161054703836)) (node (node (lf 14966513807) (lf 11543707692) (lf 14966513807) (lf 14966513807)) (node (lf 11953940559313576148996) (lf 1022435872601735188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8302034753247350751392) (lf 1153030367264423972) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178785))) (node (node (node (lf 335889) (lf 3408241) (lf 335889) (lf 335889)) (node (lf 1417387) (lf 9371927874227233570870) (lf 1417387) (lf 1417387)) (node (lf 52232238784583) (lf 1022424879901212728) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501005) (lf 8560289170271767347292) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 1135007170716205110) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 1135020364117344334) (lf 12282388643) (lf 12282388643)) (node (lf 14564352151) (lf 1153018271025725452) (lf 14564352151) (lf 14564352151)) (lf 2023603)) (node (node (lf 50031738707979) (lf 131950455947364) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126004372998078618) (lf 1022399588180606988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321435) (lf 1153022669743390742) (lf 15101321435) (lf 15101321435)) (lf 141304358904033)) (node (node (lf 15100813465) (lf 9371765743541136310324) (lf 15100813465) (lf 15100813465)) (node (lf 8486430125394151096454) (lf 1022435872735952918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 8191345251910836518950) (lf 57731273252903) (lf 57731273252903)) (lf 3359031))) (node (node (node (lf 1646737) (lf 3391869) (lf 1646737) (lf 1646737)) (node (lf 3020201997) (lf 9298086856935755857978) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125297862) (lf 1022425980218163268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194343)) (node (node (lf 1812111379) (lf 1008918475777507404) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319140) (lf 126458870415456) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568620961942) (lf 6789140487533087719438) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 2023543)) (node (node (lf 10805797013) (lf 7600869300864496861228) (lf 10805797013) (lf 10805797013)) (node (lf 8523341883) (lf 140752723214348) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 1153025968546758682) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 119858847760436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 1022407286104293408) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 1153035865627951152) (lf 66527500754985) (lf 66527500754985)) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 1080962874669400116) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1022431475628900388) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 1153030369009254462) (lf 909387) (lf 909387))) (node (node (lf 9887797121270128132100) (lf 11543814188) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040583345) (lf 8043708269816829296716) (lf 16040583345) (lf 16040583345)) (node (lf 123709085573321) (lf 140752723771472) (lf 123709085573321) (lf 123709085573321)) (lf 141303419347177)) (node (node (lf 1252030384766599174) (lf 15436144742) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 100617327796375) (lf 1008926170010091610) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1153003977911222292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007707)) (node (node (lf 12819112087) (lf 112161729380396) (lf 12819112087) (lf 12819112087)) (node (lf 1597507) (lf 140754333843470) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 1153030366995988512) (lf 123710025113761) (lf 123710025113761)) (lf 3293461))) (node (node (node (lf 122887) (lf 3391845) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 9371873831031705026614) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301325) (lf 1022421580829409328) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056395) (lf 8191345269503022563398) (lf 2056395) (lf 2056395))) (node (node (lf 1171595) (lf 1035926879402246196) (lf 1171595) (lf 1171595)) (node (lf 16174686377) (lf 119860592590926) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906933904) (lf 1153002877862707212) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 974931)) (node (node (lf 5972959257) (lf 1035947770123173978) (lf 5972959257) (lf 5972959257)) (node (lf 101717040857256) (lf 138546787582052) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101305037) (lf 1153006177068728342) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902529086)) (node (node (lf 999887088542466190) (lf 9298167914032467279916) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 112163609419908) (lf 140752723279892) (lf 112163609419908) (lf 112163609419908)) (node (lf 9445746396616225063072) (lf 1153042461892509732) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3326241))) (node (node (node (lf 598057) (lf 3359091) (lf 598057) (lf 598057)) (node (lf 1400995) (lf 8855473083357955145782) (lf 1400995) (lf 1400995)) (node (lf 52232104501263) (lf 1022438074040942648) (lf 52232104501263) (lf 52232104501263)) (lf 16175177933)) (node (node (lf 10805715087) (lf 12482723847) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 9298239990318203011150) (lf 1482805) (lf 1482805)) (node (lf 16577667271) (lf 1153029266142167052) (lf 16577667271) (lf 16577667271)) (lf 1859795)) (node (node (lf 1270064576834265098) (lf 139646903238756) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 483381) (lf 1022408384273760268) (lf 483381) (lf 483381)) (node (lf 17114603743) (lf 1153030366324899862) (lf 17114603743) (lf 17114603743)) (lf 1157564759124345056)) (node (node (lf 2617548835) (lf 837768493448773684) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 1022405086678351898) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 7305766433879904206896) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506491))) (node (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 12483067962) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 1022439174357893188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718439)) (node (node (lf 10403094675) (lf 1144026464598868044) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 139653010145376) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769369) (lf 8191147080333092323342) (lf 66526963769369) (lf 66526963769369)) (lf 8523800679)) (node (node (lf 14832328853) (lf 8855247897879028072492) (lf 14832328853) (lf 14832328853)) (node (lf 12819325111) (lf 1022401787338113038) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018385) (lf 1153040262198132762) (lf 53332690018385) (lf 53332690018385)) (lf 3326217)) (node (node (lf 6641602578041397330052) (lf 131953475846196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 1022421579755667488) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738601) (lf 8560280138883256778800) (lf 66527500738601) (lf 66527500738601)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p29573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b62e581ec875b17241d645e78b8e179a056c0350159045601b81148bcb171c2f245e38b8e178a2f0c5c70bc1177e2e385de83ff00e40ff42038072080a102c03904090ee601d83b8877b00ec1de43bb80760eea1dfc03b077d0d5e394835686b31ca41ac47378e461cda39ac7230e691cc639187308e5f1c8c3974f7180723dc27b4c6611ed13c2e3938f0a9eff09d41388cd0820f018408387990eed3df637281031eed3dee31e826704ca1b947bcc4cb099a00aa7bbc63d0c7602547694e698ce2176a406c71d0cea118c3a28e6910193dd602684f09d0b101c243846295a715847424ad195a615342a58ad095a72b4c2a78b209ee719ec206847c9ee3019c00f82029edf0124025832a90ef19ec24e86b4907320e443b4f6d8cf6128c23f4f6b8f5e0562405c85d1015135626a86e49ed300d401c82bd04ae0a227b3c2c9065e0c2a7b2c22718710d7614a829d06b93d260308f4901413d8e33d84a30d5d3d8633e826106fa0aca7afc6790e953d7633b85e09eb715d43a4484390ba210a2dec5630b791d9601f8764816b00fc05a4f598ce217623bcc8650ef201823dfc817039e1f943df4f2780c23c9c0fa4f57908221b443d4f55828e01fa7a9c4d909c2071240cc8190f4721c43d14f51829e3cb2430c87910c21b127a7c52d1dc51dee3bd80609e9b073c79bcf370f4d3d2e40d879990e61e627a4cf310eed3d162968f449e8f14bc29688f69e8b14bc5514f4381ea046a3c1caf115fa14ac556415f82be1e0a7a0c4b500fd3cfe023804b05593cf618688850fb321b43ec486390da218c362481d90ca207279dc7b70f1b21c43c64f39903a3cde43287ba9e6b0ddc1bc8a309e672044798c8730f053cbe0a88f2d81d601fa795c0ed00fd3ca63c188730f49252e02087a5023524f62968ae8927724f449d807e929325244a5807e9e4f1f0c3bb477b8ef60424429879c9d670184759881e9e4b0b1403f4f23808e0aca3e2c8650f893c86071807e9e3f0b0403f4f1d82a601fa78dc2bd1e3319f41574e6f82ca39ba78bc2dd05b63b6a78ac72106f62092789c83d10191f9e077807e8fc31f9c3f0484b90ba212a788c5af09e13c3e07784c100fa0b1a41cc8791071202644088089e1b1bfc338873c9e1718ec36f85249dab186c76a4f0984c23bc63948ef09ccf183c732c249068d0d6e3948e6506b6399c16d82dd1dbd3c1e32e87609e0b1edc3d7c8710f5d3c0e75980609ccb1ca4321826504ce3992780c5dd0c253bfe32f86ae8d7719b435d48518cda1cf2313c8510c4d1d2633c87489dfb19f41554efb8e0a1d2276ec7290dc60b6c16e8edd0a4d1dbe3b788769df312243494ecb8e3e102432b8eca9def09843224eef818a11f235dc71f0c361aec76a482382ca3bba3b9c66701560a2a35dc8230e7a1dcc35d88750e593bd644088229dab1c7c28b85150c3e3b523a1c71d0e8539f61ea8e6090ff19d43a1483b8e5239f2412c7010e81186e38d887f11061dcc3b78875104a186a3b8c7711075186e28b85150c361af43964ef38e5209840b28ef187020d62777c72905aa0dfc1ab4eed8e520e041ae44f78e1a04ac19544f189ee1b542784415883210540154eeb8e3a1cb475b873f8e3a1bfc338873e9dd3171c34083d50e12179a773c661057a0a1a415c77110553b9632b852f1dc7153c38e8ee30e5a21d43b9882310fe39d2771c54f081619d438e86bb0d7a1cf425e85129dc321e44124edf883a3b7620d802a9db7104c207802a897b12f44124ebf8cce3afa76cc2b90d213b5e42488849dab1afc39e4ed38b92172c0154ed1899215ac293480590ba2012767c54709f11d963b2878d01653b3673588549d97220c3b7882510fe1dcc43a852f0e5a1af42894ec98cda3b1e38e873e9d8b0ae43494ebb8e523aea761c70d02560c9275bceb710fd3b0637184f8909321b442443418682189a75fc0ab05191cf638e873c9d7b120c3474ebb82ca0d7275cc8231d6f220443a4eb581fa0452759c8530ef53ac61d383d69d5f00e411d81e704053ab618c833c85ff00cc09d810c85eb0bd436782fe9d571e640afc8730f7105760af800b02b90d5616783549cc31c2c7304ea9806e052c03f4ea783ce0802752c23d04760a1a751c3ef07e2111a750c72904b6191274cc2571d310a0e01a8283088202b274fc04b047e01fa74ec4110c893a6e1f88469097d3a6634182ac9d2f05dc17e4e9583060bf23e1c8730f85005e02580169d2708ec02581e70445005e111801700fd1fd643887f4895312a403f4e7387fe01fa2acc7270ab239ca748c68909013a3e0b881730055163641b858c897b1dbc44144b7896e01dc25e4e8d8256071a745c487080e10c2731ce630a4d3a261e8802a9d0f121c2c84e85825613ca741c7270a723a0a740c53b02ce1c8c7404e8382ce3a062b58e7f8992148273ec35706b21b3c31887369cf71e9c43287909cf31c343724e778e4e10442924e758e3a19d4205873d0d7e144a736c7271cd920de73588368acf1c9c26485671ce7105c28f4e718e4e13242b384170a4d1f7643c87dc9cdf096c1ac4e6d882e1324293484f8c4e220c1a0c879109d0cfe1a08079067d39ae440887e9cd31dc44444e678a4a1b8c1ad4e658a4a398e26784d1005539862e386830442179a72fc7070ea1183e0398079058d1836306807d0c1d) (ReplayFast.packedGroup 6 0x1e8c08c50858c62190c226508385de0452840c4010c2541fe3f187ac88ff0e841d9447988f211fa83ec67f0ea141ee2c58e52a0f30ecc3f9878aa0ef01f4806507581de1302435c86b1ca941ce21f84c0a0e303a425f4011823200441054fb58a723ed2837c6290c6e1132836c6671fb941ae3f987a0a0d338040c28d2c8ecb021c3b2506784860a32832c3e10ef13b06386812b1d8213da2f0c70b0d0608842f050638c5e190c14350618cca417e37a8736865310dc220864486430ca436b8320a0bb04ec82dc0f50231409606e9024a0b303d408450578216002c04c50558f921e22418c7931061414e093802aa0a31e94827c79902114136288903ea097002c04d504981ea411e08487970f462132822c7c90f3d410e3be820ea077020c81d50419e621e3a7fcc10b1ff2046a81dc0b320761e3a81fc0f902b6046c3d387b2a07b0e9c1dd503b9e62026a81cc6e10da60c9a81bc4170ada149a744cf79202613bc0938e88a06b096c7c282cf05b60a2c14690338486080a818c2f905fa40be1228200a05b04c480f80f920571e443d3811aa0531ca47fe87290e4640a44f0c9e106c2260a814c7290e46409e1b5835f1335409604580aca0472bdc2968aeaa043208438a46198c323b1a80fc087016540763d38118a0370fa464d501982960bf2303c7770fa6181a80bc319202b051c1a24999a02a271c1b18998a02b0dbc1b08a98a0273de427950118dfe1cfc76b8844a01f1b8c279500d80f60d12805c6ff0e7e3e1c804c8211109401e0ef81f4a00b02cc0438bc2a00709fc1005001977a3ffe1738c269ffb0dbc1b1836d12e520de3a188370b213fee3678eec9ff31e643d24ff784c20d527fac2331e053fc67818ff09fe71be43a04ff1903e140a7f7c22106553fb635f861f0a253fae12d8eba9fd31be475b4fe783de17427f2c6810e120f542ef4fe38dea1cc27f0c25705153f7e12b82ae9fbb095c3224fdb81a202827ecc2cf1f613dee1678f7b06a93f5e19987169fab12f428b4fd3882a191275bc72d1d6e1d027d1c6811f45188e31185129fa3022c0154fcf8cb21cb27e6c2cf1dd93f2e38485e09f93099c1ac4fc790421c5a362c6c510e93f163bc87909f8701f403c850c9f831ba47344fbf8c860a2a7deceb90a2d3eee0a783449f730b3c17c4fb78f321dd27dac4111f413ece33287369f6309847764faf905622243a04fad91061dbc3964fab8ca21bbc3964fa98a861cda7d3c25b06a93e960fd82868a6b104429a4fa387aa11da7d0c667015611327cfc7f910253e7642185ce9f3717a427d87129d5b14f475641dd83ba16fa7cccda31b3e116467a4f978fee1ec41da4f9587663e4e3f980609f2320cc433486190c2220a7c7c32d05ed3e363b788689f17054c2864f89849a18427c3c6eb0bda1c527c2c25b1dd93e0e3bb8f5b8f96082a7acc5290a253d461308eba9e9308e4115885a9e8704643d1876a9d5b198c3974e758d0e3bea439c52b10e51d3e343874e9cd314c4731c6570e592b4e3428efa9103150c331873490f3198c2a1872e90e7102428945358a6a147a438c40b0a2521b6264851e8c2b092c30a44798c6e11e2435cdd50bae38f2432c02d1e91217e3938e6290bb153c73a485b8b8639a2429c70d15a50d76394835c909b01047a148458b863d62420c7251eb520fe1248f50907b051c75648258e3a20922e7c5c10b9d17662e185d883ef00c40fb41f9806207e20fac03103e90ed601983b4876700cc1d943b780660eda04ec02d0139027e016809e813300b404c409b805a026a050c02d0141046e020811a823f010408f411d8082047208cc0410231042e017810a816300fc05840b3807e02ca05bc03f016d0836021820c841f010c107420b8086082a109c04304250436017810c8423010c1084109805e04221e3c045078d0f2602283c8878b01141e243cb808a0f2a3a0c71d0e81176e2e185da900721e4401483590f220fa362c8810d8920ce44088448faf22043eb401390a6004a3f7c8530fdd1f1e42987c68f0f214c3c3479390a61e4a40ac85310291fee42987fa8ed321943b447ed90ca1fb23e7c8650f9d1e9e43287a68f3721943cd47f990ca1fe2403c83d100d189e42e8626874b21741d2482d90ba216a410c86d10d51f5643687d4902f21b442047e58fca20d23ffc7e510591fce3f287f28fd71f9441047e98fca205a3f1c7e50ffd1f4e419884c8fa320cc3f147cb90661f423e4c8330f911d9e43987668f6321cc3f5477f90e61ec23bec8710f951b1642f86c4874b1fa41d242558fa60952030c77f00c11dde3be80608eeb1ddc030476b8eea0182009c76b00251db63b680128ed31da400947678ece004a7c0c1ef0ba521fe38e887e86a71c841a9472d8e361cb23a2c71d0e89145e38f85168a371c7c28d45138e3e144a28ac71f0a29146638f85188ba317042e845d38b82174a7afc7251ebd3d762e38f5c9ee712747b948778cbe21da737c7291cdd3c6e12b8f1a8e931c943a44efb8e4a3bea75ac0371d693ac60268eb09da31c9c7684e7f8e4e39fa1aac72906a93a9e11d8ea6850703a414142238096088a1ebc04d07ad1d36392874c8e971c943a5474f8e4a1d3a3a8c7250ea1397e3928e5e840300e410045238e4e148a290c7270a41149e39385268a3f1c9c28f45258e4e1492399c7230e65)) (q (ReplayFast.packedGroup 6 0x604052818904fe0bf4891914322820e6450a4a138b8e284a50ac5c718c6305c75982e71427284450a85f11425450e36586e105fa45041cc8baca2831b7c3708249068e01940a381031da5448e56c827f0c7a3b9a7b2d12319020f8c64d4c1398263d94613513f85ce401a89ec6a90c192b6633286cb0e6e150c2e483bd0a8218f489a86330dbe1b842e3828b050e0604052818922762b6486c824705f2184c034807b1da60d140818319055544de09f8137176d2b661cc911315b244dc6318bbd048a44f256cc633025a04fc0988137176e2e8428684e107fa13743598ad8a26f44dc1cd8baaa26f447489e8067048a3b4c61e8c57185a03cc89b513d8dbe1b842e586cb04060b7c17c913d02063b4c032913f01ee03d45e1513f82161e5c3d1839b068a2f2c1808118a27b0e6c1c79017187d44ee31e91350dbe1b842e385cb0d96012c75282231d5e3b4c17c831d020544e618e8222a26f035c1f380430ef544d601c8035051944ce0689131810a0262897c5cb206544b60a6850ca257036c0668b90943f06941594a1b943e286a894c2e713f5449e17182e1174d406619f90190689304e119822d1825449601980311835448e1f583e718f13c9e0ef8f26a243034406c8b6aa0af1e6482b511f88860ef288ec02f00662ec256cc6330c7611dc56c8bbaa23700bc083511985de24b288bcc9b0b1632a288ac043007e2e12889d113189e08a461c5113846e08b46155111994e301c605857f1809329e6538c910b02325a653c58b0b06329a887cbb70b162ed2886c15307e61432885c7a902352b662e38bbd176a2eac5d4868d1766115c2eb8ad8a2131aac7c4510780ea01cc1a3510580f601f41a351038092040476950a18c924282880c5c7162643fe58285eb161943f65558aa721f717b455250f9826a046c40c8500943f17ac50f50f781923c0a87ac0d1010a43ce04c815f82be073a4e8c33313a143c62e3824d0c2601ec1a3492d8b9624b2877cc5f0e223292598d0ef165617e459850ef8bda17c459650ed884e2dda875cc5b18ae109c5b150e98b9a3002873c131023543963f787a8a1c701140208bd0a1c31b4c36f85c70b9213d4279846907ad437e65d8cab0e22319286ec7470ec141ce86d8c0920e6301a86dd0db0b16162465250db9926161c64850d98b96435e1238202a1ab17241dd50d39e620262868ccab193e162c60750cf887643361fb83b8a1970b0c12686b0a1930c1c5e250738b0a3012276c03709d9405636986e107060c92796c3f701d210f42604f0198c60e746274eb3982e173462b4e6d81d241ca4acc0e9097105ce3be876a82e305cc0b88ed2925b0914101489397fa2fdc1728ba48e93303c632839d18a1177615e86b089db03fc0468ed289cf1d4c3a442f387fe1aac07784be83d719b437c8ec680a301040288cee80a73acc2804051808633f40228d0b00a20c7468184e11a2207ac1fa805283d7010c67e80451a161774029cd190e22249a028c0451a16139c028903d1a1101461798ceb09ce011468584e11a2213a40f5804319fa014445b8eaf19f20b941a18d0280a3345c004800700a2014c16f86f5021624b43ce87a10fde1fac1d98501083e14c42bb85810afe345467a8d0f0a8a03b425c817b1cd90bce27380451a16138468881eb008633f416d82f305e233e4681903d1a1213b468c85dd84823c02276c7110b9a2562273c0451a16138468884e91a2e010c67e83cf07ea0fc41f78e931a32343c6848cf90afe1734004805100a614041db831f8fde207a0f5c0451a1613842768cf5028a34440218cfd008a342c024831f03d6177468c83cf033e341c80a8fbb1a060e443888d0111263cb20f5c04319fa01146858b9f173a139c0cf81eb1a0e088c80ac23d047e34041c88d02863f010c67e80451a162e7c5ce831f09cd13b60228d0b173e2e7480a84e789ce13b43725015808633f4864831f2196405468150cb873a0e4c68082971a0d432611e823f1a020e746814ebb8f32042a75ac23f04450b6e0a18eb484cb0b6c1328ebaa18f199c14650c58d4a1a7432250c38092011c0e34edd8dc63b7242fc64304ca099c42f4fc786f220941998fc7110943063808ec6a12f425c43350bf8822147a85ec1490a19009e01382028d731e4c3da46b78d7218a435b50bb8cbe12b43574eb98e5a3ae44384f8d8e5a3e343894833906621d285cc87d105a1a3a76ec527083a3b7285bc3d50e1213ba230c40708c142d62fc87128aaf155c73f50b3909222141c58ec6a1631d4c3984f9d8caa0cd40f98f9ca15f0de476350ad8aae14d2855c573025613c2854c7151042216216ac2d51d753b663278ed89df719e477d43bf877e37b2853c3fb077d42963ac8eaca1470b3437250a18cda1be42fc90951d8d3e3e4438885108620842e8871503de3e3a84fc6d705ed426684c8886a04340844424f9d8ba21c5441ac83510d121be7ce886e9fcf210c7f3509d85a6044417c509b851e0a2c0fd825d005542664168690a12f39ac39e4f81875e3e027bdc7291ef54256766868ea12726bc4d6852d1371424617281f4a0db1034344906c8f2b1f8c3ca445181ea042a224c4510c5e1122222c445087219123dfc0d90f7e124a847c2db04ca3bb2846c3db0742042483583b2a117175c106508981b21eec0e74343828e08fc18e8342a10f) (ReplayFast.packedGroup 6 0x4c4020918fa31e1daa8d0c31d0689057e0af809aa33f1ee40e7519d87ee10f41dc519b883e026a8ccc041232f3c0c3de81cea32b175c1085193883e0ee2147c10b210e1e5a142c2850c620a3a8c8c0f321cd463e3d1811aa31b41fc1e450e59cf6046282ec3a120ba43941db40e582a2039240dc503209e206a18fc31f0a0145be0a9916ea31706241455189810602c28c3c3a707de0ee2418c43d09711556067845d0af6144405988310aa946163d7815aa3070354213809aa303021404d517f826e45ca8bec3dd078945ee0988f4d0235416e126807ea0a304bc828905aa2f3020c8bbc0c9016545d60a98344a2e703d48a8517187420f1218dc31b06261b928b7c24d068d41960229064802b005400d807ea2db0f7422b8492a0af3cc482b516b885a026a039c07300ee14328b4c3fd01da12e28b3c04507423e528b2c24d0c25458e08a82ed05e21b928b0c45d0165457e1fd83ba9e8b1164059477b805e1dea238c3a10bae0f1a072c03501ca01fa233c46708e21912569c3fd0b5e13022b8c57115a51e0e7a2878315ce14c45504f459e8a1e0a8aec56d0a3d415607b908c813f027c82a9006a2b703dc172810a813b09cc04e51598b0e3ce60e78f390a01455e02183e10bae1ddc3e5820e9e9704ec0848f4b0a0107e611381df03f145560979048a2a712fc25c865f089d45460e78eab021139ce0778e72a29f00cc1f28f02a29b021c058514b8dea080a8a3cba90bae2eca752cea5052e0c94111514587320e6c61e514387320e3c62a514181223b4a893cbef0b162faa3c4c63d0f11446e024804b2071440e05f8094a203162c62e4bbba24e305c1738bac975f032c5c84b2f9cd61d023c4c28d225e0a2a2fbc68d18090bfe5d2813b180d001e33286cb0e621cdc36986df0c7a172413485430a820ef400385f70f12300417f817f03122f7c1458b5b010a0dc404c8c0501921ab483a84b717020ff41f8846f09dd0bfe00387890bee199436587370a861cc45d28b2f05fe0b7c17382e317ee24b45fe4b2f8b920ef4600863d0b8e09a40c0828b16b644f46068371180a1ab43e8ceb322022c0c3cfc5f116010dc621380d501410bfe0038789174a199436587370a8617241de8c010e6218f42e38bdf031603dc05282ff181a1834353913d180a0a1c5fd83e32276091c06d8bf90c26010c1148401180e04ec88d42ff8f12062c05280070cca1b2c39b85430b920ef42a0863d226a1cac36f86e105fe0dc40818ed300d2019428643718c6618ec37085c70b961b2c024814909c21374769850d1806302c094807d07fa0d141118c0508ee0be45fc84570bae27c217fcbdf174a300436f86e10d9609a460382ff0f3e1f441b8834d17fe2b647698103165e2fdc17e8b658b9a27ea597c27f17f60e5c5fe8245202d2b662e38929122e17b448f47898cca1b2c39b85410c7a44d439886d30c661b7c370872302f6061c0c2828d0516090c8978ad905f117de00386650d961cdc2a0863d226a1cc436986330dbe1b8439187850f361e24597828d0516090c8978b6502f6061456c85f696cb0b7c5ef817f174a058c5b2810b025e440c5e24b6581e603d4769804917892cbe0c0818717bd1e263c2879b000e199436587370e562cbc0c380a503122e9407b878917fa2cce171813902151e260aa863d226a1e244969141050d1e265d280f70f121f443c2879b0dc21b2c13482df05fa07f41b8810b069a04bc5ff901717892cbe5978155000e199436587370a8218f489a87310da618cc36f86e10e460a341458b5b0bee090c0c28ad8965f055433286cb0e6e150431e91350e621b4c31986df0dc21c8c04b828d0516090c89785f705de062c56ccfbb057a0e0c3b08f6f0ea206840d28f7c942b04bc82d495b8da61b841958f6f024a3dda4abc6d30dc2068c0ce832a8bef199431e828b051a44bc2e386cb0e6244f437080070e6e44d417c909d030a2ff4606838b17fe171c15e829d1d663ddc4aa895b0be2255a003c6650c7a28541468ad9225e1b2c39887370a861504121800705de17241de85f70732315a2fbc38f04d22b642e386650d961cc489e863d142a0a34121912f0e6e150c2a0800702fe0bbc59682bd0bed072e3c281cb0ef12cb61cc8c628bef00cc2e38eb307ce0e645b18be518aa03440428297013230b43c28043045a1de40e58b2d165617c4597400785be171c89e81c90b920ef437086cb04d2062c88e82f9057a1d848a2800716ce0f9c1c78b65052e450c065829d16a5001e3b085c9077a44740038bb10bee0e3c5d745f787ce03443b09017052e1d1c5d08ba917760104098822d0ef221943dd8427039e2ed42c0907507fa2eda003c0d10b920ef42e3813716661e14798879b0216001c07a838f228e3acc1f391010bee1dd28a3cc67202e2f3a599c13701a217241de8099000a002c041810b0f3a0e3c8a38b3322930a745c64b338b8e3acc1f391011e0617de2fb86011665451e36986330ea206c45c551458da618cc5ba8c81177a03448a280a10132109c0418c9b173612dc237829d0ea1451609b87850f36042c07a838f17b6405c639514396aa2d7c09b8043045a3c0c3ce810b071e03d45b2901716ad448e1fe850c9d67171c7599100957717ac55d4eb38bf217b45854a158b8e1994365873115b244f439b85430b920ef431e91350dc2))) (q (q (ReplayFast.packedGroup 6 0x10c2948c0b31e773cec0e747bf82621efa0afc08501a2057a947c391073a365a946c0f702153aae75581cea51717c437d8714a5130e243a841ed85ae07b2943c4171ddd4a161c18feea5070e0c76152818726363293fc0bb01e149f637d85d8883b058420e452182ce156c290527b8b8619cc313527989921b9293bc1670aad49d60ea85b6a4e704ac0e0527185b200aa937c4fb10a549b634484170c8949ae1c1832aa4d3088419152678e16088419352398bc248e473052658cc6471a931c0d922f5185e03d80790c2d4986244868ea4bf095c3b9525d847e0aa292dc6831f9549662f491fc8953081c196832283b714fc05581db095148ae29f922aa4431f243b650c785a24882837c0ff02292d3e03483ba83b7076c0898b4e8953199c31c906f218e44d40fe84a8a443096491052578d0e0e1472f49bd86c226f292ac39b071a365a74ec65f1d39494e3848f5c9df3039c0564edd8cb6189a5a7c53f0156064a5a2c66f1df1298e2f8869093ab2754510832f14c5275619989d490bf217c76e8eec96772d3c59d85ed16892d262fc8b489de3096c7784feb8a820e047f54dd98106026482091789b2337641cd8d90a4a31f5c433524f881a3bba926c6290c6e111a925c24906890ea61d483b894cb0e047fb49d793ae288c1978a64a49301341e9802a969b17ac5a6524784960b1a7f7c70b1fdd2ce62f88b3893af0cd419989d6a48b012402381c4a48703bc1634f2380963c8a920c26106b305941ac523f8df619ac2f885db1f221c524eac33513a948f61a282faa477158c06281c29ddf1a2477750c186f243028f7c53d23dd3f9e2fc86eb0c9242640f582b5110e3f9c1435239849a0fd430b52378cc21ad291acdb504ee337284fc6c7213d3e9612c8fa4a4670b340fd81eca463088438585e1064617a41968714a45b48b4917c37706ea293a916ca8906f228a205ec0bd08f139d62af8e74a45702ac0ea818ea45319f415e86610d620a1c2f481ef1dbd07b612f821b03d9489e37c870114953b7e32886ef0ba113462fc91fc899f1b8c1698edf0a4d106e2ad853708351076330853f095a02ac75f844d03f63b6a20dc41b1d1e148429184d1083a00aa20dc4cf0836147a912c4110156199c22751fd8dfa47f27dec4090a5e3ef47d55223a0320bda910c1fb03d9487e0b28f81859e3e12257c4ad015642142248f811d7d12a625784a8a43b426437c8397243717e490cd02103d5485e37586ef16314266336864903d617e484c52158cba19944da521384b60b528b3c2570cc21912856c4c9215940ce33390c720660a2a854d0a90d213d062598f408f3f17e43cf4e898ae63a22427c71d109d3eb63258fac863f0f9418f5159827e456240dc13b1035458e1ed9166813f089c04f5157845a455a8a8c14b22c53f1e37c8fc6a27718ac89d4f9d826e4542379c6f31f39476e1f891daa3b303248ec502d81f240b28bdc0f922f515560438554a0bb0f7c82e51a381f2468a908c131039d42061269080a18319b486051d787ee475a795c0491e55456e09c915a9e8b033c7a2409d81a602728b0c0cf22c111c61f38470a41f04d408d513f844e44fa865c66121954836064903a88ff0f7c23f5091826a1142845c22d21153e1e11890908b8b1bec7c343a58b8a0e9283ec70320f947d607391f4a4170fec1dc51698b6245a28aec41722b9401e11390068f1318ac3c450838296420a801c24320053d2637f8f4890b71bfc42d484d825e2132422c6ff10892106382884080a300fc028503d87de40f2904c3f921a93ac61f78eb09d4f00e475351d38d120314159484f8b86213c39f4fad9f5a430278bc2d323a505a676d8f1702d23bb28fec3330e2940d68fe920914fa191c57a8653154602ac0b290349fc30af47f05209a412191c9058afd238e2a8c3298af4a417194457a520986be27e2903c36315f948160e981d100fd480e08882fca403104429c8522a3ff153c28b51fd935e195457a51fb8a2e12f43a251f98e16179a83ec57520f947de200850c9e3b092478e40258772009405651f5848609fc16351f3848607fa8f8c3ff0d56092c30b51ef8cc61cda2f2c7090bc947b602081350ef147ae03e80770cfa0b1a0fbc1df03ed47a62b984f0a3cf0f1400780b2a3cb1a2423d51e381ee04ec08451e182821de28efc6610d65002601987ed0ef200241d951dd8c72190c24051db85e60f548ea51d9885a40ea8ebc03b01d210f403f8021077146c607491b09ce7092c73951d58d5618528e9c2d10055474623791cf81c612e28e6c67b081a197c322442f8cae1024297842e9e570514795431f863e0eca8e5c7051ebd1d2e34383890e95472616882d30829471e2a1905ea38b3e14750816b82d605a476951c38b92171c36f86d309de47061f883d6a1cb407c07c90e485631e343d180b300160462154c2b10c720aa28dfca651cc22d2a7f5cfeb0cca1b3c39b51bd86aa1bd43188736a37714940cd851e90db15ac43651b982b61ebc3cb505181ea41428dbc3e30742115c1e25059825e4162282cf03103e14128dacf31230146ce38882e5140146c621e80aca35f020c064809a9eb73d6c3d5517d874245f28d6c57b0a2215428d5c1df041546a601983e31e0540b604380cb026240b481f854922f5469e1f9807ea34b162c0e74f45810e3d128d1c02d01b2) (ReplayFast.packedGroup 6 0x3c560978e889df7059c0df455f8abe3bea744c0f51ff12d163268b44937b4acc3b046698e124c42301c25706f70af415643118c060dec37e83111d8e19a439f8f1503d6453c4de8e89242b19743ac85410e693a262a38b0b12462484062870907aa3f942f3847909020ffc120821d094a106403f850b1d1126f68a789bd06f61bf41888ec70cea19a439f8f1505960ccc9288af70e120f547f28af50bce17a43758207242a47f2928c6fd0a962bac38483d515d2179c375820724b24856928830aa38f2bb42a58af8a29f180c8a7854106f60c440f586fd1d8e19d4301914f0c422b128a7c9bd06223c541bd86fd1d8e19d455f854b158126f6740860386c6453c30183111e2a471c1b192c30a9626f28e3c37b0dfa0c44763867506c6188c56446038c060d8c8a7c3111e2a0dec37e8ec70cea1cfc0f589138a8e2c3c58a8ac909460f5494b489d906a4c8a301c36306f61bf41888ec70cea1cfc78a81eb0c061f7657e854b15e1180e3938b0f162a2b24330926c86230d8430183110dd626c2188c7dd265e0c442a08737110a0d8430188211362134490a4311a65e1f747d488850fb20dec16586fd06660c2c103830d11060d8430183111dc2208439c8f070a5214ec4d6889d135e267c98a854b0812145c35e84c7098a055c8fe8fd70bd204d408d925b0f4a4c944d947dd86c2180c99786f506be25e2310c65d0eb21cd230ecae909a22bb2301d32f0cca220c770931325ca41848e385410c061af43758af5154a4c5457446038dfa22144109313265e41843328fe30e7215043b087d906f60b2c19991fd061617a4103860315ea17149298af68c072214410932f26264b9483085410e7219947f187610dfa221c8e3852906663f5c8fe85e90fb20dec165830b040e4ccc116830d026a0fb434582df04d20c44444877111061f7442187210a96187431084c5098e055c08d87ab0f4a1ea43e487d3200e180c2e2914f24a62a9a301c22d1226180a999cae90b8a494c5755313a65e19944418ee126261b9c35e86ed1f521cdc4f2853b0a8227dc98a89f8a627221441091fd0fb20dec16586fd06660c2c10385e906be27ec2e29312a64f0d7c4fb514f8ca6174c8a781cd264d180e9928602a65f0d8c9975331857a1aca997c2cb0dfa0dec44287d910420ccc1858207265e1bac583532f866647f42f48b0709a2171458a9253161d287e0d38a1ea65b385470885891b291776330867d0bb94cae33d847aa653123432686929d0f15347434461890e1182993c48f0b21186643488670ede39ac30c4fd38cf63f4a910c031244207e2188c04300820c42936c5c724d94c9610487668e671bd4399530f8ae642da7f3cfe713f547ee103925aa16b1bac85a44bda61e153c25e462186a6188431291faa6471bac32985d0a64319947f1531f9cf6453298ec3ed0ef14c6e199830ca633095c33e82bd05554c5e32182aca62b152c4395313a4b627f292cc54b15d62afc92c8fe4a6230f5427c530f8cea153c3a2530d84ae0ab2985c2ef03254c2633b85e28c1318243848677079e177a983c163017e070a209c0a708261132980c01d26014c1692485e6a607192c396530180ca045297fc2491d513ea63318fa88d8b17043628faaa5fb012402381bca5f7143427a52f9824247da7d6c3ff0971218e3368fac8c47059c738461d9e2a188c442861d10c53b762038edca5ef17c42ec52f58df22142311c71f0e7a22143118882a5e7171c3068cbaa5e340f422352ef9dde190c15752ed8ace05ec73850bf8c720a2a29cc539217d186630c872ca5d717b442d4f9b9fca3e6c85b510d89e6443427c52258a7248927c2c16d1f0949b612b926ca4e303348a642d785ae49c2974c1671cfd4b9e06581cea453095c91452e58a764182291c4170ada148a73fc56b1cfd4b6e1c08e088e9b1d3496d8750a5c713242b48526a5c3190c29252df807200dc17e52dd8dea428a96dc6790ec515be2b79256a5b319c44274ef182ca3bc2783c7331e0e1cda96bc221070613da746c3831d194b36166928293bb4b344ee836d15214b560ba8fb08c47218c770862290db104443652d386c62c82762c64f1d892cbe59788668e171c2c7ae41f383e619542e952d18ec2220225ec4bd10e14b3e2f685c51f22216a966c36306be283a4dfd2cd141e0dac4df52cd86da0dbc4be52cb8f1a02d277bc67d1ded4b261fd90d4a2cf19f48b352c787f21432962c6cd09f14b0e1b18f5f86c226fa3a5c5750e991c1e382874a870f1c1c1c38f5ea403059c90052c1893a1034225525f857a497a95fc2cf04b6471475f81fb02d1397e1c385751cbd0a3e07a812f051d27064e085ed13894af60f792bb84ae3afa95cc2cd02260cec17c4fdd8cca001c7ee507d871241f295bc5750ea14ad60e4818a93a30cd44e852b38e0a15d4944c68725113f5e37e8fd6a56344147c552778a6e49da957c06300554ab60a58114a55705b47ec46738b8619cc2058626a5530dbc4ce52a78f36204a952c1471cc94a8e26792a18c761b9294fc3731ea1133e16884ce8937158c24d4ddba502376a939c3eb0ef1493e1c192728937126c927529d870248ea3b2c765101d28365328a0ca53707bc15a824f050d4a66025804d0bcd298e3358a62a52f031423c5281a50237922edc66b0be21bec2ed52958a6e05b42ab52938c3e)) (q (ReplayFast.packedGroup 6 0x270c53b92f90dce21b41b186f90e7a221c421865106de39dc2fc921d0716408273bca83216a26d2436c66d0cea126c562461da5f229dc4e186f90c3a19d439e88830ede3eac13386cd14ca0d8c2948e7722b9187697c8a771386194437c86e71daa48ec29492f91daa0c4453b91cd0a5a3b5497c82670e721bd437383790eba3fcc442882110da47f42f48abf1dfe18728e6ca6514f93b5697c8a77138619443738ed525ea19b42fc888720423e364168f8ca2bb29ec2968a7c9dab29dc4e18ed51f5614a413386f50d9a1b2c3648a6525e241b48ae91cd21260da454152f194ee2994918c36314dd3b5697c82670df21b9c367887b10ea208473587411e1a0dcc76a8529268e473451a92311585473632f840d018a127497891e49dab29dc1b188751cd63c3477a887b1042099c36786cb0d924c649a68fb104c2055476a9347239a2afa9a3ca4924722c2a98cd31914514cee2ff92eb84623b7a74ec36314e129de97c86f90dea29dc3a0837706f24d1c5434a7784ce4bac32f92f90df21ce44e186f50d9e1b2c36486c7110a220c3ec8ee114ee17a42f68b0f0cee3d7498982070bc22934148831106f20ccc74e8645150e0c2c57884050d864d3a53bc8851042221c42592f90df21bd437391fd0e2a293419692f913861bd436786c714ed4bae97c89c30dea1b9c36786c726762c5497a9021110e0cb4199884b149a29de1c1934b064528f653b831114793f06366901284cf4bac7e082670dea4d1e4118a4ca5d74be47e082670df21bd437386cf149a2a1c1bb8741110a20841c192eb24622c3a7e0d2f90d9a4d1c1b1934d26a2299c7e09352a6334be437c86e70d9e0e0c9759231150129d637c92f51e1a1cf43a08a810cea0dcc4c88a2714ea088498c535184ce4d1c9a692f906c61be4366887b10ea20847358f0d0e7a1d045408373202619d437c86e70d9e48c4513534784ce270c367935126aa4d5c51993471f794d5e4119350a6ab4d44133882314814d464e192f906c619443738a7b14ce1be439c8ee50a5e3adc7e6c377245a2aa646e88e1012629ba133d2f90df21ce44e186e706020c449a8865126aa099c5338a7b245a14bc75b4267a6aa4be49a889c30ca21be437a86e706f20ccc75b8741243614a43c1888502ca3f340ea88211f02063c318863904ce2aa48fe80ad1df217a425a86b2a6ab4be49a889c30ca20c4418086f90d9e4b5439c86e70d9a299c9168eb70a624d4e2908a7ca6a34be418886f913861bd437386cf0d8e2a1c1bc83331fe6486c4428883162a1f644108ee123fa17142f48b0f1eba081c18586c325aa0c445438aad15e210249a7d3470a354d3636792d4a4770de475b4aa9a5f21be44e1934d15522bb47658ee51f7a1d04562815506e648ea9a6c6f516294bae78684a911094b8629b816d82da4b847e644a99042212497c89c30d9e1b1c97584a90b893e6e2ae8f9aa697081c11092eb161d42d612d8ebf095e00e449181daa0131be497a9009216905ce0b98210904b0de441252bf8ae64afa9a0c36315094be69a08a65150911ce3218473056548ae15a82ae8cd319a497c8fe4a10b14b457d44af8a7e12ba20ec0ab095a48ac29f90850839158e2b18478a6831bd49a053498d9a14e62b58538a68b0d8c54053438a962bea9a0c363163149a63368742a4730e0c91c926893874d0c9a0934506de487c4e1534782aa3ec29a2d34326820d8c54a5343a6824d0c1b18a7ea687208c522934325662c229a1c31114ca29fa7cdc6e70d9a3e6a0edc66703b54afe7f2930f25f219a2934c6cf0d8e49a20edc1db257d3e361cb86909ed73dac3cb48338df6192c2f88f8c8e5b192c2ed88330e594d0637a8b06a67f19d42a7873ca67b1b3429050218df2408497a50ff8f3e43fa99dcb15163217e458353398be217ac59f533788b2358a82dc3ff20b54bbe19a86ed0e2940de20b8e909cef059c73b501382ce40da1e8c6f90e7903ae32e872e812704ac38685730d1203141c18e8d038a03ac1e8821b042a4bbc80990ab09e6024c1e686e3055e20fc19252ef82a201fc1f983fd08f10f461c185731d8213dc8e983d104c60b5a075c0c50d1203b407592eea15f1c0485753358d661adc32e875c9e4f089c79340118f4e1f3c0084f37839e3cdc50a533387f200ec02380e11e3921be2e285ed10dd4cbe1ca8e08820f04ec07b8106a64b039c16353138cbe1acc35884ad0eb94c46206849d088d004e00987b502b13bfe24e867b1dfd4a4e949868e9eaf3b7c7ab8faaa5cb068c15652dd81ea1dea960c4090c4d4a5e2a08760811f0d8c0474ef78e523bda943c72325b93a763938e9c8a4314dc290474b8e0a1d2a92dc65f25813f763918fdca39315b49434f8f80863d0a400c6eb1f1d023e188925b163a023c188929726424962169c4090a5610c2047c31125ca1d6457f92590cba0dd419983110596417c294926d0dea197433e893712661c8c37e800704ae0af48b3828705163e940478b0903de025c7bc8653113a2c4438486e505a647249828acb040e3a2c18587d7100122762f6889d0b894b961888761252e15048309258a587197c358525b86222abc1888b1d0622496a41ac8350b894a5e188926d86c226ea92dd26524b30d7c502525387fa12e2928c6650e69453e24e84769ff315043994e91818a3a422afc7570abd) (ReplayFast.packedGroup 6 0xdbc58e40b9817221a43b78216817307644e18267126e24cc07d92f90dce47f410b8a4f10fa210c99181ef03ea1c4c38c86fb065a2c4436786c703da02e493341f584ce07d497c80fb0dce47f452786cd24dd085e13386f5163a1b9c3678e6306de14bc1b189bb05222bca0fac26725f21b3457f81f5090e2b2c95f8b110df6099c37392f901f62bfc37a8b1d1cd221ec41081f5090e2b2c4e1848f0ca221f442185cf0d9a107c8098af30ae615141d88531126a24c436387130e2a13ec2bf81410b164cec3b5878d1f7a407c68984f3033a369a0fac9c30dce099c37a8b1d15fe39a443e88050a62194436681f51d160b4c565901315e507d620f86f503b2099c58e8aff0a6203ec0fa821704de1512148cf85151109be4e182670dea2c7407d86e71cd221f442192f926461b3c13b8a771375085e10b826f1cb61aac725426f8d521ab472442179be638043538dfe83eb025c97c80fb13861b9c13386f5163a2bfc734887d10864c8c0f782b503e907664e182670dea2c7432880fb25f21b9c58b81d915fe39a4298848d10fa210c402882d26461a5494981ef056a025c0fac273050a26ea0ecc9c325f2099c37a8b1d162e085c2948fab10fa21ec4108651105a09ac56581d90cd607d458841d984ce270c97c86f5163a1944416826b159603ec37388430b9e4c8c425871b0b820b7c348868f0842189c0ec87c10fea45f40fa927d162109ae3378472842f099c37a8b1d25f22c5c4e186510dce1b3410b8acb0cde11cc42b876f1cc614bc57992e114e9085e13386f5163a4be458b80fb13861b9c366855915e614bc7d5887b10421d6c72d84d10c1a48e452741f584ce4be47cd8e7d0dfa293a0f1c3f507ad07863308fe083b308bc13581e103e903ee97c89c30bf2099c58b826713864be4436891b052224ac42289330d8e19dc2f485df25323d740f183cf01f6025c1378fbd0a922bfc52a8a43042e3d0403f81d924fd09be4e192f904ce24ac2f486cf02aa28da07dc91b0522270c97c826710da24ac42284090ca214bc7d5887d100a10c424181e31d162bfc36386770bd2177c1e780fb0b9a24cc94c8f5d0d9e295452191df1d4e28dc0aa85e1042e3ef4527834500fe117419980bb19ed078e4e192f904ce24ac2f48fe5159503ee48d886d05221b9c4e192f904ce24ac422852f1f5617a443d882101f617847eb8a4e81f7270c436865112360a4437392f904ce24ac422852f1f5621f44028409086610bc06a887b0fb20b7c49a89310d8e19dc2f485df07823d7410385ff0bf217f436684fb0e221c3c07d86c31fca2b2c2438aff00a604d41878853149d03ee328852f1f5621f44028409086610bc06a88430ba621d477a871b0b820e9428985190d8a15fc04280fb03c61db43b487c9102607d424b845b04de3b72495c5ed1621246e4e192f90bda099c588891b0bd2099c97c86cd15e64b84495491b84ce1bd4579875d0522099c36386770bd2246c2ef4a779f0a29d61b18a88923719dc2f48fe5079e20e433089bb2556244e1b08a8890731abc35880ef09710a46133934915e629dc32f85e913864be42f68267162219dc14884ad14e90bc632184468523270c97c82670bd221b41488a770bda2c4433b82f10cbe42ec77f86af15fe2b2c241852d0a9220e42c842f18dea1d72148c9c325f217e41338b1713864be42f6826716224be4133886d2692244c48d8af3066617a437a875d0cbe072436586c90d8e19dc7ae93130d5e0a443228329086a2bfc2968e1505e2064a48dc9c325f217b41338b110bd2099c48d4913922629da73bcded0b9a36ca53bc9c325f217e41338b169227244c2f48677095a197c53ac6b314ab099c49986c70bd23d7411e86772532177c1e78f1f1487158436686c70a1604842794a379f6224ae544808f12371784527491393864be42f68267162121b637a8267163902e62f0860b1cc20fd41108677024604a403f9305058202e413182ac908b099c83e8aae907320e47d547dd8bda211239dcebd1ddd187651b831114e1158e546831114a914d62a68a70895329f41888a4288e717e4930426784ce11cc25486f515fa4aac257c36314f9099e25782670a9a12a436792d524623f0425444af84ce153425486f50d9a404c56444a988e6099c37a87dd08e6099c1b1836f0c3a152c53e8ef1135d11ce25492f904ce270c37384af0a6a0de439d83730ca21be423984830946158c2fc868f10b220841c587148ac729244908923012511ce34480c50a8e1be4777856307820134239820707aa21b42f6884521664b3a436c91b0126291a29ac4a906c612bc97c89c30d9e14d496a91c90906128c8508a828a6b12bc4e184a90ca214d497c86f90dce299453d8a670a5e18647758f9b150112be2548267267a0d8c25744a9a5f2099c37c86f50d9e21b456486750a9e2bc496a8a8706220ddc5268ec7070604ac7f7888509522c3a436c6f5125e24ac97c82670df2270c373845301262934188837906662a1c90d82610702244c8e98207259d14d613385470dea1b3429a886d15e2153c24d8ac890db0d8c13385470d9a14d424d8267095f12bc2a7861d94ca29ea257ca6514dd099e97c826714ee18741b186f906de12bc3a083790936299453a44af94ee0dbc37389c304ce187443683630ca2221c42184af14ca264a436c2670c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec31586cb142e1d6c11d50018dc21b2c17e90011409405612492429f3732ec64185cd18513dee5a68c0c84773fec65d8c831852173411d8b3c9e4318f4315836f06c63c844778f7b1f360a32790c63d0dc218ac776817d1e4139e631e86e11cf1404e2e383ff22113fee2e380c3049a40343094913880247dc03c830e8187030c7fd882312253fee00389ba9fdf10047e04fe18c6618ac35886b50e931d247edc24d10d93f06125830e9f7b172c51b4fb198863ebe1cd8c00968318ac5a04edf84ea2d7241acb67085631e2277c27117f50b567988fda81872c7476f82d5018620d42e384ef049a43c430980691f3513be36986330dbe18ac2e385c91f5e01f412486b30d621d742d784a30b3a0f5c2774faf829618f4370834706c63e6c477817d1dd93e6e01a863d0dc213b47768f7b014a04447694835906a3b7c01a8961018618cc370862b0b961b2c1b6836306de3e3417e90030d621acc627875d0b6a0e6c6064f8d8c6618ec370862b13c6231c8e28984906b0b544b0832d0dc2171c36590f105fa07bc5848b11106a2c6a76fc5cb05aa208c76f83391f1a08040f080c29f1b208c77f8ef51ef70d8c9544f6796ea309c13b89c906c626727aec5c921aa0ef429f89309dff18f4315828c9dbf0b5431e862b125a0a3477f4835906a3b7a792cb5b17f609cc5fb406b8b96172403592ae9e430a3445888af02d53b8e145820085ab0b5452182d512c23b8c0614f1f814a0a32771cee3181a1aa46074ee38732318c3548c6494ab0cd48754a2388020c3a16ac0c314463b8c15e829714aa18f437086cb05ee0b5477fcffd1deb27241b08a9a9dc71b4c3708323033e0c9a76ecc4b184609cc5b84ed7987a305c1398b62968708c411a8c1494ab25840618a55225e4364319862b1dad295606185cb16861b8436582f912c218f431585cb1dba29541694edd98c60e5c6274ed78d621d747808c0d0c6618ac35885b50d653b5661685d718b107f601c863d0c560a2c0fe80e900fd3af62e5803904863c941004ea78256398a54bc3f721a925867538b0892bf25844af86330c761b843158363238a2a5a753c5c7162217b458d4e7982d63bb2731c6d30dc20c9414b9038969b43a45fb4b4384860af41004b39830605dc7bb447588ea3ac256ecb4d16850e9631d862b074921a62e585c9167108561728c20825319ac3378adc81872c2458d8b1710d21d6c003821501860cb42e386490dd604a4588866b0df642a2724c62b0d96061c39b407180e201a436986df0dc21b64365818502f63df26ffc187088d030e2e3860d018537ce6148c6505ca2efa67bc6d30dbe1b8436c86cb033e06647be4b4b8b8e01dc03a861083c7171c2e481e281872c5c0618869a5e608562e3886882530ae44dd40c3962e04a406182150ec215043158b17018604a410a8b418d961cda59cce8f1e15270e2e38cbb10d308ec2fc85eb169508ee2e3823a842b171c3ad8cbb1852085464185cd04772ce45a04215a1aa0fdc03b807d193e0b1c3468c508253001c3ad80c30252319450e819f071631d2094c6d30c7a1b84315832520720a5c14340c38da61b8411d8eaf064e04a42e5823b040a00e488d8ed3014a00e488d8ed30b9608ec10280071d5e080c03e912f0602171c2e482151eee1d6c06183d71976319461d8c8f10d20cd42eb91be842b024410a423b8072446c37085cb0d960be411d82432006080400389c301fa33dc7bb81770eb628724e1c6d30c7a1b8431585c70b96270a67bc6d30dc20a7414c832294ef03f47bb423b8dc21b2c17c863d0c56172c11d820114ab0a2c0c18a4284771b84369823b06460c9c0cf8a43a28a2ff41cb8bfa946f090c1004a238c6618f41c19015033a0aba2fbcc0d0bee2fea50ecc650732303a50bd2970e6d270e7529038926b308c2e68c7c926318ec31585c907ee24ae22683bc923704048a042158c6618f410a82ac90db0ffc18748699446285c2f68a1c90b702e496f8f7a908b0ff47a0850c90670ff4790476d8c963b8a3b4cda91c96160c72c47459b5239442c58e4a8e37380471383951b511c662c485871c8d1c3e16b8e788e07195c37485f12172398a37ac6c70d9a173a075c4bb0b4603aa373cd0f08be38ea362c6e910651a3e7268e4308b2345a33fc7050992173a330c685081a12021e8c67507a1187e33f87032531119633d862f08ca1aba2ffc3f307fa11da2efc6e90c9619b437c85df07160e3485445df8dd2192c33686f903d648647c688868ba71c041bc8f668b9f012402684f88ab3020c9484527885611749064519826a40fa28ac04d234d13463b09250891f19c4128865b109d11ce19f8e0888b7199412d8ffb0e6d10ce2978e62885f1cfc76b885a88431c9c9508526883302e439384c90ad21c1495192e2879f1bfc3a2421f843e47e2060c419018212021d8c75310810e96053844e861f171c30942d3848e0802148c5170a2a187c35f874484df102c8ff4267811a00aa10bcfaf0a2d07d6393927883db1a2c3b0406f817200e401b82fa80db02e40378039006e01b491e41d9881a453a0b6c0431e4d03ee07c90f881731b1c07d9289017103ee2ba80b984ce02e455789c30dea2c7407d86cd03b205b40f6887c82db24dc4998fab0a520d8c544816d03b62bcc2968afe83db210c95e8ede83b3099c4dd86f504ce) (ReplayFast.packedGroup 6 0x2d9c282c277227d0c0e18186a886f731e42e580db019e035406c8c43171a2d9c60090030d52306c181c269227d078e1088c7903c6036c0678c4305322e32108c3d90421078e0f18961063a2f3c0978303060200bc78187a91429078e2e5837b0f521e4c2828c4305322e348c480b516ce114c22c900318ee306c0f18233190114164b08317071a319a051c7a501460dee28289608147028c5e787a5109908462e3837a814708440518c428c2303248c442118422319c319863d056a06d4156437ba2ca3d92108c3730c6618f415580a3828e492c61880430f9a00bc36986330c56172c180837b00920c640a386110ea2320c3ed8c811bfe08b410885d718ee082c0ef8c1b007224b41228201000e1d6c3ae80a31e820fcc63c86b318f6400c09d8b6701aa1dd2512c0d9039d1f6e3198c830c7a171c89e82aa8c230c043e685c70c22016c09d8c7b09b231dc8ca90811901184618c8c6706021f3401785cb0c221f6c6408dff066e082c0ef8c1b007224b412282011f4e28945c680cd0192293a512c0490b8e246c5f3834d1502175c2748c768fb728940a380490602010c3e687db049a172c01c807f10da0f6463c877501aa036c527cb672006310a308c229045a310c3088c80944b051c02485c700ee28941138229045a306c6218c811d7a3e22512c0c700ee010c2e387751bfe459464047dba356306a1bdc3010f4a0dea282c31d06020dee50a8bce866f010c11687748607010c0208c31063a2f3a125c337049604f40998c01179e0ade02480fd033a2892125c2b70606092c11580430b960c8c7de900304d22d9c01687750ed63cc43be820b001a0262191c043183644940ef8f828607092c19b80370456010c31d863d0b960c1c1818bcf18ce012407e8ed3064606d40d5809518022e345f39003027a0dec8a691251f89092e11585c707b2320c81c8bcf060e092c81c8bcf00ba01641ec8c811eca293c1f080ef0d5a16bc63b84bf08a611ac5c680b500221e421bdc0cb22910cde3ed8c01065a17f419b8307179e2ec460d82e503be04e488e822b00860adc1998c8320721dac793877d04d208341bd8c810bae31dc27084e918f631fc2c08504a073171c1ec8dff049632026ffca4f07c2285e2708c768fb70cb42fe8323066d17f637086cb05f244ba19bcbb10272447411582070086306c0ef82e504161f343be87c30fb6285c19b82b70c221dac2fe8c8094bf31ec2d98c828c23171c89e8c8285c30f647e08f64856f08ac6ff8c1b03be0e5c6218611056e30043be832304150ade3e082b70fb60b82191c30706062f3c0cf8c6685c318446008dff1836015411582e107160cdc6338307033e2f3a15bcdff1836081c19a8333142e297c8038bcf056e310c1918c010c230e4c065914918cd0c8e19686d30dc206745c680cf18f218440cf83229bff37fc1cb8c429bff172c8018b6707320e2c0648c0118ce068c5c64a5f865a081c08b903906660cd460d8a17200e09a415b8c43073230043088c7901aa2d9c35480cf17191aa631d862b1bfe4092308c5c723e232042f685f919061ab452f424b84961aa43085021826e042a80dc961118e315c1ce8c42a01b020c2e385c922c245dc63c845308be470463b4f1f80923dda749c277200d2d2e115830704152ce606580d7170d29de31e862b1e3d289601b8b3893c719b433889c49393090443649c38bda17ac589499d8c6618f4791496d817e3b4a4b4cc63060630e21bdc6a906f5231e2e385cb047a088a462d01b17f922be01b85cb0b92024407f802a86f72d2c92340c383123dda037c6e10b961b2c03782f705f2400c53b406b80d6030c1bd801d00ca3dc4463811517750dee061837b000e22bc462898506c239e44f148af86d60d7c4578e7913390dee1bd896d144a0d7c73c8a9a86f70db41bd461597922f6c2eb8bd08187030c2e386cb00d61b8417b8e930c6618f42e589c900d2019c0238201055a001c15e861512d21d6c4e149c98dc218f48068eed14ea1b8431e900d1dda030c2e386cb00d60bdc749863313922a6c0038fbd14860ab40d182aa9393403403586e10d960be417b862b06c2272400387371f7a061452149c980d61b8403786cb213a3b4c31d863d13920294881501ba1922fe2806c06b0dc201bc36582f901fe40060b18ed29ff7451c5de4f8d8b9249941de4eb59d6a32125a3cb47180501ae03580c320ee43527b3cf6707da0fac6484f67a03632a2790c5c9219d3ad664d85d718692d1e5fc85d718192cf620f83bc95bb01a486a423b847632ea527c3e707da31ea50bcc1b03f230c24b0c5c70b963ad21bdc8c506de0d8c7c6406b92c201aa11dcc3b0bae323a0fec5af0a1901ae06181fd201a01aa0fecffb0c6618f4124823f189e0e6c1c68c0d25ca31ca035c23b142e01ac2e380c30b96088c0fe863d0c5644d458e8e7914e907f6319863d008e0dea051c62b0c7a44d4319807f058a477c0fe828680d7285c7fd80c3149e052c19e80370b960804035807f1e4225ba035c03700c639e4088806b01463d9a527cffb0b9608048004a1781861b842e586cb000e080480c49679512257e527808f163508ee2e5823b048a08040038ffb12be1d6c65d495f8b9608ec1228201000e00e42e38a1715ba0d8c4af85eb12ce39e45404add8b8e2b7250bc5c7168e2cf42f68b128477)) (q (ReplayFast.packedGroup 6 0x26207fc0a31762030c5f3817d1069030e08780c3142e043c061896d01fe31f44ce88af171a31fc28886df0c76055429280870c6618ac2e38c79088e11f48b0845d0aaa1e3c54f8acd0ce21dfc0e18429084605741b98351109d20d65b388af171a043c07f8c7d0186166426c8c79106a31dc22c920c942f166c64148af983631e445780d9188522be50b8bcf008e028c5d888af1e55310e4ce8c00942f306c63c804701462ec408780ff18fa030c2bb803701fa06dc7698c7f0102022c5b3883501aa026c3c587e922da285a60dc10f018625b62d78c82821f028c5d880370b9617244ce8c0112da306c5e78f8301ae032c6218b8d008e022c0158399021e04447328c569837028c5d8896d0186306c01b804901fa3b4c0458b8d1e16267460080cb1e4e2f9c061857718f604fc0e787b70f1a407c22991c3183525b6793899d1802028c5d8803716ce03447c18bcf01fa3c7c0518bb1133a30045b380d11f062f3c07e8037008e25b27c1cf271e572f9c4ce8c01018615dc8bd4f2798f62674600813f018615dc0518bb114be05f45c68b6701961aa404190f29e1716746414c1b933a030c07f85610b6d26760ea80c281ff030c0518bb1030a300407f813f18f6169464140ff81462ec40c28c0103122d9c0bf8be70d5244cc79887b901a2030c2bb81ce8187028c5d88037018603fc618899d01fa306c0bf8189036e3dda60dc0a31762267407e814301fe30c401b8c7d10d23c9a4cec0ff18621b4c31d86df0c561b2c5e784f5133a306c63e87370f06111c75190e0990303448bd4c318da61b7c448c049009a13d207fc0c30b8e136426e8c7721c62f3c785804700962e346188f2b180204c40658f8319020f842eb822d11221dac07f87a317ce3e2607c811a9f073c2c187c06700d20c3a795c0c309ba2f3c4ce8c7d01462ec431d86df02ee149441ec63b0c561b2c41e4f27806e18ac7698115074a417c3c14f0b8c56030c26e8bcf133a1b2c39b8c1b18fa028c5d8814d0c761e0c89184469d7b408c5874ea796622bea41ec183107926760518bb102fe267260dc0a3176200dc2e585c910d23a3c4cec18517ce306c60040ff8186028c5d8803701fe058c0d9899d1da537fe0238fd0983704c407c80a3176206245b380850d5244cc3c287810f4e1f143d7811902b20c041af83992036315c6189119200e306a633c6ad20e92cc62e38b30951703f47694a4f8da61b7c0db84f48a3f1a9c30640c3818618ac36587370c7618ac0618a4f089e31f436f851f0f05293e63f80c318fa293c5f385110c761b7c28f80a3176218f4370862b0d96060c6008eed0e6e15f49698a8a949f028c5d88a4f02fa2d9a527c63b0dbe030c28f8c7d0c561b2c04b883d889e1cdc3c145058afa4842061c0c301462ec41bd850518fe028c5d88c7b0b02293a282c0a31762141463d817f030a06245f38c0116ce04fc41e4a5f808e22ba282c0c301462ec41bdc14d2245030e63c8a5f18ce300406c850517ce030c8bd8bce8187319c60080c307360e3c1bd8c428187028c5d880fd006e012428280c298cf028c0c28bb094bf31e463f80a31762160c527c185180120f687a86a984d209dc13a8c1b1f7a310a282c0a302fe2ec2133c5cb0b9200d4133437b853a319a139c7970f1a092e065914c8147028c62b8273049630c475388c684e7310c051839718ad084604280d30131028e13980a31f61078e0418098814709cc621821103c6028c798863b0dbe18ac365817902f62d9c2278c7d0e6e09d4069809901062e340d8851f0f0616d464142738422028c3cc85cb04e62d9c01a808d2006306c1738179180204dc08580f301ea3b4c0248bce84e7078c0518f310a0a0dec5c6808304e602621bdc50506f6084405187990d5220f46008137021603d40d48bce907b1b84365814f1d2e3992282c21101a203246008197171909ce1348504842309cc41e8c0101463cc45f3821116ce03dc0f187990c6618ec0858055027604bc8c08c7b179e137420f916909c20314240427381463cc45f3821116ce09cc5278c4284e7034c1399130949f20f460082df029e399241ecbe704222d9c0f180a31e6244cc13482731886141612480ef058e1ab4641421197ce20f41088c43149e03dc05187990a09293e0a781e301d200d405187c3027604bc63d8bcf07fa3a7c7958c31048a306c138913e8423078c01a80f701461e641248211021604ec0978c7b179e0ff479542118b96400c108483d97ce03dc0518799180204dc282c10b06f70b7c496821185ce306a0f1c21118863ebc1088c4301461f0c0f18c3106f61e64798863b0c5614145b3817917ce39240c38c7d088e3c2c8f18a5f0f05141604b8273226202845f3883502f631f2139c5cb04d209cc8178c1a8423028c3e181e318620dec7988211171a20f45b38083013209a47de8505183520f62e590031836084412481e31862028c3e18799020a18cc31e86e10d960bf4173913f04d2293c0468be701ee042c0978bcf107a0aca527c63b0c563be42238181030e2f9c600832381ee4082181c2e7021508460f18c3101461f0c1bd86a904220c0c60081371836089c14e8c6706460c041848bcf0fb7051c92546a9808e09240518f310b9600e4496820120060b7c1348b6720ae44c40978be712362f3a181c0a30f86078c6188c1b0606) (ReplayFast.packedGroup 6 0x297c1de8fa108460b6c0489143053a1acc0dd85b71d4d02465f98c9b24c62f6a038c0a3012201c404a90d50186060c49845f78b6a11d6356876288471b842e586cb05ee435403e8200818700ec86a89ef1261025604880a300e2061404a409d8b8e284c3b289c30bf2286204ac0470076172c2e489a9017e00aa038c0910186028c01d863b0c7a02740bd818721aa025403480710323049c769409d813a11d481e8add007622bc5bf8b8f172e168401d86330c761b7c31e86e11dda064421180a7172211ec7698103033e06845c58b99069a144422b8a7088eb18ec36f91ba813b2a5c41a40918186028c2e48b8122be2a5c6068a1717ee08cc01880470076171c2e58c0507d602449048c0708ea2fec2fb8a1b01b602743e291ed178a03f4769808b1e4a207c11f9138903f2fe480382df05b5027606d8a5f17be1e14409809d103e302204ec5c9223e0ef45ad841f010a027240fd209180e17242c28b3d093111d60489209180e301460680470076171c2e585c905322fe440f80d516b6447c0458c090056161407e8bc5134e2ff47318711060e2bec53085b708ea2d1a4d3c091008e17242e5803b180a207c06a8b5b011600ac07e920901c21b4c36f82491d520fbc27a481f942e2fdc14c8bf9012248246038a5f181a30141f582330062011c01d85cb0b92207c5ad808b005603cc07e8bc5026a269a40fcbf900862f7c6068c0507d62fdc11980310b92021440f87751e622a7e8cd83bc903f2f7c0428bf92412301c09a8bc50b42107c16d82df0a0f09dc04f4091981a30141f58ba50a0e2d6c06a881f012204e409d8bfd2666301a048ca1717ee0a645fc8043181a08cc018803b0b921dd4798809117be2cf48c0409185322fe402385cb0b92024448d802b178a03cc4d3cf8f061222a614e8bfe903f30142838b5b01aa2e9460683eb142e2fdc1198031008e00ec319863d0c5617dc3598f25051222a440f891b178a04bc2e48b3d10c9207e4548b5b174a2f7c8988785103e1de2283cba50a0e207e09d8a9e8a0f011c2e485cb0076022c01580f3174a30146068a1717ee141c06d8bfb05322fe40ef829d0606207c08587970efa422c4d3481f85be4a94449430397fe2fdc14c8bf901e62e945e28309210e1e5c18145078b920ef46068a1717ee08cc0188c0507d62b0c781881f0ef2204c20f8443241230241f585c7180e161424c879f0a0d2b0e02289a6953f48246034a1b97fa30343888a1a942f303450b8bfd04722a5c60283eb0b9617249048c0702821c4450d90031f7a2d6c13483bd207a035420f8c03008a219250dc6330c5617dc3598b12942f303454b8c050b961724122892d2232080416f8ba52412301c09d89f5223e00bc13483eb0c7a18ac5ad828b01aa415c19b829917f127d631d8fa10b4127c61268ea893df172c2e48047011600ac36f86e1033a065c08149a9808e1b7c37088af033a040a3b2c5c71436284a172c6d30dbe0694080c19d09f1030e05182e50eca028c86a83f70b8e114c75880c30202172403483bd015e028c41a803b0da61b7c37086d90d9622bc0d08f7d0206029c769496d9936116464647658b8e114c7588c0308b225b2172c0a305ca1d944d3d03d18051d960518a970ec922be0b090008ecb028c2e4915f0aaa02bc319863b0c7a1b842e3903d08f6323445785a1083e05e40558e4917d23bb44d3876515b62a041b489a8934f2b5c4d3836914e51d961f580cf0bd61d9424a4555a07a3212172c0a30aaa25b454b82e5106b060c0c2883485cb4b2454b8c9b07c20f0431980af0c7a2ed44fa82e513de0acc4638301063a41445e949ef815e18cc31e82ae85cb31ac31d83c10c6602bc23d8c5b05ca0e4462342e598b62ed464d86e10b8e1b2c2fe8c1f05f60b944f889ef0bda27ca4facbb50c7618cc057847b13ea0a5c75a85c7158527d664d803f015e311c895823713b2067c5e949d9825e4b724cec5c723a925de1ef91e092db2a5c60246a9863a25822aac0a30aaa1aa460480cf0b920ef420f844320762d6a354c555014618ec1e08633015e120c23d86a9115f02bc41a817b0c7a18ec04a803b0b96172486a806920a601c2354c63b0c7a1b842e586cb02f2061c72481831dda2ee42d08fa12062172c10288af1845155631d83c109060f74067803f014618ac29485550d5220d40bc8183174616842098fa107f64352457c2e7109f27644fa836912ed0fee01d85cb0b9201a403e83fb07f200ac1008bf317de03cc5f0813b04661dea41ac63b0c56172449546a997be1aa429480cf090618ec31585c9089a2d6c1dc80830856026c1fc878b180e1fa42c284928d5314a431d8633015e120c23d803b0c561b2c39b86a91212099e0b082668d5303fc5e2817d174a18ec31980af090611ec06785cb0b9220d474786a90a5e14b482c92a7092520d631d8633015e11ec2e3806900ce012c4838613168d1aa6481816b1d391556294863b078218cc057848308f61b7c0aa85250aaa1aa42968abe8d5314a431d83c10c6602bc241847b16822b222d0c5c9077915562e48b3d07ba033c249880f0f1a3d12214c5a1193d108e2e4919c8203325c22c8c8a81ff012408082668187117422f8c848147028c5d880c317ce03fc0bb8c0081ff03fc63f80c317ce22bc5c680a31762032c0be8b670d52020c806810fa082))) (q (q (ReplayFast.packedGroup 6 0x72c03880a3012a3c8464880d9195244dc5db802f20ca24c20e5c0a3207a01bc196879f125607345b78071014602547908c9101b23d9c43785a1083e435410a8bef0396460210ac0a3012a3c847b381cd0f3e2dbc037832d125621bc2d0841f00e2324406c85cb00fa05fc89b87751e620284134820104ee30820e6c071042a0734038821500de028c04a8f211ece20d44378813027e172448e802f0eea3cc41de80a3012a3c84038858b194e04fc20f844316d615548d781b11721247603882150b1601bc05180951e423d9c41a886f027e0cb42e4911f077a24744958b6b083e207e8da8774842b028c04a8f2100e2172440f809501463c847b3806f106a08544378071027e0cb449580610fd625da10ac215014524c63dd893092ef01c409f85009263073c038492b805e00c4016856516a921be0b586a921c5207e88f91209027028c81e8071014602547908c9b01b2445c09f8f67191a01143cf8b75005a465a3cfc0a3012a08562e4911e80df028c04a85c900de08543cf911f16e91e7e051809500de08540388f210b920ef42218b6f16d62d8c388858b0a7e2bea037c6d30c7a1b8431585c70b9608943cf8237047208cc1168c3d182e30b410182010bfa012c14c806f1d491e7e11285c70b96318c11a822b0462313c61c8c270096088c14c82030bfa398c037c17f00dd085640f80711256028c04a8f211ece08546548c9b18c601c4068802d0146172486a83bd207a01dc03e841f191a01144bb886510263c0413484990d160b1a10ac0a3012a3c8410a8c5b103e01c4068802d12563d9c81e8c59008a419440985c921aa0ef403b807d083e219424c826905721a2c1638c3c842b207c03880d1005a24ac05180950b9208544378bb7077a40f420f8c8720ca1e143cf491d976a05fc5f5486f8e222bec05185c90a7e0ef210ac81f00e2025c49580a3012a3c847b3903d042a1c447ae8afa842b0854643481f80e224ac05180951e423d9c88b881f221e21bc62e8215207a321a10ac23900e2034401680a3008a41943c2802d0eea1e642e585c921aa0ef403e841f0136219400582690216080410a486f80e2028c04a8f21222e207c8878ca701a200b44958f670b16316c11c8555106a321402287750f3241640d68bd2906b40f4051455580e2028c04a8f2101a2449c2aa8085005a17248328785153d207e03880d1005a24ac05180951e4217241de903d083e05fc893808501361e1440f9065190e162c642481f892608e4880479f813646bc0428b9514be2fba2b2cb5d22322d8a249c2390466316c88c8c1e884701245454095814617248af80a3152e0252209c0d701a22d821f7c13f02622f5a04ac0710146436c7b38a1313520254427879f08262e545c18931027e00c411980610fd22e4450989f50b92435403b83ef077a107c24c84930d160b1c2b2441380e2028c01d862b0b961724211813f226e04c45eb80fd009200ac20983bc88471e7c03880a3142626a404a884f1ece436c01d881f0846304c119804b115e2f82211c0a3142626a4211803f00e2436c8cb44238062108c41a817d17c11e7e0388095109e028c86d8b9b195204fc0e787b70f1a435405a83ef12d915963468b8708b231120f9c2b3063a06f20b5c045008630ca04ac16b00e2436c57d8071039216dc04a856500d502560b580950b8e2c3204ac86f03e6025232ac6e10d96480c7fe41f38146011c50989a900761b8431585c90d9639e47fe82fd077a04442098ed2812b01c40e485b70a8e02540518f0d110e21bc4218a13008e435403d879f02d600ec4d486e10c56172c2e486cb0caa1684209802b2406271c90b81f3144116862d080a290df27d405146558146284c86a807b0f3e2cfa0b5c071012a028c0b590d500f6284c4d490db0c7617241de8fa10ca91e7e7c683468cab0cb450b85c901460ef403886330c56171c3658655123a24644d98b0110de1e7c58586b3214a2c3c14e83471fee4d12437cf671952326c613813f01b242240f887788cab172405183bd065a3d9c03885c70caa26c44378b030f3e32a464d813f21122074280486f8d9642941b78b068cab1bac43786550ca219244dc87591369285e2e3903515ee2bd4375886e82d7436c0e486330c5616fc57d86af166232ea04ac0a3142626a404a816a942701f486a49a98c76172c2e482011f420ef20b5c071109e24ac7b390db014605ac5cd8b89170608e401891971263011481e8b8e82d701c40b5892b827e0fee09e8c5c82d705ac038884f1ece436c051863b0c56172440f83fb02fa24aa41ac031005a2d7240fc9a700e10fee01f8bf317ca2f8411c8031232d05ae038884f1ece436c051863b0c56172c2d091371f42104c86a903d00d201f41008931007e269c5dd816b07f62e8a0b5c4230dc21b2c17d862b01461684209803b1da603cc31d8fa100e2213c0b58737106a3aec40f49a79e764532498c6e10d960bec5cd8b9517122dec8d98b82909f03645d748358eea304c8a182972289207e31d863308f62dec5d98bb508b2213a211c02f00622e9a04ac09508451d9657b85ed15e9108e02380a3007618ac2d084131da603cc37086cb0b96435403e863b1f42080417d8f6700e2436c5dd8423013a32a47a58bbc884701c4319862b0d66030e14e9142812b028c03890db039218cc31d862b0b92) (ReplayFast.packedGroup 6 0xec2e38b7d17362e145c4830711aa296c46985cd1e5e090c5c142158076171c14c8267173600e410a423d87fa0d74356823c86bb18cc31d863d097e287c748423d839a2e7210ac953041f17345c141cd8492255c7dd41cb87fa022c02c80d3019200dc0638b8117f6072c23784bf0d5a303a0e5c1570da61b7c27c408b80b2032406a80370116072c36986df0b6216645c0815709f1072e60285b3193d022e02c80d5006e1b4c36f84f509e6157428f84291809016601b8b5b03aa01645b4803716b6022c26c81a516a6033c5b581c787e24382045c05916d22d5c01b8b5b018e1b4c319863b0dbe171c2e484f301160fcc5aa83d7109a114c3d48793018a2d4c23e80cd16c2071c0cc8b59016f021c05b41c780760ebc31d862b038e2ddc356817b089e2b4a045c03716b600ec1d786d30dbe1b8436581770842061441e8b7080b31b4c36f83c11d9e00dc5ad8b7300b206945a9405980b22d5c0668b6116aa015474482df05ce44bc5ae405980760e845ab805916d6033c5a98a5f16b203e40458b7308ae0732045c0cf16a600dc0d28b5a80b300dc5ad803b07422d5c02a805901162d4c0668b61063a2dd40bb8b5901f2046c3d287a90f621fec1e485d716be231c731832d0aca17341db408b806e2d6c1e080578da61b7c0d284f8806f016401d80d10196072c02b912116a60c7414c8b7516be055c5b483a10bae00dc5ab808b16b203e41e4907f21cd022e01d815716d20e8452f8b55231a213201bc0d100ae072c890831d16ea032c5a9829916be055c5b485d70116011c48d8036811700ec2e3803912a617345ae4037811600dc211805701a2032c05f8b5281174ad402bc0d900ae072c427829d071e31aa02bc5cb0396400c065803b063a022c5cd8b830b9a085402b820f0096231c14b830102562e545c781c900762df482e8b7b09da06f2107c0cb0116015c10a8b8f0076072c18e8b9b0b96400c5c185cd170a175c10782490b96400c319863d0dc21b2c5ce86ad202a406400382b3070a1d6a107cb951736171c5c487111669015e065808b042a2e3c01d81cb063a2e6c2e590031706173401a80c70b8e0ff402b8b7d04ce2e142eb89551e3a398c5c4830714b5015e1fe803b0196022c10a8b8f0742072c18e8b9b0b96400c5c185cd006a0164063804902923c7403f8b89047a2e142eb80570ffa0f2202bc1df00b2015c3e587c90fa6083c0fc83310c09099e02588c71e3a398a0e6c05500b2073210ac03b03960c74065808b1736172c8018b830b9a1b4c36f83f10a3e11a410a826709e6168c73686ad1739099e06581cb011600ec18e8b9b0b96400c5c185cd0a3e11a45cc84e1172a16045cd85c715ea128c87f8b02842b2e640268b970ace085407f8b7f0a222ba210ac1c904ce06fa0abc46b0a3d022e045815683230b9c744408b808e00d404581611da5055e023803501163b4c0e58299063a172c801804f0dc20854062835d0826147c0c880f3007618ec36f86e10b8e2f0c0818bc717922f4430a818903be0e848458a810a4a055c3e6451f8b8e17248e041918116011c01a81908827072c045829d042a011c01a8ed301e60a6418e85cb2006015402b8bdb1872309c6398423177a32ec356841302161e5c3ce877d0f8e46ac803896904d24052209cbbd0b96400c7ff43bd8f96422a0abc03b0066171c0ef85cd0ece055c591431d87fe26720e6c1cd023508560458047006a3b4c36f86e1022e040c8c881cb053a011c14c85cb2006015c3d587cb042a0c741c78c2e863b172c801803500ae031c1848307183231540ef82492026052c106807f18e60fc42eb8c68842b1f2c1c78c19235630ba101cf5b023107363d487fb0789072e06b86df0dc22ce42098047011600d476981cb022e073462581810312040a0e6c0d71672104c0e58529022e011c01a808b1da618ec36f86e10c561b2c1c78c3f035e06ec5f181030a4a313428881110e6e27dc1b68af083972f2c1c781b5187d028e112823704660c7204ac5c70a3d02462e58225045e080c611407781ee3e72038c3dd1e05016e1f08f028077028c90480a32592028c04a8f2100e207242e5803b044a016c6548077046e08046248007200607340f085770ec6434202dc0a3012a172488f805a80df172c88990031825016e01d81cb045a024403780a3012a3c840388215186a162c02d421580e2024401d81cb046601bc1128237063a015c05180951e4207242e586a9042a15dc868858b183e080400381e10ec50c7631e862b0b963b8c60a421592c20c040518299039a2e9c5ae8bc71706462473d8a14839b172c10081e11eba3a9a02dc05b00ae08942e58ba916be304c496820105be09a410a41cb812200ec02d8057044a01bc05180951e4201c42e59117177a072c496820105be09a40e68b75042b415c8cf41cd81222ef4038809500de00ec0518f21222e072c2e590030736313a0e5c05b00ae01c4609896106020c7479b8bda812300ec03780a3012a3c840389119182605fc4b0831d00ee072c88b8090839744646098961063a015c1198493178e2f842c5917a80ef32a41198c20807701bc05180951e423d9c038803b0b9207346488ca901b2072c10a911f223243541de8b6f02fe01dc03e841f17de468c8c08bd70f16108c3f48a7709321a2c34682c7189108560e68835190e)) (q (ReplayFast.packedGroup 6 0x1621380090f0a026c002800f082501c606c8070906b04bc07a860f2215207e2bf8468870b0e143438fde9033105c8f248138e124a623fec90d0a5a24ba206c40d23c91f4e032804d009201a436386cd25f51f3607a812f21191e7e1638f3e8ecf357422c8d608e2301340238da119e611646ce405983be016217dc0b905f51bc605c82da8dab1584760421184ea0842346c06d20b51956016881e80ef032c03b46158196269a307c7930ff6479a302c3a107b60eda176c23f02960bb419e4027848a0bbc01390828bcf053496345a18e1a04ac27a412780da39cc355860e818301b4344870907aa179c74880c1043a10547bc812709f115961fe8c668aab03448c0452587c60fac71744ed89da36641c88d9489db0e74997447d87ca0eca237c0311fe911a609d850110322132214c06d00923d52211c3051429104e019842707c63e521d2c6f126050d9e66b82771b650d763368690866319b476c4215808227620e6c6ef1cd101b60e68215244e249448a88cd0dd60c4446e806d116a0cc41bc921b12423da41b5889e839b208c0e688dd06be22d2181c325052e0c9a172c0411e8501b6167806c84cf1afc428423d8a9a0f4210ad2b31265083e06387a8832303148ee91d2821f15a42a240398106032408791888033064403f80390a8e00641c1812b041e07341a3420f8e1a0c9419086e304420f5c27c403982560e0c2a380c5038a07542a380c51d1a0e0c09581c5032201fc01c870d0256143427986cd0dc63a5c1a38ec283eb1c3405c82cd03e9073605c82cd25bd072e02580490dc61b5419541c78096011c321863705650646026804b0092151c38684f90dc649aa063c02d007e43da02ccf87208a456a02bcfe5150100d601b803b0dbe1b842e586cb00ae00d45e2818302f22e84081805916fa03340638bcb17b6400c5e38e9502af173489440c7806a033c0668bd3063a2f2a045cc4b019a2e5a027c4690a3d00d602b803700760ebc31d863d0dc218ac365808b030605f40c48bdf18121cdc77680c7006a301422380cf084a2e0402c8111009e29b41a688a8809f0db44f24035806e015c04581830b96031c8018bf702fa2f7c07c86e10c7a3bb431586cb03121cdc604804f00760ebc2e3831d1ef6055c5c08087038e300c1d081cb0322303c01a8bf9168e077c5408367244100d635680350b96172402588c70056398c05290148397171c59b81bd052e2d1a0e3c03700aa147c234904d1815064602b808b030600dc0c48c09181e05f45ef80c702ae2e0404385cb20061b8431e8eed0dbe18ec292862b0d961cdc02a904d181616743c180ab0ca9055e2e5900300760ebc0c1831d1ef61b840be863d1dda18ac36581890e6e171c14c805902ae2d1c0888a8114220d9c59b40c780ae022c0be803703061b8431e8eed031218ac365873717f6033406d8b81180a01640ab81110c7a18ac063828717ee13bc4bc89b906ce264a063c6d30dc2171c88c8eaf21b20c9c4628b47148d022e02b8035006e022c0bc80c717f603345c08047115d031e01b8ba500ae00ec1d786e10b961b2c80181cd041d022e0458057006a00dc02a80c700760ebc36f86e10b96040c02c8191174a2e0407a80cf019a30145fd83fd20060c741338bf71ef62fe4173810b208a07e20c8c6df0dc2040c0458057006a0154063863b0b961b2c0c38e490a4a071c06780cd047a16c41fe81cb20060c741338e95042a2ee40c88c22842b00ec1d785c71d7a1e0c20f83a51da601347fd804d007603d484688b905ce30720e5cbe3175603e482341c780b245545bd408b80ae00d431d86df0c7a1b842e585c90d96071c80181cd042a040c0e581871c923a542928eed01162dec5cb8b8305ce22e44ed89f7140600ac1b4852f014a029c4cf408b80ae071c0e682150396061c72480cf011608f636f863b0a4a00ec1d7862b088e324c0ea8782839700dc5c080cf039508562e5900300760ebc36580370dc205e45d2820f97ee2e0417e82e7019e27ec602831d1ef507362e58057200600dc02a86df0dc201640818179053a0c0a0e3c037038e2fec06d81cb811630120e3c0570dbe1b840bc810300b2072c0e380cf019a022c62341c7970e2e3c0e3912a83971b7c36983c109e9016601a85cb0b9237fa02bc05700b2022e36986df038e13d202cc05700b2032406a8037180a2e4436986df034a13ca02bc63b00ae022c0e584d91ddd072e04580590192035402b8b91006e3014319863b034a11da045c05700b203540698c4701922e4414c8037180a1b4c370808b00fa10041f98eb50396068c19591748397016406a80d3188e03245c88299186a2f4c2e38c5b1cc60c1c523408b8532171c2e483d70da618cc36f863d143e13e202bc05901a603240e5808b170e055c02b408b80b20324063808b039607340ab831d17360ff402685c70b920f5c26c8b9916fa08547318b89118e2e14183820f00aa1b4c36f86e10db21b2c4578b7f1efa021481f81850a222e5a107c03b0072083c468421582a20154063803b0c66092478e8ea900722dec9768b831d12173416f894912760cf42a58e5f00d507361fe821505ca09240e6804b118e0a641338ea906022df401c8b7b17060b9c14741cd863a073411e42e5842a0c7473188c705ca08f65cd8b8f0bae2e1210ac31d07fa085411e82e51cc6) (q (ReplayFast.packedGroup 6 0x6245ae4ba38c5618ec2234b3d8c5618ec227416f84ca05bc59e41038dc21b7c0814b4986c6276a292c5251692465a140cddb10a20e54703427b84f60a043224ba18c5618f41454b9d8c5e3efa5c9c629217d2ace2fc85f1156528ee1978a3a825319b409449e99ffa409a4f3cc9b183e29845b5498193d6279c29689e892e30ae44c0833312e12e36095833e96930f9c1f08e2c966f4ce45a48b3696ff09141a34b6196c2035c5bf4b6196fe036c0698cca93a300ec1428b61189e298460a43cd93a22bea178c63105e1040e08183cc8a4b03640e787bb0f7a1de4038852496df09c44d84b3580862192558c425156129b66a584271a9d297e52f8a6c8c0303540648d0e8bf703645b745f38c0217ec2f98b3483c7338c0f18d0e97170dc404c80831a11005600a80ac9713012c03f4b859b1e0e646ee4b839706393c1f08e3a97070fac1ee8e4485eb090c12482f496ff2dfc06880d919a92dfe66380d51b152df61c481c496f7011c06e807e96df032c687463f87ee18fa5b6c5891bed2d9e6ee8d8f072637aa03bcd011b1e34b403b8d708c7f03a431f4ad1833e13e2469c39b072e3652368c1370da11b7669c85871a75043609b8eab02191b4609d812f1a851906098813f1a3918fe00a91b080b7011402d461d8cbe4c4208fc5770e461c9408f875d16cd0a362a5854d0c3a2b3a08fcad1023e18fc0c2811f0c7e0a340ce812b030e19047dd86dd05f240a41348b9f00722de2320c6dd0c8218b436882f911a6419c81446d18dba091450b82fd20510a3608f8ad10c7e1b4436d84f909e60fcc2e786dd0c8218b40c28187051a0a2c469902905fa09144a948d38c8218b414586dd05f240a2146c11f15a218fc0c381850da21b6c27c84f307e6173c36e86410c5a20fc469824305f20a348144ad18aee1c94391875c8c7f18fc659472985c63c5231fc57b1971047e31f830119321ca4636819f0332068c5ea8bed172603e408f87a90f262b442a4851122f232540c38b6c95a31ca4636819f17aa18fc180819917da03e408f87a50efe068c5c9808702b51ca631f86d10dba0dcc7b786db0c8218d4761812b09ee053c27c84f3047e0fcc28a88d301be0aba31fcc990e5218fc777472995a215242a687250e4e295c3948a8f011e2c9a568cc990aee1c9c394872316de2b442a58e9c96df1c94394872315ca2da61b18a7896cf328c608858319712d7e3a3875c96bb18ac31d844a8f2b11647a2879511692d6613a803896af09fc77c49b5810626d25aac32901592d4e8358604967f08e49394b3d9f9200aa4f7c54b1faa27ba59cc45f10692cc61ee845710692b4e22f8ad296472c8c5988ce7084a337a598c427085638da591ce3319c610b47254b0d9a0211646f84add8d1e117422b8d0a95b732f422c8ce086cf33ac22c8d34800b0f8c00243579efe0d9a11ec35704792b5e29591ae9067011c4194ad3819220d213ec27d03d207fa566c3e901f511ee31d863308f5000602082b1016600043b549f1809a0fd44f8483181d20fdc4184ac3827e3ce254fc7e30f152a5e07a90e6951718ac3974a778b1635f2252c58b1a6d127e252849f00fd29c63178629008e01342404a6da0f63932530c2770b9a26c21b2ca0513760d945444a5f8b0616047234a5b8c6218a47914a218e020c2a50fc9db059228a21abc8890ee23a1a16ec5610b7105be16e816f06ad205e37588171042174438a81ef065a0bda34ac64d091a1a5250dd29912c50eae1d583ba943302140ac4a17849209141424a138cba19e43a986ae9423032489849f5826a0f7c28049ef8df2152c39e49d98a763eca4dad183084e41e24d9c0f902b51d0e2a583cf0e821d0c4158fec840708e49754011845200443c880b10016003410149a9860a0472385c0c91e761842305c3f108d6473a1e7c54b11123fcc1e78b0d10fe1d045638e7d244d0f3e33883ce84330864305870a87ff0ffc26049a78e3e4b021d6c40f0759267e6e08db70bae36ba0eec4b503b9267698b91e492ef03e40ac48afa27e0b9c3e3879d08a101b603688ae906701b4419491b80da246a4b4c06d19ed25860368e7890d301b4434484580da21124adc06d13dd1066036841892a701b4902451580da1452387c06d0e1d024e0368092883b01b420e41db80da076a4a4c06d1fa5217e036885e85af01b416b493b80da4922267c06d099d106e036841a926701b47a0416980da05a2498c06d1e2d24ae0368f1c82e301b40b8492580da256a490c06d213524760368f78922b01b47be48dd80da3dda469c06d1e5d20fe036883e86b701b41ad441580da1052468c06d1db50f360368ed283af01b474f402b80da00aa03fc06d00fd005e036867b0946158406080931dde031432182af05663db415f82c1079a005c0eb81210389079e0f390028fcf01b41fe87e6919b04cc08c4071808a01c240fc3e9103d1416068850490b70b3c42d416d806205b2135c64904d51bf637e931a818315cc060472d8dd21cb204dc6eb013511460978450918b03dc59948b587b645c22b6c56d206d22a605c92b8913f02e47dc467f8172427217bc0b905ed0bf605c82fc85f302e417c45698ad219fa364c6c90d961b343639150900302e4400486f81723a52428d28f2501213e375921c88271be490c409b8df2486a007c03322c500268b085831e75) (ReplayFast.packedGroup 6 0x3bb44f049e98dc20bf431e862b050e27867fe89e913c12d0e6ed8b43045e305a1f7c3ef17890fee6f983fb180d391e01d8033232d2e3e022803f171d324601d83e307ca3242722c6d30db2012c14c86a912290bfe89b82fe9c5f32b46498583181138b65fb8b5b14c230326fcc6330c564cc26f9c141027e2ff26edcb4318792f16603813517892f26021804117912676344899c9ba701a403184c08ecb1d9457d4dc38cba42c26e0c6330c5637043584bcd979a2ff40998bc4979b04c409e8bcc9b833f6c35a447fa12241ac23f4d8795fe0ddc53e4ae195c22a1a1e3c3dd078e3e7c24b4a7794ee35fa6a4c3f1190d2f0e6e48bc31ab5349621f84b6990f10fc4ac4bed87b60f94643446d88da2fb2193c70d064d346e75183d680b708b402d49d7846208e46e0498581b246a242fc3cd13ae152c2a6885f1ce226125f3d2f31be60272571cbd51b0e3332567c54d0a962b3a504ca091bed28ee6a48ce4941337c46808ded0f2a35c24f9cb270a922b8a368c6e309e915a62b486d089bf28246ed8a0089ab137c26a49cb80821edc3dd87a317ce1de24c2c9f3139628ea368c6d11a4a04d468d497d92fa37e41148dd292fb08b411b8dc292f726144be854b12f5381e1bc87011e7a42ba52cc383038128e651c8a589bff04ac8078ec2959b162c566425984b22472029c3e900a5376e19989cc93e7272c4f94a09865e0cd452549cf815e3a12192c32b064a44140eb485f90be273c1998a08895b20a4438444d895a197c2264a53867e382442fc33514a505d60ba885e9b5f2bbc1888a4094a728241978a5296770de4513498993460c444c448618b86218259bcf9125150ab612f82ac94572cdc59d45d986f228aa0c8c66b0be2176c2ec820707820642570cb190622293251eca3d15c11bbe3778a7e9b433eb42ee44478c5e111a6cec67d057a48da0b8c6df0da61b840b884208c5f18bc31b86ae88cb11949954d9381924392692c5690da234926c5c02f1f6e23126c3cbd5019233d25aec03b075e2d726b6c24503fd35863708fbd05f935765338531150d350e92a8de5071e363266accd51a8529de53b8d6e9a9333342c58ce299ab297c66a4d4394be369251bc361226107a60f48a369a6b02140438cbc9a3b35bc2c08d829a1b18bc31b86b298ff31fc4974cf7893a4332679c2cd05f131fe29888f2972731fc3af43ff81de1aac1ff46399726477a318c6310c721aca66acdab0afe368a085c13b0215332e07b91b92519008e5ab827f004647ca663c39b071e37aa659c6ad0ebd233607b91b906451ae606489b30d72407a182c30511990ac626782f8800717e44004001856200043b5879100064072253c4a1094e3aa2208c411082e12da653c0b9214530d632c8c34855b08741564c998dd23fa264bc6f9212e1c5264ac6eb0e29322e62b8782990b32c46558587181d31fe3b08734965f0e641c78b2f0e2d1d164dc8361150d1c6638c874498db31b463f4c83896212ac03f4c7f9b5239442c08e5898fb388c2c38d9898f70e647094c7998f20e341c58d8698f336441cb8d8898e70e3c71147198e3236942c28da298db31b46394c7782ca063a639cdab0b0e394a636c5790afa3692634c0cb1e76407a633d2e725961eda62ec0e324a5316e1888b1695a315d4568875094a33a9c97941f980760ebc6148c3b1be63e6c0fc485194ae023c547428190a20a046c94a399472153c5284b6b807610b42128b6a98b32bbc2958aaa98af00ec1d780ab16790c861c1832098ab054c7324b259abe35b42eb8d48890319ec2404563964a158c5944c4f88020ff435b4bd787f22f5a624c03b07ce0f6c64649cb86660cd44e54c478dda280a247c53b10d10b16023804d08f10b06204848e857f0afc160807e85870b0c162807e988b38a46cc85831c41218638e86ff10c23c32621c67d258530d632889b0986746bc82086108ed31da46198da30afa3932619c57b0b1236aa35dc64b0d750a4e149829f0c8930be043800898430e841ed83c894db29b46604c1f8f6e1ee43d18f312096046a60ec0f921cd306e5458969196126a60a4912292d321a43c1400581aa0012004c0d90011246e0d189688ab304dc2ac46738e3e19ca320c131135115a609b864083ef089c0fb41d98cf607622b2c5af0ac910662b484188e07011c48d40eb9d5a03aa083c02f020d195606886548ab303442ac46438cd61c0a0b4c64302d130665e08f1517b930560a691f695171b2c5454c138e0a4ada608c151224530062ba876097df1ff44884bed81da12fa363c6c725892fa657d84a915fd2d9e6f58d55060a3772276c4ed16cd2f9e00190e695671e4c30849b3810e26ca512c58914491b9e55986e695bb3b24766835c957703640658d0c956f192432789b08dcf2aec55b44bb87fa12ea347cadd0dce1a3a5f1c0cf01b6340225dc0e309752f465e88dcc97c304dc0988d1e97af0ff42244bd58196034465e4bd1860e357a5e7c0391a1d2f2e6b886151a01103e2248663089a103c1dd4bc7825e04e46ab40cd819a381248ac6cb0dc21b7c48a40cd9b8a175c6f84011819a00425e1c309060e38225dbc36915012ece1cc8e14970b23dc47e852b128923de47b894f0a5e24e2469c8d317092ec62c49196975f39dc70246878d0e3f725d5cf0502b5023604680ac975314742a24ba79746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc083c187030a05ec36c40f3807e08ec0038fbd0dc212bc17b85c70c561b2c398913d00760ebc1708107031205fc16d8e2d1cc6231c1168bc917fa00d401d8033179a1dac3d781bb11ba2fac1cc80f306c22f9450c8b62820f00fc11d80071f7a12bc2e3862b0d961cc489e854300760ebc17080c317fa0a5c3c4822d0dc20bdc5dd89f90b8e060481291150462041c26c84dd064e27f426f8ed4820f2eec37082f707f6041c17d85a7172a0e646c580cf180912be01f85cb0b9212bc0c4817f1d4512be365823b007e001c7de86e1049240642a18d61254a12bc3c4c06d031512be0c09025070606f2118cc0d18c6309c5de8bf3006e2eb41188d8a847712bc4b0803f01861e2411d8b5f17f922de37082f71dfe27823c4c03b075e171c7f7913d21a21e240c48ba7154643b464f47898dc217f417c8bbb13f112be061803f12c212bc0c4817f1d5912be2e584af20062ea40c544af895e08ec3b1863d0dc20bf477389e0847718cc31585c70d5e303c65d8a2b1d4e434463a836309b20a5c11d8a80895f171c7f7913d21a212bc57e45ab80760ebc57d89f914aa2a8a2d3d12717bd15be0038e730e6113be3c48c2881e303bc1fe892a807f00fc0c4818501e20bfe2778a4281e300fc17f862b0d961cc40c28189012a290c2e3908122ca03c41fa8a4e81e303c436f814b049a0d144f885a085ff00fc0c282fe846b2fdc615823518590bfe52180c3007e06244b082ff09df446473b42ff8c7a18ac0c4828b0dc2172c16982ff1fb60c5e17b89e085ff18ac2e3860d0c661ad45af82ab17fe0e345fd42878c7a18ac143803b075e13ba01fc5a705fe001c01f80c30dc2172c7e1820105fa4ac452142ff8b4e0bfa102c6e10b963a3c10242ff9486258401f89e91bb62e84052818109ba040a088d165148500fe2d3803e820f00ec6318b65182d00fe52181070186043c088804f0dc2001c6ed82fd0a860cfc8839105098212e48e88453007e060473b403f97da0bfc31e803f1e310aae1c7839b187d00fe1808319062e00d4889803f170e2e02088c107000e0444087854301860aaa157c7d118190aae31586330d66376c31e8e7721ba4094157410f800e3a42083ca43020e18f4315810f03020a2c6ed8e691c59043e08381110186062c319862b0eba1d8c359843f021d041e17f811101861b8404a8c9101b62ea415582f921b22eec5a1810713f20bec89380f7116e1dea155c1110186171c8b2863d0eba3a4483b87730ade1512088c6330c560aac08885a782f6061c36c42fba21e2e92155c6b11d3904462e38fe10c19030e15580c30b520c7408885a30b2a18ac7b191c28557030c2d485ab18a104462d48e9c81870aac5ae86330186169401d862b0b8e04447f786af1976327c5bb8eb3084e2e12155c18901861694319862b0222172c80186e105fa3fbc3578c5517cd044606185a50b4e3142061c6330dc218ac2a080c30b5a06140c389611d3a1abc74b8e9481873a9417d817f05561504648803b1d563ab41fd8bc504d21e2408888dd053208b40618c0516b62fe406a84271669030e2a082ab05f605fc7528ead01862f163708fbd05ee2f12756c5cb0b923a8e0a58ea31cc93aae2e3913d143a3f042e585c91d464412752c2fb055618f4315828b02fe15042e585c9178a3a8e088802b017e237217dc5410556258437082fb1d2b0be43c489e085f71504155896103163a5474b8ea30b2e3a940f086d30dbe358417d4ea58da618cc36f875b0ea206ac2794ea38c6618ac74fc6af1d392e3e5c78c9a9d3b1f449794e978b8e18340f08e9098eb0e3c63a4e958c7a18ac14586e11d2a0be44f04e958c7a18ac1458ddb13d13a4637085cb05a6391e17e90f0912700dc72342fba54a13ca083c6e105f6224c08347d18b8e1f42155c5410312060415586e10b96400c17e896113c21b842e5900305fa25840528103254a2eec5a48a02855715040c4818112c21b8415589e913c23a3e6ed82f8855718f431580a5050e040c89d8a430c6618f41229017055531c617e89e10dc2172c80182fd014a040c9528a1c98c3303464d8cb500122e6a5c2c6e7156923de47b8b851e8e14c447a4c4d84d200e202ccc4b18be30dc6118bb917e209c402c4c2598be0e5c625415780761b842e59003030621bc611815717712dce01d8cb516e62984612491596ba15121c8cc4d18c20e4463846d98da61b6448a42898c7a18ac1448edd136124560d281a112292fae01d8033006a2f343ba8f3117d60e645b1422d9d1e08e41168c2c9d1f318c1158c389d1317f437082fb0c7a258475f89e097fb450c5ff838b17f93a1e0538181020539ee4b089e09cf344640c48eff185300ec65d8b7714c230a25dfcbbf05ce30a25b7c63d0c560a1c01d83af189632bc611893516dd31466288c0e987b09c476f4bad826e04f45d64b8f884e2dd2061c7890222030c46e416b971e0a640b54bf7845608a461e4107980e2e945ef88b7020d13be5fb8f7b09de26c273bc9d1073638b2739c2490d5a490a716ceff1c5a00ea738ccaf0b0e32a2734c18107362742628c39b18a12e1e01b803f07362e1a5d4cba903022d725f5c03b22620dc45f5403f807e00ec019876b0f1a00048024b9597022e442c58b949be71dcc2a24ddb8b9640ba06dc037180a036c5fd4bed97da00ea5e2c63d0dc2) (ReplayFast.packedGroup 6 0x53c1f984e107ae142c0ee81f91819077622986330c5607740fcc7d1057e1aca0eec03b075e3d9464d8bdb084a1efa0b8c5c70dce2ad44e18ab8829f036c088814f02e218ac31987d10d6601ac2858509057d05c631d863308ee00fc01d83af1746326c6468cb5084a115c54e414f822218cc315806b0b363a7a088c06b0802171c7f7811081b700fc03585770b8e17246048c93006e036c65780ff029e0fcc27083d717b2114c09881cf026200ec1f180370b8e1ef44e588150be6125a0a7c03f195a18ec657803b19260f8c2bb86330c56322423b83a108ae053c34586b3092e0f1c40785d70f1a30dc14c80b5172d053e01f8c9308ae32bc2bb85c721fe00ec1d08b13078e17b456a40ff807e166c65840db807e171c7f78401189645941ce8c5e80d7053c0b881f901fe053c0b8875700d600fc2bb803b075e2e8c2db80db03ba0fd4116823b078200fc01d83af17460a1c118842509260a2c1c781b918d50a2e01b8c91007600cc1f7919917a50a1e01f803b075e2e8c2e38c9b084a2a9c1c79010845b00fc2db81dd07ea00ec1d78ba30aee13a4116823b981a30142128230845b00dc01f803b075e2e8c1168231084a2f4c8bf8bb48463171c87e422d806e2ef48bf8bda81b700ec1d78577029e05c434580ff007e16dc08780db080618ac31986b30462050c15f40db992200ec2e3913d01b608ec6018c050742109411683b2847708c40dc82aa84631b4c36f84f4845b1ec4408849881ff053c0b880ff03f3167425191c281ff00fc6048ca5027e15dc64985b701fe043c0fc84e917b107e601b803f007645ec5f8817d16e2109c60f81ce83bb171c2e4855d07ad03fe01f8c09194a04fc01d83e5029e05c42bb83af0c6618ac07f81dd02860b6c16f81f90d66100c15f41f9806e00fc2e3913d18960e7462f91190d52308c61b827102d9077601f803717b245ec0368bf081ff00ec01f8c890742324c65283e50aee2ee40ee81f90e0603fc5cb89b516e107e601f818c83bb00fc652803b07ca11a45ec41718b8e183408382af0fa232a401d83e5006e45620a7c10f007e16fc74e84b303ba1a2c2dc804f17da18cc31585cb00da063c0a786b102d64bfc80182fa829f0c743a4410f807e01b40c641078b8e1834079c03f0fa232ba061c7d119750276658803f807e027403280690a1a30c401f409d807e1b4c36f85cf007e164c618403f8da61b7c370862b0b8e1b2c061803f013a041c0c4817f030a258421080f3000e1cc42a18fbd227a38b4193800716e600ec369814f09ce05c403585c7021d053e01d814f02e3160c4f3414f80763a9c5c78aa281e700fc04e8185020e030c0a7837b08ea0c7407981710492129c8e140f381e629420a7c09d0312053a0b8d0df01e62bea083c09d030a0274083818905fd041e0838007013a00fc06186d30c56171c365860d09ce01ac60a85430a76258439880952222043e6c38a7d15462b9c4d782c115ed041e04e8185021e027408382fe821f041c0a78095021d053e37086cb0dbe00fc369809d02fe10840618914821f041c31e862b0516172c16985c70c1a25843708dc1062d041e0c4809d807e030c36986330c56171c365809d021e041c0038fbd030e150c29d817b0e6235840a7913d17760c9c2d5891b0ea201ac5b9854b13ed041e087809d020e05ec4b0814f0bfa22da0a7c83f1c8a41dc48d89571249043e04e86e103f2001c0c3810f040a274417e8c3d029e2eec4bc414f8da61b840a7833f220e246c0958324821f030c04e81f9030e1b2c003803f0da61b842e385cb0c1a0b4c08784e705fa2eec0e8806d123605c48fb839112f63b5c6ff885e83f318f4370862b020e0a2c10282fd1cf5041e0c3809d813a1e22081c03b0066303c65d8c3b03f200dc5d683e70f860cda079ccb7181e1604655409d81e600fc06186d30dbe1b8431586cb03021084118809d02061ab421f87310a89040e07985cb2006040c5dd80c3007e0604118809d0dc21b2c36f86d30842258408382fd00760ebc170823b09ce150c8128ef913f22ff40408297045a44541438c0b1ef625ec257c36113bd0a1e01d8033006e2eb43b5878d01622e642c18b908477030c01f80f30302040c37086cb0dbe1b4c2108e890a89040e37086cb0dbe00fc3698181084203cc0618103087e08ec2a24103818600fc07981810462172c80181070dc20bf42e392a51cca3a1c081812d02a6409404091110eca318204ec5cb2006041c37082fd050e2eec04e8b2d18190a1e2e590030dc20bf473342318dc21b2c36f803f0da6060421080c301e6172c801863d000e3afc2a241078dc20bf42e38fef227a0c748888bbf13f103ce31e862b01e6041c14582051ced041e521803f01861b4c36f863d0dc21b2c0c084210462041c102423181e61b8417e8287067e1b7c01f86d30186443418c82aa81e708c42e5863d0c560a2c16980f2846300fc06186d30dbe18f437085cb0d96060421080f305a6041e0038df281e7290c3708e46807f041c118803f01e6030c50e83278d5a11d400385431e1d0bee86f83fb007600cc1d78c0f18ca32ec7cd803713ae181a118c03f01e60c74061823b08ea39e4118423b8c561b2c2b74231807e03cc18e80c308ea08c411d8d6103c23a7211dd12f09dd08c6061803f01e611d44b086e10b96400c0c08c7081e7)) (q (ReplayFast.packedGroup 6 0x3a82075c0010c89036e00086e481ab0e841e440d3874a27da061c851164d028e3ec88210dfa03ec7eb40538dd24c0c43d882110fa20b432586c50e5a190c531928b008608a42488052813b2cdc048c6fb0121014e0a08052812b292462d8a82812319ac97b408b8bc22a02037c46508f101b667b86b6800b16bc002406b8b3e11b2030c0c91bb101662d1837a809f1a0c156403f8dd2311a01dc31505d900de13c81e8800b0ff40754001800201a4032804f0a1a30c4000c03f0c561b2c000873700090006000803702a2013c8914005807e21a4002804f00760ebc5d18782806f00fc31586cb0e6e018402c8037000a00fc434804f000200ec1d7863b0c56171c2e487831d7a107c59e861d02f2346c035876503ba05aa035c03b19522ef45f98c8d02764152030c03f0c561b2c39b8061009e1d8a030c059006e030a02cc03f10d20014027800100760ebc41e4037807e18ac3658737000a00fc434804f000200ec1d786e10b961e0c6458ba3167a0b4c7ed886f177627e4501852d13ed00160278001007e00ec1d7863b0c5600144898caf07ce0164345809d00d605dc0c18bf1089e2dc403080850aca324c15b842701aa00dc8c18bd90f021e2c07c87af0fd205640ad8495069a152463781a7195901ae04e804f000a00fc02c800102a200ec36986330dbe01cc7e18515108a3224649806d15a22fc43ae87951c922e5c36c810080b3244c079400782a247da002c001007e00ec1d7800517462cf40c1817900b201aa002c03f10d2013c000803b0c561b2c0028caf000e060c39b8b71013a01842fb8c93084e08c2030c03f01b644646124007809e00fc4348005195e00ec65283e500662ee4083813b0462001c5b88427192602743568c4b0146036c069821517b2018487789271fe1018600081450c5617244968245068a376c0928920800f00fc6528bb9027600ec65783e5000200cc0bc800717e22dbc07b8205021202943cc913b186e018419b4005807e3294000803b0c56171c365860d0d1600140bb81830e6e2fc45b880850116324c21380d523061e143c587ed0fd201ba045c03f063a3f6c61240058bd200fc652803b0c56171c5dc813b01162dc404e8095227a324c6258427000a2a94048822f20be3d5c556408b8002392404e85c7227a00fc3ae8c250002171c8b290771d22256c1c2406f80760f945518aa515562a84556847d092a15fc375865107463ae202cc03f063a3f6c43689c9048e0162035c03f195e00ec1d78b3d1746107c65280010c7618ac2e385c91772041c09d861d1a36322404e86ad029e01864ad808a809f07540004037884e03548c18f330931001e000803f02ad000601f803b075e171c2e5806b006e019c025804d061e00046048b47181a25344aa8b4d0402001c4b2853118ae23e201ac5cd12a9000601b8ad9006e0c3c0268c49009200d40328063009600f4034806b007e00ec01983af0c7632bc5ed80ff02620004229915300de465c2868e7080030c3c0248bdb008e2e6c098804b187200fc657804d189200d4032803d00ce00ec8ec8b7500de00041808307068a318a01bc06b007e00ec1d7804f006e2e8c1fe912d021d00de01b806b025a00fc2e3876500c208c4295810310d20442096c037009e01ac01f80731f86288c606812d19360ff4929850d0ace054c3c18a8b0aca3c02096c03b084a162455140db807e00ec1d78935051100de01f8c09006e013c035803b075e171c0398fc3144632bc3b280db00fe14541fe8c89192638bc02283a109ba2f640988171174604b20b8c045007600fc65783e70066121c21388b516e21fd43b58237046601bc62581e7184504b601f8caf181200dc2e58171025a37e4100412d80760f9c01f8033075e24d461183b504663e4a06dc03b007e288c65783e70066171c2e5812d029a054c0a48bb918be2f6407a823905ca0c041838223186d013e01f862b0d961cdc027806b0b8e00fc06d876502d621a475e81dd8bda24f4583416b807e2c64842886915dd053e01f803b0fa2003c35682371895044657485ed15d5040e2478c5880c300fc4b4404f807600fc03585c701b61d948398c09194a1604656804f19120e84022813f006e32141f380330fa21ab4625823700c21f8c3f983b71fe217b41e440db81b600fc035803b006632bc6068ca9006e39c41f2813f15ea243c43481031916424c8cb85cb044a07c41008c2682072bec2e38af70df62bd401f862b000e417c4d786f313f1036e01f803b075e171c2e4860d01b6107c5d184ab0c3a025418e8fdb13920f5c64283fb046a323c1d0800f006e0c7c60340db807e01ac06d80951835036e01f806b01b6040c4b440db807e41cc64880da820700fc5a040db807e3024652813f006e3ce2035c6d30dbe01ac06d8c310b32173a06dc06b061e1b4c31986df0c56036c3578c310b36173a06dc06b007e00ec1d78ba31862012401a830f009a012c01e85770066036c07f817116d610940378c0517a604c429240ff808e013423d803f00760ebc5d1830f19362e6c212896d11e1036e03586d30dbe03fc2e7406b80d6036c2d78c0f0222036c035814f0946147c62485af0c5618cc358816b01e215dc0818933044a319409e889282071b4c370814d029217f418188c70205053e2d78e9c81b701ac2bb86330c56171c2e480db0222) (ReplayFast.packedGroup 6 0x380c2bb81a91a024b9c3db878d01963d4c6f8845f016900260ea8d8f0aee00246348d011b1e02640308d548013002470082a71bf60c5c2cc8e030a220ff40aa81d5013235540a48049063206d407184e10aae13b434681d7019a17945754319854e37ec18b85991c0602646aa8d0108be13846f84317801207546c78e01013235546fb85bb01b228943db878d036e453468042a783aa363c2bb80090132355427d85b9035a06dc5e540098012057e0ea8d8e80ef03440658cd7204a3402004c0991aaa0024030c1b5198d00260e480991aaa012468082a71ae201dc0048df70b2a168c0e180170632234a004c18919ae02646aa82db010e057c2c98e030012117409e8061073a37720afc48319ae072404c8d55009215dc6fd8053027e1adc193815e80ef0a9c0e4857700ed0a9e04c831b1aa90a9609b8c2e8133075404c8d8f0aee0a946968a970f4a1e6482c42a582fe06241118d70854745cc69641dd82ee34b204cc5611b1e380c2dc85bb013207746808283835e331a0eec13101ff380406583170f6e1ee43c68f3101fe0cdc66b40ff9c0204c418b87b70f4605f44268d2c813335c407c8d8f1c02166470185110132335c2828085175502666c78d711c021664701851101d2166470181310aee314c285917b183a40b481f832b0f561e943d68d01010200343e5877f0fca05742a8855308a60ddc6f582a3054a0a9c6e280ff03ba2d2c25d90cb1bb9002e7008dfb0b0e04fc04c817d1a5a0da468080cb22fe3e741418d55001637dc0d680091c050da60d4827b1aa90a0e6fd8e0102ca02640be8d2d02c6161c0e4917f021a355416f82e7035a36cc2dc82830e6a277204cce011bf6161c09f81c919ae03440e787b70f721e3479883690132380c2dc83851a020cde0419179235e45ac22f841f1bda461c6f8409999ae37ec09f8e010b0e03440e787b70f4606b40d98d551bd602643208ddc8133335c6fd813f1c02161c06881cf0f721e64798833705be0e440d681b11aaa340422880831a5a02641cec2ef06ad0e461b48dfb027e38042c380d1039e07242dc83850e1634021c2c7bb103a06a46aa89f51be2307c20f860a86d337ec700858701a237dc1f48ac2866f07240b0c161255a064a195c0d9019637dc4198d00863b138c18e40298052435a194c1530b2647da193c41f084e429c6f64325854a371218fcdfb09b237c218ec4d701b50c6e0d58cc6804b10f41fb83a918a603a421e83f7024a009218bc57d25cd0c569078f2915ad078e30081e30c022e2a187c76719d90c0e2528d3885ff0b8c147425b84b6059484742fb99d233342c08ce484b702ac12d903285db0d344bb42e1946e2862169ccfd060e33ba164c5f10bd62a5215fc3c30bea40420fec3fd03f90ade00b85b6855f11742ac42ab80923dd20a7c14f1de629f20a7c14f25660d245f4414f8556053c57c8afb0bf22bd2155c14f15f20d7c4fc8349206a2bec1558aff1b0e1d8437c85df15ba2bf415c9321135d0ab683086652315053e1b18afd06be27e405c814f1b862bfa0a7cafb0cba0d2425486f906ee0d7c4fc891120be14a429d8ae7029e12f40498ac0829f130c386814e8557208c53e92570ac22bec15585470aea15842b5857315822b9c2058aff069212a438683d111063b841af89f90172053c78384c31eb10aae2b0920685331d5473a41f9857207e44ba8ef306be263a0fcc2b91de6263c1bb81f9059a0e0c095928509ee268410389a30be210ba0fcc2b91de607e2149c33512e10a2e2f485f101150a26296861a850f033c22c860e84f704d48244235851e34f2116c4010c5e17fa07dc36d1691028e05c9222807f079c35a401780a6157c2a08017163a005c2a0803f14ca2b8201fc0170a82293429b8af100a615dc50182c9065e2b8458c833f02ca00fc07d85970b52028c2a782351591028e1bc8fc71fe635cc707888507d2028a07dc577045a35d47098ac90cea153c64b8e0707da03ea00bc01712ce05947ec824786da281211bc0d11585005e7798016846b059494e401780a614dc29f8231002e4d0411a83731e3603141028ee5051508d63748205086621d47358235050e091a00bc5290a7e14dc029823104f64d04374828910ea39ac00b82358e7e08dc0478234802f0dcc00b428b86ee2cea144cfcf086607e213dc24704f60a1e1888a331dca28d213dc369136d091e5338ee514dd034e1bb85d880a74acc12380d300a6150413ccae11639034e029854102ca3bc47ec89b906d6280a029c05301a614dc57640d381a6091e2b0824681a7014c29b82310a6e14a40b28af314824304441876f01a60dbc7c089ac848f0e0c983885302561c34371891d04360caa11ac0c1148d014e0298ef3046908ee1b18a6a846b0d8c54140538a7e15dc2948ef306c6236c5428a67046a014c11bc0c1150108d6544876d14dd08c61b18a7a843f1a047d190b707aa087c2668414845f36bc53d422d894616f202bc5e90be2015a111cc8119ad08165338aab011e28ca0fcc989131d07d632686531605000600084d483e3000413d41e98002329a0f3c001052507760008b5482e300040fa416b80021c3a0adc0011291055e0008ef6829f0004943412d800241b2092c00122cd04460008466821f000418d410780024542081c00121890406000844481ff000419440f38002))) (q (q (ReplayFast.packedGroup 6 0x6946fb8be3013235540cd8d01001237c4504805d07ba20d40a2406d8132355402180791bf6054403e8d71016e340402380df1066145403f8df71be20fe46f691b70ff21f8c41787ad00da213483440b7815e01f403c8dfb016e03361fe83f907e6282205bc04312a601f404c8d551ae201346f8845f019a1ea442680b71a5903363c987fb22f23d1445a8cd71bee00946f640b7813201342a386c700fa35c400481851c0239fc2888903127229c439787fc80fb07740cb8d0100fa37dc22e8be300f237ec04c8d55008604bc07a8b311be201341f980e519ae40ac8bc407d8332065c03c8dfb02a2010c07683fd00e901e603e8d7102ee074403c407d8132355407c920f0f4a3cc43cc877f018e335c042807d02b2068c6808361142101e60cc81971a0202646aa80431a5a03d440f8df701da02dc03acb890551010e03c80991aaa01d46b88043065a06640bb8b6705fe34b203ac15f00860cb403a8d550132234a03ac0431bf601d420f832d11a603e40a0894b1e621e643bf80c719ae46bc68081a300f9031e0c191e31a59030e21f84431bee26146f64075808601d403bc0771b1d01d602180990186355403a8d01034637ac18287a50f321dfc03e8cd703062314696407d9bd602646aa808505d901d602180991aaa04cc061832d044a01d403e8009010e033466b81071c06069c6f58b67060a364c3d287a908a63cc406384b9235e12146fb4107813235540838e01030a1ca4696410780ea01f400485270a2237dc10586b8819b02646aa8133065a061c0c18e011a5a0b8c1478ccb16ce144406640e3810a4132066c1a71c0501de0e4807680f3010c03bc32d11a50116022803307b6465a036d1ad00bb37c45868457034a380a021c22500f201d403e8ddd03ae09141268dc51b6638140ef80e31b1e01740368077020e37c40b7841f0086110c6f68baf07420ed41de87f0808703346fb80d91b6600c46e28043001238045b69197027e04dc6fd8d2d0bce2ebc92685e3165505be6fb80d9049a01b41228db3006201d403e807903ae37140218225001205bc7008b6d232e04fc09b8dfb1a5a179c6f68baf156105be11281811ae205bc09b81891a5905be06c803100861dd43b587c30f1a3d146809025031209a489f8d2c820f3774126805d00da09146d9803100ea01f403c81d71b8a010c0718d8f00ee37dc06c8225020e465c2c1858b1c0613646fd4107826204fc08340779bba093402e807d001201dc4ac8c4320e101de6ee8245049a01740128baf1bda01b40718d8f1c0a01d403e807903ae3714004845300ee130420f816f1be20e847cb847082df3774126805d004a091403e80750012038c6c78077098239b47008baf00da36cc018807903ae371402182251d3611ac7018d010afa032c8cb9201026e2c7c6968511027b05f46b8407788a609141268ded00da36cc018807500fa01e40eb8dc50086381411288770cf6432c0468077204a35c4680901f0f221fe43bc8471026204fc6f88107827a3552012c009004a3cb2036ce0500120fac1f383e11bee37b46f888311e5a0e9c036405d9bba038c6c782451b6600c403a807d00f2075c6e28043049a381466b810700ba05bc70181b9036606ec6aa8d711a0208341f683e1063d0836068822500ea01f4004876b234619543c68df7083e45e4105c453097105be6ee80e31b1e335c06882451b6600c403a807d00f2075c6e28043049a3814112816f1bf6057e0048fc280bb363c02e8131027e35546fd81b9035606d47018d7109c234046f880cd02be117c54f83ca82df04fc1f68581232d041e6f580e31b1e335c06882451b6600c403a807d00f2075c6e281df0086093470282250012041c6aa81310612082c3be87cb0ed61eac1f683e7142a37ec6f681458bce34b2083c22500ea01f403c81d7049a09146d98dc503be00c40718d8f19ae37ac0838d01035235c40a2813f1bf6057c3c287cf041a1384066415f99ae0d5c8994145844a01d403e807903ae09341228db31b8a077c01880e31b1e37ac0838d01035235c40db8e0301a2381400481450f761e140e785550b02160c20f8dfb1bee0314929414580861de483283ed1be204f62708dfa820f03446e280431c0a020c05887910f9e082c1068309019a35542708dfb027e4c72071c24501c6065c0bc8d0119ae0d5c01c40e39ae202646aa82451b6601d403e807903ae37140718d2d115e0b9c1ab828f08a2061c18487971c0237ac3d781a70346380c68085111365038e6b88009018609146d9803100ea01f403c81d71b8a077c021824d1c0a019c0c281831c02335c50b8357010a038c08389e10692286400987b5073e1e1c0b78a1103463402083c2df200e424c3e0850f2309038e4408a61077d030e04c8d5501f203d40ee8d70816f34b41ec83fd07ee0fc46fd8ded1be204ec1d0845f078a413c3fb40b5903617b406a4099833e067468080991a5a05146f58195034235c470180f7010e074c1a681590f661ed43cd8793118a377405b845d08be37dc6f883f103ae0aa204cc19f1bd605dc6b8819d0342340470181850306380466b851101920d340ae87b50f264532030c0d30185002600480611bf604fc0af4061801202646aa8c5303aa363c09e81371bba34b407e84e309ae041a004c0991aaa00246b881ab03aa363c1538dfb035a) (ReplayFast.packedGroup 6 0x56391865d02b5003e02e8363002a003c67a805f02f201d47c088e080eb01741b78015001e33d402f81791fb2226202ec00f19ea017c00a81870e6624ba00ac00f19ea017c0c18ceb009633f40248cef002a22bc02e4015801e33d402f818319d601d4681806500c6007c033806904d235b400a8cf911020b9c1b788c280bf017c9808cbd001e33d402f81851a2a01e4684842d02ee33c469a80751a06012c67e82df05de141c67c4079801e33d402f817719e234d465e80751a06012c67e802100d201e416f82ef19f20ee413b841f013d01e6980805f99d6017c0108b4e80bf0124677804b19fa32f402f8cf9001e33d400f806700fa0b7c03c8269040101f60248cef009633f402f805c80f301346858d0907b60124677812f197a01d422887970f3a1e843fa87870fde1fac0f180791a2211fc28180d5113a181203cc04d1a160e841ed804919de04bc07a908d083e45a422983c480bf09dc457403b96a60422007c00f007601767b88cf8808b0e6c004403b801e01246778131009a342c0258cfd00ca019c0188227008a342402e930119d622bc01d82690f3a18fc0388d0e80bb012c67e800f009233bc65e8277115e0172022c04b19fa089c018804919de04c40268d0b00a20f6c0228cbd17aa09dc4328775115e10b47988ceb1a2a44cc0bf8cf0808b0114675800f260101160258cfd009233bc0268d0b00ca018c0338069115e09a400a841f0f99003e0268d0b009633f40248cef00ca018c0338069001e33ac0228bd501ae17ec004807919f222bc134863f00be005203cc04d1a16012467780650036019c13f8b570c7e017e20f87cd1a11011616f804919de003c67584510f3a1e1c3cc802f02620134685804b19fa0084028805b1a32011467c805f0eea457c0258cfd0452002400f80670402400c1348cbd23e2078a02fc04d1a1600841ed805e808b0b7c0248cef001e33ac228879d0f8e00bc098804d1a16012c67e806500ce01441138e9300e23c0c65e8d0f07b6475c684400f85be0124677813100ea340c0268d0b009633f4010806905de33e403c800f197a09dc749816d0f8a0f6c3c28d0923260282007c079009633f403a8d0305de33e41138031009233bc098804d1a16008402881891a2a1ccc022841f00fa343c8ce800f1a1101f61ee8bb0808b01246778131009a342c0108069077231fc0228d0880f301d468182ef19f20b7c0e4804b19fa0124677806500c6019c0348b9f17aa035c2fd817d001233c403c801504d2401c3e087a3183901e621b844103ce4bf203ac04b009233bc169807500f20a3c675407980fa01e465e804b00920b4c677813302ee06146788d151a6a038c07c8d1702321e943bf82ed034e341a03ec18300f30e6467a4077872e002203ac07505c633aa03ac2df2601017e8af8d0880bb4c04675404384560c1c172403b85ce1142012cbd70a19002e3d28f310efe03441704009801201746c7803b1a02010c6fd802519ae034402f8df700ea35c40d8800b1c06160403b860b087637b41f28ac280ef010c6fd803b1a0201d46b881b11c0601746c78581004a335c06880771be101d601d8d0100ba363c0128cd7008637ec03a8d551902160403e405f808637ec1f4805d1b1e162c012823719ad00960218dfb00ba363c03a8d55026202643d187b700f200ec680805f204a02643d687eb0f521fec06e80431bf601d46aa805d1b1e0024012860b1bda37c44fa88b50b0e114c7008da11a49017e04c87ad0fd6010c6fd805d1b1e01d46aa813100be35c45668df7004a10fc6f68e0107ca161c280405f81321eb43f587a9008637ec02e8d8f00ea35540988041007634040d8800b1c06030c2c0805f0a01026603a8d5500ba363c4268c1d027a34b203ccdf701b24692021c05d1b1e00ec6808079008637dc2c1807c808700ec6808043106605340a98ddd1a5a01d43948d5480f301d46aa803b1a02010c03c8df7106605340a98d2d1bba02642118a151bd60c1c192409980ea355469680f51bba1e943cc8b3280f301746c780751aaa04c406c82a300ba363c01d8d0100f201f670181bb198d01e601d8d0100ba363c03c82831ae101e60a6805d1b1e01d46aa822300ea355401d8d0100ba363c02180dd16f614541fc8df11bda46dc83f8c1c80eb00ec680805d036a01d201dc05d1b1e00ec6b8807903563554065807d02fe06046968cd701062a5c78a87a506d6434a03ec05d1b1e00ec6b880790356355409881b301fe380a03cc05d00eb331c6c7403b80ba363c12587910f4e00ec60e8d54807701e402e8d8f04961e343db8c5300fa02640dc8e0300ea377401d80c71bf604fc05b40c781fa1b2418e40b78b024b9a04cc07d00f201740aa80af038613b42758c530076139437880da80fb01e402e8d8f04961e443cd8d2d026e4a3416f807d068613b203ec05d1b1e34b409b8615001206e470182a50b0237dc4d48dfa80f301746c7824b010e01e402e8d8f1a5a04dc3c8879b251a1e3c3bf80f706be056203cc0af05520e0c02180751bba052c1a2407787be2b0a03ac05d00ed01b602582a880bb02646aa806d1c06066c6b880f900ba37ec90787a90f261e943cc81a51a0218440638cd680bb01b4701819b034e06940218151019a0174076807480bb01b4701819b034a0334021805d009a254a02ec06d1c06)) (q (ReplayFast.packedGroup 6 0x20443c68f31203e46bc6bb817d19b9043e7b88db500963724113804d1c3e011c00780491ab6043c9808d32822b10942138e2703123372087c3dd019e085200ec035008600dc032804d009600f400e80470092003c0af865d1fc604547b8816b1ab638846e48e1f1a6636d406783dd01ea04bc087416b82be05ac32e804d008e071c0ab932b11b20ddc485415f808e01340a2890882470ddc47640358086296c0e38157006e011c007804d02da05cc229803511da048c1bb815e8323011c007804d009206420b9c043006e05ca0c8d3371abd05ce023804d0d1e15848e58047001e01340b6868f0ad636740e38a5b02ae05cc4a8837711c905ce0b9836311dd05ce0b9837711c505ce7a7865902df0d8c44c416d9c42116470f416b80ce01a430f86131425010e01b8043009a011c2a3868f08f22402091c96b070e048c46b415f92de00d4485415b808e003c026804b1b9a11646e84043809a00dc023804300de0e24485868f001e01240d381b31f3217ec2b0815b08b2358c6be931f1839056e032804d009201a46af8e3b1af62b342868e3c8247011c0078065009a019c18083450666056a037c5730589010e01b806f008504664a188fb1d963c343a086f7143501be023804d00de012c03380691dd2184a021c043120200d601b865d1fc63dc40348021077600740328115008e003c026804b007a012401a80cf08b20d9c6af8dcd1c6236dc09780f507c6043e113877a806b0464010806907763dc47198db9009a38ec023800f0096019c03486131c9e05bc01a4043806e011c0078373009601240338069024621fc443884b021e057c021895d02d611646b18dd1060e235c083861302da25920b5c04d009601245e887dd11ae041c4b24043908600dc1b9806700d205ac02181190c25010e026804b00922e0c984891912aa080c0b98d631ba20c1c46a922906fa010a0b9c047001e0134025803d0092033c22c8d5f1b9a2f44099817282d7212c38e8037008e003c026804b007a012403380690baa0afc7a48613164a04cc0b6888f02d605bc71d80cf08aa2cfc3bb87910f92064401b8047001e01340258dcd0d6e007c13481f7133e400c3088ce083230134025801f00ce30d410089b124f609b44cf416f88b2175c6e8416b82d640420b6c5ed0fba05ae22c8e4e82bf057c4b5410f86e621fc441876f110a208433a8047001e0194026806702b6043c4b5816b12c6041c1a2416b80ca019c03485d50c261adc925836306fe23aa087c065009a012c37c816b0dd2325c2f486b70c5e4c24925831306de0d8c08785c506fe239a087c955114e2a047d58f850a523e84087416b809a012c4ae8c950b8a17a4984896482bf00dc6ce836f1155056e70884591c19048e484836f1b3a226a087c93f0a5e23e207ec3631e1a0a244714043976e229a01bc0fd008624a401b85750eb900de07e80430246043c01b4145838e4caa01bc037027b012c023867d056500de03280690a1a04f42a3872300ca01a428687d300be1d4c0238067068a012c154803702b648b40a0413d9ea2013402486d70da1043e02181230ea6151c1b9810f027a208c0a0c04d009624dc45c84df0df21d04442882125de17a4984891f0b8a245a09ec65d00ca019c82f82cf06fa0d1417c817f1fb1043e07e804302461d4c0a0865d20be14ec29492650172053c03280690a1a1c8c2a38067027a06240a2815b068a043c08384c3126e245c479891f11c2243437584090ce221841a789ee82b70134024909f0da20bda0a2c01f00ce078410041418246010c00e8065022a04f6031804b0036011c33e81a7036606340c585430c0602b202fc01b0042072c02f4123808603f460041198cee204a07ec56100874acc08c80fd028224bc09e840b009a012c02380490aee0aac27d85b3126e2234494854f0dd21be41e8830f0e2222144418abb026245ec4108ee10e2e1c4c28d85e9098e17941c9891f057e048c0218dca82830194026804900d20aac49b890d0992143449484f9252a1c344708311119d04fe023804903aa3bea09ec047009a11e4484813d120a011c0268479008e012415585b3037e05941b188d8827b15dc08c41238096011c2eb8cfb08b2373a07ec0fd02330134024806500d2044628684f081fb011c026847900c6019c2a087590eaa04442d986f51f660b1c49b8901023203f449182b9114103f6026804701fa37ba08cc5410dea3ecc02380490a9e06fc93b816511460d8447141118a8249d2083c04d009619dc8fc40bd8a9221c2027c0bd0cd23f948fb84cd1dd21c243409299009e11dc10e8414809f133436d8fe51dd21c243409299020e1a8435581110902013c20a411185420442083c6171fc902f67f284011dd2090438486812532142c24f80bd00fd03fe7f28ee904820aac091849f043d03f667f84591be903b6199832f1401039681281a3035e062a071d26513b5036e05c893101b5037e1af8f1481b3011c02682c50cc2374a06ac66701d6097412c40cd8322212442c80c5019a298c127922a819b170c33585f10322211c424834110b2101439d40c783aa053a061c4111da102de07d80b706be280a05bc0fb150d027e33784070912118a04cc80510163a2c01c8e8480fb365c0bc8cda80f3152c414888704ce144a03ac0530b6d017e386889102d50176414888710b9) (ReplayFast.packedGroup 6 0x218c30c8dc71c1a1c5446085e90bae4c2445f400f80620e0c0074031801e0b343868f6e8043012c0238069056604f4035400f801e19f400c806300d21a2425f400f8062007439c80191e7e32cc007803d0041003e023800f0032018c0348269057a00e426084bf01562de40964021804223b41b788988063095c018403780ca012c02480670eba0d145e1403180420074018803711d900c6010836f02dd00860028fd88023010c00c4005800a05944704005800a0044018802106be22f4461852d02ce22ea02dc257057a19f479f4021804200140088529003a1ce400fc019003e019c7d992510cca452c5c986ad0d36418c7ee4021804200c600280110a520064018803d00871ccc932905f0d46374a01ec36306c222b201bc96b0622235a018c005002214a4830816717dd00160088529003201340248561006213c42d78004806324bc0b2816a80430d7c1b08894802300442b0816502ce00440aa801d006200dc010804311c500862a3802111da1aec30d80fd11d220945408107119100861bb83cf105615cc010403791ca0d8c4a74031802206cc0cd801900ca018c03485730fa600c425c81fd10f100c6391801900ca018c026804900ce01a48f487d3097e12e402f926510f2150c19e86ad0501004600881c902ee05ec0188199009a011c024807d1a6238946ac8e1d1a0a020c06480f5025e117c81580b2806300740b28373009a012c1bc83771d822322008c16511c2059c0aa8065009a0124034801100da15040884011a48a0dcc008803100d90086137802080630064026804900623c4400285b880631f84445801d003200c449c873f127e00f49348e59006e250201ec04b0a9a3ba448140318fc2222c3ef882b009609bc018854b120a3ba439f894c80631f8444587df10560a42008d24506e60064031804b008e0124033806900b600f4036872300de00c40448dd71ace344c6d38131002237f435684c1097e04b41634089803a153c2a5890514e20d7c82f88bc806301bc00e80190e6649447b880310a960d7c45e4031809a012c023804900ce375c6b38d131c7e369c6de8131019600c40ef801122ae37f472b86ab248501be00e870106220b2c1a986252686085a036c363125d016e1af83611176228c830804386c6251201ec577007a00740238049001e36a472c8d690196153c0988c6680430d8c484400580c600843978a71000900f600c804d00923c4201bc04d00961a9c984401d926e007400c8047009200dc2ce85b516f900de01b801900c601a425f80d90d0a1d1c01a403780321ab41c4804700d9007600e8e75126d00d6025804700ce0aa41598257248500862cc86f4803b24dc00c806300d215c442084be80373a0c25c4019809a011c01b8035003201bc485868f0ad600dc00e8035008e0064037890b00422544491848b03220454134800f128e00e467180ab11fe14ac725818922aa34da00cc021006e0074491804d008e022400c840d003600f402183631de22362021c019006e007449180210112006c01e80ab008e107c0a2800e807b192c0318067058e043c00482b9114a3d3c451401b8032008401b801d1246018c033801b01560b1c00482b9115a1f4c43c401b808e013400c840d083e00dc0078069015a057a00cc021006e0074491801b007a01bc00c805b11fa199402188fc807b006c0448021006e0074491872b0c9623dc0678019058a1a2401e854706e6326408c4019803223c2067c08900421cac47b801d12461db402d88f4815b150c2074089806e0074026804712460224056856b0d1d02b60268047015a206447840ad9f6a043a044c021006e0074491804d008e107c00d805b10320066326866d00ca018c026804b00ce01a4482848d1ba238ec04482b50d26215473590c1119600647308f0d120d0226336804b008e3a64154890706e61cfc2eb909480b7107c00d8269006e0074491864d008e003c026868f02b6101c2448547193a022402d8b44811319b438e885710aa0d04735808903ca43049348f0d04260ddc3e7825480b700dc02680470d1e012c15a82a9034e0e6c7cc401b806e00744918047001e018c026804b0036019c16380ad00120ae44ce889b0072033a010c037003a00d44918063009a012c023806700b600840b682c7022a002415c81f9133a226c772813f114505b601b801d006a016c0108ef102d70d8c470413f8ab604fa010c0210a8224ba010c02124a224ba010c92300c6006c010806700d20b1c056811500120ae40fc88ad0a820ee4591405b803a0084034853f0776016a0afc909028b30cc067411580c6019c16388b105720022087c063009a011c03382c700120ae4206889a819f01340238adb19c5016e031806708920bc492680ab0f3d010e3e98730807b013402381c723c900d601b8706803b00dc0218035003a472c0268047028a242c0e38a5b02ae0ddc46c401d806e010c8e5803500860134023801d028a242a00ec03500861a2c01b804d0042011c034800f1c42387c1ee801d1a66057c20f81150772386a00ec10f05be010c01b8e21009a387c1ee8047001e033c0258dc90092356c00e80350d1600f40178b39025e114471487970f3a1e3440a805b1e06407c24b84951c5608a46bb8531083e195c0048e2719321a6428e8118821f010c01b810f1c41057e0678495101e)))) (q (q (q (ReplayFast.packedGroup 6 0x27fc1af8a82803748540a7401580363a0400a804307623bc44b340438222010a02ed2591511010e02e882307621994391802115962a2492f81070a560d7c50282cd024e010c2618b09162202f432986fb0bda205c41340438432182445481270112007c26684cb0152010a02ec3b11635005600d8e8100420054078811500ba487c295854b0cca09a4391867d1fba0af40f090631f4a029453f81ef007a194c0938a290666227404c8a8100de29ba02ec52b0a960ec433e8ef11fba0af483181ef0246019408c8a6f10160172091c9db143e048a08cc0650706046453741238dda0cd49168a291fe622143ea87d905d2455437e40f1802a3bc454240158042152c3918377079e20ac4038f1324be03c42958409262a1d0c2618887024600d40938a4b057a03c401a82df06ee14ac3a188850fb20f3c41593150d861afc2a58015065a0c341858f15040e199482f867d04ae078477e930d055a061c0dd8d2b0736349a00ac6651f4a14ac2a582690cfe2c143298099158e095c00a41238aee0ec4097835f024504be04788430e46049c33e8fdd057a0784831809703de29143299323086217a42419334824f1c340f441238762023c4e68065070627b408ccf1b0cea273a08ad25f020d044612b82bd0706031478c401ba56604542948543023204440838b1702460f3c41593150d8207d400d412386e60ddc7378a828037102458b871f04d24c5428b84c30d7e055400d84fb01322b1498781231615026633a809900b9006e58b8127158a121c33a801a824f049c0378b0a824f055458b81239e1a19c444386271e120d4454141118aee04440104119962e15dc08891c6822b15dc26841118a761342071c36106d6276a02fc05f020e1a2c39c92d080bf041c29e805f02220454071811920c2276c1bb82570cc63f9a071c36101c504669328978822b2804542906106c226da088c11106be2a12088c10702220cd437684130be217a404d8b010bc229fc1888a44822319b439c8377245a2a1419a86ed093629bc85680210a9e0a2c64b405f80be044429e866320be04544fd8fa921321b3c94f41158a7a198c82f833506d61cdc367929f0136096c4d841118a7a198c82f8a0104b60dac4db405f8572044402f89b682230ae429e866320be017c4d889790dd617e4411833508260de44c54107a5662abc0788ef314cd03c61a48739040a041c07885e9022217845534111820e03c487d8aaa820f2aac37c8739069208141bb88850e7e3b1c55386751cfa2a72078caab154a1bac37c88210e2a0cb41af89e50e720d24966820481db262c18889b680433bcc53d802101da2bc407889ad20c24c9a078cef306c229ea076cef304610086577802125662bca010c5291de629ec37c822f06ee0444444877106c62bc42a0814f004203b42c78107165d0086779822f070614a4078814f14f60ddc088836315e2221c40584fb0256019455f854d022a20dc0e485431542118474283c1015e16840de86e3099613340b184f70436008208acef3045e019455f8a7b06c62bc42438543154103c677980f1045d0446779822f0df203c4763410f9f4e11ca083c6eb15d1017e02f825a81ff0f542ae80eb01fe13c207ec22107060b3427b40f18ce219d45758e7d157d03b62a68065157d03ae2ae804e81b704c47a6811c809f0f5402740758b2e16a42d685a500e9001600280da81ab001406a4075800a01d206cc005056d0056002801480a700140294017800a005a067c0050561030600280f0816700140ba40ad800a4bfa049c0051905022600282c280ff001424f407d800a1f9a037c005018101b6002812680d700143464069800a2112033c00512a50196002809280c7001420e405f800a076a02dc00505ad013600284ce8097001420d4049800a05a2023c0051255010e0028920807b001448e4037800a0d6a018c00511a100ae0028ea880430014015401f800a01fa00ec00510b500666b28d450b16358a008cd391e2a3592007c67901d500160078561008e00640078005009a012427885b1037d003e010801d119e003c1888928801f0074010800f0022150c29d80191ba6233c002873906f2053c470890d0a9624a47ec81408023008400780050022007c45980311192116c1b58896806300441af88b2803f0074007873900620c441b0801f115500c6018838111c100c6002800f10762384018801d001e0044188803586be2802018c00f000a20ec008802111660d7c4644021801e00640328063009a01a401092650a1a42ac25c401b8b1a1cf2007c005003a00642418063008e0124034800f129e00c400d89650ce21bfc01a8037097224242a6873d11121dc41c181cb037a14e40e487fd0b2100de00e8019093a23f4026804b008e3d842b6805b11da048c4a282c1115900d6018801900c601a425f83830d1200d200dc063009a012c03491f9020e006a018c00f003a1ce446b837912d600dc188838111d9006e34084be801f003c00d802180ce01941a3804b00920c8200dc363000a007400c80470092006c1b98379037a430c46482610041006e00e87390eba019c032800f068e006c47283cd25b5006e002800f006222e4294801d0e721d7400c806300d214b401e8523003500f6471838114a500c60338065001e0d1c00e87390eba0134025836d140222cc37c86e901da) (ReplayFast.packedGroup 6 0x41c01a865b12be049c166805b1622130c032803d1596151c33984ac8027004c03cc3610121004e05f8e810042152c779807900061c8c9328107081200d432d80cd06c2237c46d8a850df2036c1e78743042e20ac44288730fb2208433e84c30d7a1b0c26284c7024e28a419991fd144217a41038fcb1502082496c82530025036e7408ef30042000c01a8739071e48b411e8aa8819b3bcc06d4079817e19b4740800301c649940108107081200d424680cd00f1038e1b583611de6276a048cef3012102fe001814e807b0e0c27b821b007a058c05f8e8c819b20b4762409d81ee3dac084409583320642048c05d13b5022e7118e290b023662030c3730e9604ac0ca819d030607540c28e7f05b61ccc7fb814f022201842968d1519ce0dbc01c407586e636a438d839324963852037c531020d01761af801506d6015e7798992808700544dd40038532000a014ce171aea144470a40038a8200a400181d50ac216ea014cef3002a1504310802909060174021805713b60dac4c9405786ee0d844d890a1136d00fe33e803e80533fe4001c003256600549368ef300064acc544400380520d840018ef3150900a600a89b700070054001875900ae00a44cb89b10df2208c4c6833306f2402c4e2806f12fe01d42f492ef10ce39ac3eb8ec70ba619d41038ee9135501d61bc83332016271437c8075110a3b1c33a8fe5135501d61bc8333201627143ec91fb0ba501be532899680531d6402b800300ea26c437c92b3011e0ddc1af898d12fe0b3405c87370c8e05cc07e880113c63b1a001c057000600541bb884f1361000e00a875900ea015c37c871d13622adc2fc806f017247bc39b862901160b340148003102e263c97a885901fa0e0c2a3826b150203344c8408b811629944c3408b86660de404d406f80ae26c4048806f06f23bcc04540919046015c4b983350dda0a2c2098373012202740d7923e811700544c3406fa1320a4c04d40579de61d6404580572566025202bc3610df219b415c864f00de0ccc860836b06f2026c4438add105a3b1477984af24ca29a4244805714e501be07183732482038c04583610c9e05a444392f50a8e0dcc37c871d24ee04040378a2682d3193c15c866d011620b434885f902d1038e15c808b213205a2045c82301161d6406dc3611505024602d8a808117208c06d836101c60dcc07e808b15020cc442c88490122176c0d7c3c1040e1b52071c3610c9e0ae437c808b15b9036e41180e280530dfc8de4017802e165c0044017802e16a40044017838600a40ea812b002d00a60ea85410a7e06bc2bb81c3002e0c0452c868b02fe06040b2856916c2071c16f89e104d20a1431c80290396073c3dc8f3101b6353c66083711a95072e6a090511a45071e5b08569038e35041478d22838f073c3de881501b6354c6a78d5107d2126424b8a6d08ae461c6a641c38b4a00220d7c075001106ae959875a83471d141b1836f1325028e16890c703f60bdc11f80a283330cb41cc8c78832331e41c78d9082eb03e418241738bd217844e0406f80de1a240668a80811717a4164808a82df2a3c2a48a7882db2bec56789f282d728e41468a570a9228fa0b4c16b02d229741b1836f145a487c4d8416b93a60db452e801506d626c20b4c01513620d847798a2c82bf08d46b5415b86720cec00f4155868e399492e41459a660b9c6da405b80b64b5c730825f04c60b6449d40298052482a0a0c52f004104fe0a5906e827b197c1fc8401088d04be32f844a801f1c94007404f87aa013c8f4405383aa158402940ed81da264a096c60d1b5904a6074806a80b70e0c02d40d58db60352091c0d7001104662c182ae822b34ec1718e1482233cd458e41038a9614d2080c54f01a503c63ae87050e9902f61ee828681531e143f680a880a7014c2dc40238486008c8fa827d0cfa0402036c06d07fe04b417940a987420f6c1d940a5852a040a04fc78f2299026609587da81130af425b80151de2053c959875f0132027c5418015057a09a41b18b5115be153424383771c9a388414b829d034e06cc6e88d0f0112368c6be827f049636e43c8835f0f8a401a04fc01504762af204cc1071de202a442b885510120264537876f100612343268ef1002a09a404f8d0f00723574745409f9de20054057809f0a9a2a6c0e68a7e8133005477880a910ae02642468c9d194219340528e21017a101c1a58340817b0ddc1b18ae4813319b43378b69013102a62468ef1056a2d1499486950cda04a42f48a790bc2029451f83751c4102962468ca3002a09a415a829d053e343c044803903e21014052885726520d8c04c40a5891a32743268721100610c4294853101320d041a88d7d02f206cc3b440998cda19bc5724089979e338a02dc6830442398496b82b307a602fc02d405d848e017202fcef31511017658e8ef3002a0d9201ac52b029d006e2f685f11525005601a86650036417c2a08fe303da005201ac7050d0e0e2431b92b680373bc400d92b300b9006e00d8a85006a006e00d853b13b21b3400a87390d161484268401b802a19b433280210036170432485f90dd6017c0448887108620b44d385d125360d72044c6f90e7207ac99f8fcc8037005453f89fb06220ddc3768335148a104c2f485e121fd005600a801b0112150483080431fd6022600a814e8087)) (q (ReplayFast.packedGroup 6 0x356c22887970f321e343dc81cf0c22341c0d8808b0182311203bcd9901a206b40d48e291a0e046471083fd0116043202ec04703023374699806f00ce36641cc8e09049201746ad81ad035210a47148d0701de0464710405d80ce3664023818119ba034469981370732382402482df00de11443cb87990f1a1ee40e780890c22341a023cd3300de019c6cc83991c1209240c980e700ba011c2148e2304f6356a02ece2702ce01247fb806f00ce36641cc8e0904920b7c00d807b1e2a356c0d680570026017405581de80cf0124037817b02f205dc7138cdd1a660bd40cd8197032a019c7148d071ab60f64569852701aa387a024c07702ee012403e40779b320e64704813f00ed02260d880e1008e022a03ec01504d205e40cb803919b901de02480b680e70d7c03f40499a66006c1328ff7009238241cc82e31b3205e4039921303c501ce037801b23e648d40b1404980de3fdc132801b049201cc0ff814502c648d4073808d264a197c024815680e70cb4909810e80df00240398cdd04ea01bc6638d99000e388c01c819d032e356c6bb813502e6084201cc0391a0d01ce0378cc71b32001c71180090036061c0c181791c4e34cc6bb91e30f2e1e843c687ff00e638a40d292711a0d01ce2bc85110a6501be03b8e0880b704440b4852b035d007e35783f71071005e33d84a1045a3352009cc6d00fa1da2003c1d518224ac40e98013003e1d2c003832d02a23fdc00b86b7008e492c30482cd09ee081c00d8d9d03ce016c06692cf01b5005e27d801702e2013c00d814f01d6070c010854b2012036a027c01b01b1004e009801f8706005e7e18fba801f051c11f91a080030e3c027839b00020254007801702c2063a007c0090356013c00080950012003c6f0869b067e397c0ee401383ba15d4078400f8012120c00789bd0c7218c41ac8014801f00248b781ab1bc61a7c34b858b03ca07b45ce80f28003013c04a806f19a603440048001001e06ac3538de10026007c6f1858b029d007e1268073003d004e3458cd30aee005c6f2842b0932204479880a12616004a007c06f009e002400d8cd3012a02246f081ab0c7218c46868355001e005c2268de5261610ac0098100801f00240d581dd001e197c0fa85891a8606d4094408980de00240d5809109660222048c06f0012299400d80950356022495984b50946167493b81c302b6379c0f7854f03e102260d5869b18260772000c06f0012006c62080b9012a022417581ab012237a41f083ed0001024662086a71bc20fa41ee80019bc600046ef4089850a004c048406f8736013e6c48d9903560784664827500360242025c1eb0a5e14c4503401b9de64acc1b18a89009e053c025801b00a7152c010401b809e053c00d836300a601bc2968a8503fa3262037c04b0041018e081816e809f0d8c54281d500a60d8c377801b0096010c07d804f00c629fc4278a82809f0084083806f0cae3b9464c8eeb14de151c54080ff009d014e9598a7480632ecc6d4401ba5660d8c544803103aa0e2c1c6838f0096010c95980fb06c60de412b8089057a0aec0d58d95003628bc0ad850900a5006e0ea81ab00362a0407e922c8037175400d812c81131dcc00b8d8d00df05040834031871a4acc0ee800900860dcc07d836d245a0b3494192330e1a04ac03284f701120a6c95d8031004e30640f4404b80864acc037838d009607740048167057a030c063404b808603ec02592330145031e7da91c9011101be9a0804303f64acc1b18a8900de031c93b814e818f1be437487270402031c53742018a9a3adc0fec65114fd01be02181fb24ee053c0378fb5244a12ac1d5853883f70d8c541934125660d8c544884f14fd03561f88e208063133401880d483f314b401041b582ce10620d1c18b087e06320b9c785024b1e9c7c440c7882e049203ac17300ea0d8c5474075941a0db40b9405d80ba068a00fc40102a6007a030cd69008b018472880751c4e067c0da82dd1b52345406580c707d20fb41ef8e4b1cb639048ed8044818f2b0c6d4407580c204ac09080c700e9018672881f9032a067c0ce8d811c4e345404380611a7604ec0cf81a10e9e04ac917809c83f304ac0908c6d037201d471341f781ee3dac94641f583ea26541b781a283eb0d8c02e4003800609e2078c00301e102de00180b683e3000c51e41ef8006158a0f6c00313b907ae001898083cf000c77a41e5800626fa0f1c00313a9077e001878283bb000c3ae41ab800606aa0edc0031461075e00189c6839b000c54c41cb80062c820e3c0031519070e0018b1c835f000c50741a380062a420ccc003153506460018ae482e7000c59441698006282a0b1c003130504a600185448223000c4f5410180062692076c003133503ae0018b1881c7000c52640db80062c1a06cc003162903360018b0e817f000c5014091800626e203fc003150d01e60018ac880bf07842ee81291b3901760018f5e80b7000c4cc404f809e03ac7748fe502420364120807e80af16e403e85ba8087000c0d1401580062782009c01319a609c4667401384ee09d46d84003a566000c0a780570692016c0218013002a1c8c1bb83cf10560174932810701da4c54261812680bb004c00a805d12f1015e009801500ad016e74080208087010c009c013256601e402f926504a23a0400187230042) (ReplayFast.packedGroup 6 0x11c287852d03be009403f81c300f203ac38c8da5011e0ddc37c840b09fe13f42418093023a2034112820e808f15ac0104045a56607746d48037009e063c63b81b30362024400a403782fa00c60138ef30047053c00a80ab020e011c1af807c80334acc0118019029a007c0ee814f0a1a0ff41cc932c804f00dc05b40238032305426984db256605340ee9123003b013c039804b18aa07a49254019a566008c00c8001003e0774027814f0e3220c407480310296009c035804501ae032c004801d0492492c14a809300bd01160988041008a35fc71a8dbb1caa03e4019823307ce463a022c1310082161c6c08e371b7e396c60e83e508de1ea2018cc7b0b0e00c2011c019008900760688d1480334acc0ee816502ce06cc0d8817d071e026c66e8e2700324acc0a7858703ba044c0128c728033313400a4001a566007c0ee8023000206b46a28d1f02fe01246b44001a566008c00f81dd029e00046a28d1f0032062400e8d6880334acc01181dd0002347c00f8d45009e053c0248d6900a20064016805b00ce0e6c1cc8009015a355a028c0590bce30542b581290176031a024c14f003b16242c38d6306f63592000c049003a4acc0ee801f0316050c0dc812b071e00041cc924b1c11012695981dd003e06e46cc812b1de648b2022c01f031d007695981dd003e06dc0dc8051008a34a40c4801c808b007c0db81b900a201b400ed2b3037207740a7812b09d601140248c7d003a48b2036d2b303ba06e40c4838f1a65008e011806d256607740db801f19ea06e404d812b02420e541c980092496340a036d2b303ba008c67781bb1ab6007c1c78d4480c3021407b8f310f321dfc899832302b209a416f83490029008e959801f03ba008c0d981ad1a8a0e3c6ad405189ba06f2016c56b01d9008e9598105003e07740c5818d005a06e46a28d3f17c20e6c004802304e64a32011cbdd05be0b9c0118d46805b4acc00f80af03ba06f40168d6f071e35da016d2b3003e07740168d990732382404c806e805b4acc07b8087015e007c0ee834d02b21ecc3cd88c5005a0e3c6ca402d801e0264154401fa56607740d381a50336068400f8185030e00b46ad8cef1a3e34fc661834d01ee0142016d2b3003e061c0c2819b034a069c0ee802d19d634cc6908cbf069a03e4028ca1915661ed2016d2b3003e061c0d0819b034a069c0ee8061013633c4016805080c315ac959801f030e07440ee8f15109a0b7c17182e70f4a3cc4094841f235e01566688b7f19b1007e95981a1034a069c0e881dd009e4ba400f806100aa356c8aa8d3280c333bc68a8ceb04f601846884055a566013c0ee81d103360684036808700aa347c0418d65000e355c5e382e3069a07da041c08702760d3404e4055a566013c0ee81d10336068402a806c804b00940ef406d9b0234fc690827b1afe0186286803d03bd007e95981dd034a06840cd81a703a2060c054801f00a201846bf8007071635d2030d2b3030607740a78087069a01546b48cc301b603243c780b080ab021c17687b30f6a1e9c3c98f8900aa4532028ccf119de344469a82ed000e1ecc68187a702e9007e95981dd00a2007c6788cef005b34d406a401fa5660774027814f00c236046628d3f17ea1614016808301922d6409a8d7d00120224045806d1b0a0fb404f8f31235e45ac20f801f1af1027e3d28775023a089411c8301068a35d2030c4fb010e0d3406a80611986032404f80db9e621dfc56b815c81ab0bb409a81250f6502a6959818303ba053c04d8d771ab6389c66e808701f202a471183150a3102a6959818303ba33740a780d509b2179c2958ad71c3e02a470d40c19f5a030204dd2b303ba341a03ec5310a56071a039c62d0c6a015a02fc07d00be0e0c81281f28093137c19f8d950092384a02ec05d0251013e04d801b009e02fc77880728137039c027c01b009e026c001d2b30005026e00d804f00fe4acc0e18377259a0cb4075809b01b5013e90f804e81e334746bf404f809e3fda077c1c90346297a076c5610251039e779801481c307bc1468549032103660c48fc30166493c05b9175019d035607c81dd000e3824099903f023602143d28cdd0f32060c4628d3281a3161c68840cd8a563962046cd451ad616046b2404f8036013c1c4808d0702033407683730706076c32782b90e022b742f48009053e0a5c7e58a810be20732066c3810331013e1b0804f00360e2404781d6809f0e0c4c54017802e013a00fc01f009d017e02f804e814b029402740c7825e013a01ec03d009d00fe01f804e8187078402740c19b3a013a05dc62f009d024e049804e8173313c02740b583b2013a034c069009d028e2ee804e8143496c02740959ee6013a048cf1b009d023634581aa81171a9402740898d3a013a03ec67d009d01de32f804e80cf12c4027405d893a013a02dc4ab009d015e357804e80971adc02740498b0e3852023c04b00b500f61fe813c80774acc0e140358ac207541c18034807304ec08487970fea00ec1f280b4806b0b34966812b0e1a13dc01e823f0676071427c84f301761452009c06f00ce36641cc8e090492012400d8167008e05f40bf814b05de337491a80391c4e36640d881a91c52015c0098d5b0a0a072c3dc803505a9011e03780671b320e64704804905be34cc09b804703023374068805d00ee))) (q (q (ReplayFast.packedGroup 5 0x40ee800d19aa358c06c812b00363bcc070400da566053c2c08181039200040ee8c871a9203a47d683fd011a03c469c81290a1e02cc05b82df009a033c19188cd05fa003c83b8797010200345ab897d1baa21ac1809042803b4acc0c0800103ba35ac69e8d8301ee006400e8c871a9220c40748fad07fa390c71c8e5d0072394a00ed2b303ba06040e4814f19aa03640944019a56606040ee804f029e01dc07780ab087e052428691f7017247ac02b4005a566072400081dd029e1da463683fd003220c44ac80a7003a32e46b584e109ae0eb409584e3000a2e3400fc4df1c2d00769598001029e07240ee8c6d0ed20ff42be90bd1ad1002e959800103ba053c005801d02fe05f400c401da566053c0ee80010016059c0b2801d030233a465f80df00c5007695981c9000207740a7876918da064c1fe89590156005416f8f151a7a15f469d400b822e072400081c1001606fa00ccce90afa339a005d2b3039200040ee804f029e002c00980090ed2317463640138316039406e80c10145002e95981c900020774027814f00ee002c0c5818d034610e408f803e80174acc0e481dd009e053c0048c6d007a44b2004c1c9031233a417d858300b2338a000d2b303ba013c0a7801f00020064009817f031201440048ccd16f2339451d8cc5005a016c21a843b00ce03e466f803307ca002c5ea80a50245002e0988041231e08941cc802b19b1002695980190026013c0ee818900a2000400f814f031205fc027801d001629dc016805b00ce0e641cd8d75015a002200ecda51ade04d401680851f12107c06a87a51b323cc40dd8ae32301002e07c800b1839004e959801d0032000400f81dd029e00942b58129002610fc8aa83028027062c0d9838f002500969598024803b4acc000801f03ba007469480f51e2a213416f87a525621e645998d94803b4acc00c84d309b607747e1801d073200ba00ec04f0652054c034801c805f4acc00c856b0252107c000811703ba2f8426c804f1a5e383442687a51e6200bc03d80451c22321c66c8061235e35d40d88d02808b21343d480bd1a0606ec1c78e08805f21343d487fb0f4a1ec40178fc3258e14348fb80691c160f6470c8e110742308403885ef076900669598045003200040ee80471a763c5416f92b10229011e959856b008a134c000801903ba013c0a781df03f200f47c5915501d62f046978335066602fc09380e2808b4acc0228019000207740a791550db901169598019004b007c0ee8d2922aa000200cd2b3003e077400c8da9008a2994012856b03be02ac0214025a566007c0008019008a044c0ee804f14ca36a42a3814f199a) (ReplayFast.packedGroup 4 0x8c72c801906be018a003d2b3001600040ee82df000e33a46b581831e2a34f2003d2b305be0744005800903ba053c0078183003205e42bc8013000e004200ccd691e2a34ea009c89f0031003e0a7800d99ce15e42bd800f19c9002e00480010016067c0ce8195001a0b7c00e819f1fee065473f8012803b4acc0ee8ce91b0638a468b8183010e34f41a681f7027204ec70b80071ca50036959800b032a002400081dd001a33a40188e58801b002c0ca80091cfe4acc0ca819f00020774095885f067e00a470480751de6034a005d2b3001200040ee814f0ed226a46364009a566001400081dd029e00240c38181031236ac6b78d2901ee002c6a2800d14ca00640a3801301b233546d28d49106203a40358d9f1b3600e46d64013a566053c095801280334acc000814f019e33cc009c01b01c10036959800103ba061c0c08b8d1b2a493c26f400ba56600040ee804f022e3c540e081bf05be004c05580e680134acc0ee8ccd03a205ec0c28cc5197e00246618f1505be0b8c1738054801303dc0e8819f033a337469a834d02b21ecc3cd8b3319b2001c672810b05be0552002d2b3000207740a781c900160014004800d19d2330c17d85830292003e8918ce2801b4acc00081dd029e00742c1800d087e00646b1400da566053c2c181810392)) (q (ReplayFast.packedGroup 3 0xe53280028013053c00880010ae6013c006803b0012008404a854b019a041a008c6230001003e779807f001e0d7c05f400f9de6006c01a8002801b0754094800d030e013c0ea8001016a40f4050400d83aa002e2b98000801307540628000800f4acc0ee40018002025c0278ef30186010a002c33f003d0006959800103ba053c00280090016001c6d58ccd0ed231b46a280e924a648040b6800d05be299478a80631a52023c0be924f02d50036959814f00020774636876901d2494c0558da9006e00540b2818c800f4acc0058009000207740a781d1000e003c0068ce8801f4acc00081dd029e05e40c180271de6) (q (ReplayFast.packedGroup 1 0x2c0018011029e00ec0298004800700040048003009e053c2b9801700220034089850d19aa0174636400d82560c042b982df002200ec0a7805302bd) (ReplayFast.packedGroup 0 0x400d800e8003001c00d800100ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29573 : (runProg 6 (evenMask 217) (s29573,get4 s29573 0) p29573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  intro h15 h30 h32 h42 h64 h78 h79 h87 h96 h106 h107 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u114 114),(R (R (R Z5379 u42 42) u106 106) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1864 68),Z6318,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2684,(R Z7684 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1118,(R (R Z5546 u42 42) u106 106),Z1118,Z1118⟩,⟨Z2029,Z6622,Z2029,Z2029⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z424 65),(R (R Z4516 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R (R (R Z5774 u42 42) u106 106) u114 114),Z1341,Z1341⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z6981 u64 64),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z687 78),(R Z5085 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6042,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2461,(R Z7394 u64 64),Z2461,Z2461⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z961 87),(R Z5415 u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1925,Z6382,Z1925,Z1925⟩,⟨(R u53 Z2729 53),(R Z7786 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4152 u42 42) u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1167 87),(R (R Z5664 u42 42) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2062,(R Z6671 u64 64),Z2062,Z2062⟩,Z2897⟩,⟨⟨(R u107 (R u79 Z526 79) 107),(R (R Z4574 u42 42) u106 106),(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1388,Z5821,Z1388,Z1388⟩,⟨Z2344,(R Z7067 u64 64),Z2344,Z2344⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z738 79),Z5133,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u1 Z1663 1),Z6102,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2490,Z7476,Z2490,Z2490⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5465 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,Z6460,Z1966,Z1966⟩,⟨(R u117 Z2750 117),(R Z7829 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z322 79),Z4300,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u87 Z1218 87),(R (R Z5710 u42 42) u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2082,Z6752,Z2082,Z2082⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z566 4),Z4636,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5861 u114 114) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u78 Z2390 78),Z7190,(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u79 Z754 79),(R Z5179 u114 114),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,(R Z6168 u64 64),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7566 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5500 u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1998,Z6522,Z1998,Z1998⟩,(R u117 Z2783 117)⟩,⟨⟨(R u68 Z366 68),(R (R Z4384 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u30 Z1299 30),(R Z5750 u124 124),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u107 Z2224 107),(R Z6868 u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4692 u114 114),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5982,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u107 (R u79 Z2434 79) 107),Z7280,(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u1 Z817 1),Z5338,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1828 4),Z6238,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,Z7654,Z2661,Z2661⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3680,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,(R Z5394 u124 124),Z932,Z932⟩,⟨(R u53 Z1879 53),Z6334,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2698,(R Z7704 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z187 1),Z3885,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1125,(R (R Z5550 u42 42) u106 106),Z1125,Z1125⟩,⟨Z2033,Z6638,Z2033,Z2033⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4548,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1358,(R (R (R Z5778 u42 42) u106 106) u114 114),Z1358,Z1358⟩,⟨(R u107 Z2273 107),(R Z7015 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u78 Z696 78),Z5090,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6058,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2469,Z7425,Z2469,Z2469⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R Z5421 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1938,(R Z6398 u64 64),Z1938,Z1938⟩,⟨(R u117 Z2737 117),(R Z7795 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4175,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1176 87),(R (R Z5668 u42 42) u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2067,Z6682,Z2067,Z2067⟩,Z2903⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,Z5837,Z1392,Z1392⟩,⟨Z2348,(R Z7081 u64 64),Z2348,Z2348⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z742 79),Z5143,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1692 65),Z6118,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2494,(R Z7485 u64 64),Z2494,Z2494⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3787,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5469 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,Z6474,Z1972,Z1972⟩,⟨(R u53 Z2754 53),Z7838,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4316,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R (R Z5715 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6784,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z581 68),(R Z4650 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,(R Z5866 u124 124),Z1447,Z1447⟩,⟨Z2403,(R Z7226 u64 64),Z2403,Z2403⟩,Z3258⟩,⟨⟨Z758,Z5192,Z758,Z758⟩,⟨(R Z1789 u43 43),Z6182,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7604 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3859,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1076,(R Z5526 u114 114),Z1076,Z1076⟩,⟨Z2008,Z6574,Z2008,Z2008⟩,Z2806⟩,⟨⟨(R u68 Z373 68),Z4408,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1312,(R (R (R Z5762 u42 42) u106 106) u114 114),Z1312,Z1312⟩,⟨(R u107 Z2233 107),(R Z6882 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z631 78),Z4720,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u30 Z1509 30),Z6002,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u107 Z2439 107),(R Z7289 u64 64),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3321⟩,⟨⟨(R u65 Z843 65),Z5356,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),Z6266,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,Z7658,Z2666,Z2666⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u23 23),(R Z5403 u114 114),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u117 Z1905 117),(R Z6348 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2715 u114 114),(R Z7722 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3954,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1156 87),Z5570,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2046,Z6654,Z2046,Z2046⟩,(R Z2881 u64 64)⟩,⟨⟨(R u78 Z472 78),(R (R Z4564 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1367,(R (R Z5782 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2299,(R Z7030 u64 64),Z2299,Z2299⟩,Z3072⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5104,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u32 Z1611 32),Z6078,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2478 u64 64),Z7435,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3754,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z5429,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1948,Z6418,Z1948,Z1948⟩,⟨(R u117 Z2741 117),(R Z7802 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4188,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1180 87),(R Z5687 u114 114),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2072,(R Z6698 u64 64),Z2072,Z2072⟩,Z2907⟩,⟨⟨(R u4 Z551 4),(R (R Z4585 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,Z5843,Z1398,Z1398⟩,⟨Z2362,Z7141,Z2362,Z2362⟩,(R Z3206 u94 94)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5151 u42 42) u106 106) u114 114),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1724,Z6138,Z1724,Z1724⟩,⟨Z2498,Z7503,Z2498,Z2498⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3806,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),Z5481,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1976,(R Z6490 u64 64),Z1976,Z1976⟩,⟨(R u53 Z2758 53),(R Z7845 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4346 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),Z5730,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z6805 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z590 68),Z4672,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u30 Z1455 30),Z5871,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2423 u15 15) u43 43),Z7233,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,Z3263⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5320,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u107 Z1802 107),Z6206,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2582,(R Z7622 u64 64),Z2582,Z2582⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3866,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u30 Z1087 30),Z5534,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2013,Z6590,Z2013,Z2013⟩,(R u53 Z2817 53)⟩,⟨⟨Z384,Z4472,Z384,Z384⟩,⟨Z1330,(R (R Z5766 u42 42) u106 106),Z1330,Z1330⟩,⟨(R u107 Z2237 107),(R Z6931 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u79 Z638 79),Z5073,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u30 (R Z1525 u14 14) 30),Z6014,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨(R u107 Z2444 107),(R Z7342 u64 64),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3337⟩,⟨⟨Z877,Z5368,Z877,Z877⟩,⟨(R u68 Z1851 68),Z6278,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2671,(R Z7672 u64 64),Z2671,Z2671⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z5408,Z952,Z952⟩,⟨(R u117 Z1913 117),Z6366,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2721 53),(R Z7732 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4136,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1161 87),(R Z5584 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2056,Z6664,Z2056,Z2056⟩,Z2892⟩,⟨⟨(R Z514 u15 15),(R (R Z4569 u42 42) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1373,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1373,Z1373⟩,⟨Z2320,(R Z7036 u64 64),Z2320,Z2320⟩,(R Z3078 u64 64)⟩,⟨⟨(R u79 Z734 79),(R Z5112 u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6090,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2485,(R Z7460 u64 64),Z2485,Z2485⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3759,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z5457,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,Z6442,Z1959,Z1959⟩,⟨(R u117 Z2745 117),(R Z7816 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u87 Z310 87),(R (R Z4276 u42 42) u106 106),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u32 Z1197 32),Z5698,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2078,(R Z6708 u64 64),Z2078,Z2078⟩,Z2911⟩,⟨⟨(R u4 Z560 4),Z4624,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1422,(R Z5856 u114 114),Z1422,Z1422⟩,⟨(R u78 Z2383 78),(R Z7166 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3211⟩,⟨⟨(R u79 Z750 79),(R (R Z5155 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1760 u106 106),Z6154,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2503,(R Z7556 u64 64),Z2503,Z2503⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3828,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),Z5493,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z6506,Z1984,Z1984⟩,⟨(R u53 Z2762 53),(R Z7850 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4380,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1277 121),Z5743,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2220 107),(R Z6838 u64 64),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4683 u114 114) u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1497 u94 94),Z5966,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2429,Z7261,Z2429,Z2429⟩,Z3304⟩,⟨⟨(R u79 Z793 79),Z5329,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1818,Z6218,Z1818,Z1818⟩,⟨Z2634,Z7634,Z2634,Z2634⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3875,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1103,Z5541,Z1103,Z1103⟩,⟨Z2025,Z6606,Z2025,Z2025⟩,(R u117 Z2834 117)⟩,⟨⟨(R u1 Z398 1),Z4496,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1337 u94 94),(R (R Z5770 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6958 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z680 78),(R (R Z5078 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1560 32),(R Z6028 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2455,(R Z7376 u64 64),Z2455,Z2455⟩,Z3353⟩,⟨⟨Z888,(R (R Z5375 u42 42) u106 106),Z888,Z888⟩,⟨(R u68 Z1859 68),Z6298,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,Z7680,Z2677,Z2677⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z914 u114 114),(R (R Z5380 u42 42) u106 106),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1865,Z6322,Z1865,Z1865⟩,⟨Z2689,(R Z7686 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1121,(R (R Z5547 u42 42) u106 106),Z1121,Z1121⟩,⟨Z2030,(R Z6626 u64 64),Z2030,Z2030⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨Z436,Z4524,Z436,Z436⟩,⟨Z1346,(R (R (R Z5775 u42 42) u106 106) u114 114),Z1346,Z1346⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z6991 u64 64),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z689 78),Z5086,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z6046,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2463,(R Z7396 u64 64),Z2463,Z2463⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,(R Z5416 u124 124),Z967,Z967⟩,⟨Z1926,Z6386,Z1926,Z1926⟩,⟨(R u53 Z2731 53),(R Z7790 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4160,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u87 Z1169 87),(R (R Z5665 u42 42) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2064,(R Z6672 u64 64),Z2064,Z2064⟩,Z2899⟩,⟨⟨(R u107 Z529 107),(R (R Z4576 u42 42) u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1389,(R Z5823 u114 114),Z1389,Z1389⟩,⟨Z2345,Z7070,Z2345,Z2345⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u79 Z739 79),(R Z5135 u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u1 Z1668 1),Z6106,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2491,(R Z7478 u64 64),Z2491,Z2491⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5466 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,Z6462,Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z7831 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u87 Z323 87),Z4308,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1221,(R (R Z5712 u42 42) u106 106),Z1221,Z1221⟩,⟨Z2083,(R Z6763 u64 64),Z2083,Z2083⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z574 68),(R Z4640 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1444 u124 124),(R Z5862 u114 114),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u78 Z2394 78),Z7197,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z755 79),(R (R Z5180 u114 114) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1771,Z6170,Z1771,Z1771⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7573,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5506 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2001,Z6526,Z2001,Z2001⟩,(R u117 Z2787 117)⟩,⟨⟨(R u68 Z367 68),Z4392,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u30 Z1300 30),(R Z5751 u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u107 Z2225 107),(R Z6873 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4700 u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5986,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u79 Z2436 79),(R Z7282 u64 64),(R u79 Z2436 79),(R u79 Z2436 79)⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u1 Z819 1),Z5339,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1831 4),Z6246,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,Z7655,Z2662,Z2662⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u23 23),Z5395,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u53 Z1885 53),Z6338,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2699,(R Z7711 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z202 65),Z3886,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1126 u94 94),Z5559,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2038,Z6642,Z2038,Z2038⟩,Z2859⟩,⟨⟨(R Z464 u42 42),Z4552,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1363,(R (R Z5779 u42 42) u106 106),Z1363,Z1363⟩,⟨(R u107 Z2275 107),(R Z7021 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5092 u42 42) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z6066,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2472,Z7428,Z2472,Z2472⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z5423,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,Z6402,Z1939,Z1939⟩,⟨(R u117 Z2738 117),(R Z7796 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4180 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1177 87),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2068,(R Z6686 u64 64),Z2068,Z2068⟩,Z2904⟩,⟨⟨(R u107 (R u79 Z538 79) 107),(R (R Z4582 u42 42) u106 106),(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1393,(R Z5838 u114 114),Z1393,Z1393⟩,⟨Z2350,Z7115,Z2350,Z2350⟩,Z3158⟩,⟨⟨(R u79 Z743 79),Z5144,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1694 65),Z6122,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,(R Z7487 u64 64),Z2495,Z2495⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3789,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5470 u42 42) u106 106) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z6478,Z1973,Z1973⟩,⟨(R u53 Z2755 53),(R Z7839 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4328,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R (R Z5716 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6787,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z586 68),(R Z4652 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u30 Z1449 30),(R Z5867 u124 124),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2404,Z7230,Z2404,Z2404⟩,Z3259⟩,⟨⟨(R u32 Z777 32),Z5316,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1790 u43 43),Z6186,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7615,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3860,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1077,Z5528,Z1077,Z1077⟩,⟨Z2010,Z6578,Z2010,Z2010⟩,(R u53 Z2807 53)⟩,⟨⟨(R u68 Z377 68),(R Z4412 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1316,(R (R Z5763 u42 42) u106 106),Z1316,Z1316⟩,⟨(R u107 Z2234 107),(R Z6900 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u78 Z633 78),(R Z4724 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6006,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z7291 u64 64),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,Z3323⟩,⟨⟨(R u65 Z851 65),Z5361,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1837 4),Z6270,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,(R Z7659 u64 64),Z2667,Z2667⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z943 u23 23),(R Z5404 u114 114),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u117 Z1907 117),Z6350,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7726 u64 64),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3963 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1157 87),(R Z5573 u114 114),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2052,Z6658,Z2052,Z2052⟩,(R Z2883 u64 64)⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4565 u42 42) u106 106) u114 114),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1368,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1368,Z1368⟩,⟨Z2316,Z7031,Z2316,Z2316⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5105 u42 42) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u32 Z1612 32),Z6080,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2481,Z7440,Z2481,Z2481⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5444 u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1949,Z6422,Z1949,Z1949⟩,⟨(R u117 Z2742 117),(R Z7807 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4256,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u87 Z1181 87),(R Z5693 u114 114),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2073,(R Z6700 u64 64),Z2073,Z2073⟩,Z2908⟩,⟨⟨(R u4 Z554 4),(R (R Z4586 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1401 32),(R Z5853 u114 114),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z7144 u64 64),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u79 Z747 79),(R (R Z5152 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1734 u42 42),Z6142,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2499,(R Z7511 u64 64),Z2499,Z2499⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3823,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1033 53),(R Z5485 u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1977,(R Z6492 u64 64),Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R Z7847 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4350,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),Z5736,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2216 107),Z6820,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z592 68),(R Z4674 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,Z5954,Z1473,Z1473⟩,⟨(R (R Z2424 u15 15) u43 43),Z7235,(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,Z3292⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5321 u114 114),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u107 Z1805 107),Z6210,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2585,Z7625,Z2585,Z2585⟩,Z3521⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3868,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,(R Z5536 u114 114),Z1088,Z1088⟩,⟨Z2016,Z6594,Z2016,Z2016⟩,(R u53 Z2818 53)⟩,⟨⟨Z387,(R (R Z4476 u42 42) u106 106),Z387,Z387⟩,⟨Z1334,(R (R Z5767 u42 42) u106 106),Z1334,Z1334⟩,⟨(R u107 Z2238 107),Z6943,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u79 Z640 79),Z5074,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1553,Z6018,Z1553,Z1553⟩,⟨(R u107 (R u79 Z2445 79) 107),Z7350,(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,Z3341⟩,⟨⟨Z882,(R Z5370 u124 124),Z882,Z882⟩,⟨(R u68 Z1853 68),Z6286,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2673,Z7674,Z2673,Z2673⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z954 87),(R Z5409 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u117 Z1914 117),Z6370,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),(R Z7775 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4148,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1162 87),Z5586,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2058,Z6666,Z2058,Z2058⟩,Z2893⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R (R Z4570 u42 42) u106 106),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1374,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1374,Z1374⟩,⟨Z2321,Z7038,Z2321,Z2321⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z735 79),Z5113,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6094,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2486,(R Z7467 u64 64),Z2486,Z2486⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z5461 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,(R Z6446 u64 64),Z1961,Z1961⟩,⟨(R u117 Z2747 117),(R Z7822 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4284,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1211 87),(R Z5699 u124 124),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2079,(R Z6710 u64 64),Z2079,Z2079⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z561 4),(R Z4626 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1423,(R Z5858 u114 114),Z1423,Z1423⟩,⟨(R u78 Z2384 78),(R Z7169 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3231⟩,⟨⟨(R u79 Z751 79),(R (R Z5156 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6158,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2504,(R Z7560 u64 64),Z2504,Z2504⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3829,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R Z5494 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1985,Z6510,Z1985,Z1985⟩,⟨(R u53 Z2763 53),(R Z7851 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4381 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),Z5745,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2221 107),Z6852,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4684 u114 114) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1498 u94 94),Z5970,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u79 Z2431 79),(R Z7264 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u78 Z797 78),(R (R Z5330 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1822 4),Z6226,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z7639,Z2635,Z2635⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3876,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R (R Z5543 u42 42) u106 106),Z1105,Z1105⟩,⟨Z2026,Z6610,Z2026,Z2026⟩,(R u117 Z2835 117)⟩,⟨⟨(R u1 Z404 1),(R Z4504 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1338,(R (R (R Z5771 u42 42) u106 106) u124 124),Z1338,Z1338⟩,⟨Z2242,Z6968,Z2242,Z2242⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z682 78),Z5080,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1566,Z6030,Z1566,Z1566⟩,⟨Z2456,(R Z7382 u64 64),Z2456,Z2456⟩,Z3355⟩,⟨⟨Z895,(R (R (R Z5376 u42 42) u106 106) u114 114),Z895,Z895⟩,⟨(R u68 Z1860 68),Z6302,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2679,(R Z7681 u64 64),Z2679,Z2679⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z915 u114 114),(R (R Z5381 u42 42) u106 106),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1871,Z6326,Z1871,Z1871⟩,⟨Z2690,(R Z7687 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z180 1),Z3883,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z5548 u42 42) u106 106) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2031,Z6630,Z2031,Z2031⟩,(R u117 Z2846 117)⟩,⟨⟨Z440,Z4528,Z440,Z440⟩,⟨Z1347,(R (R (R (R Z5776 u42 42) u106 106) u114 114) u124 124),Z1347,Z1347⟩,⟨(R Z2267 u43 43),Z7005,(R Z2267 u43 43),(R Z2267 u43 43)⟩,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R u78 Z691 78),Z5087,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u87 Z1597 87),Z6050,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2465,(R Z7397 u64 64),Z2465,Z2465⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z5417,Z970,Z970⟩,⟨Z1935,Z6390,Z1935,Z1935⟩,⟨(R u53 Z2735 53),Z7791,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4164,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1172 87),(R (R (R Z5666 u42 42) u106 106) u114 114),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2065,Z6674,Z2065,Z2065⟩,Z2901⟩,⟨⟨(R u79 Z531 79),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1390,(R Z5835 u124 124),Z1390,Z1390⟩,⟨Z2346,Z7077,Z2346,Z2346⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z740 79),Z5136,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1680,Z6110,Z1680,Z1680⟩,⟨Z2492,(R Z7482 u64 64),Z2492,Z2492⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3784,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5467 u42 42) u106 106) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,Z6466,Z1970,Z1970⟩,⟨(R u117 Z2752 117),(R Z7832 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z4310,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1224,(R (R Z5713 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u57 Z2100 57),(R Z6778 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z577 68),Z4644,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5864,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2395 u106 106),(R Z7201 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3237⟩,⟨⟨(R u79 Z756 79),Z5183,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1787 u43 43),Z6174,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z5507 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2005,(R Z6530 u64 64),Z2005,Z2005⟩,(R u117 Z2788 117)⟩,⟨⟨(R u68 Z371 68),Z4396,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,Z5752,Z1302,Z1302⟩,⟨(R u107 Z2228 107),(R Z6877 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4704,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u30 Z1505 30),Z5994,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u79 Z2437 79),(R Z7286 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3318⟩,⟨⟨(R u1 Z823 1),(R (R Z5353 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1833 4),Z6250,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,Z7656,Z2663,Z2663⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3686,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u23 23),Z5396,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u117 Z1900 117),Z6342,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7717 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3934 u42 42) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1127 u94 94),Z5564,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,Z6646,Z2044,Z2044⟩,Z2878⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4560 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1364,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1364,Z1364⟩,⟨(R (R Z2294 u106 106) u124 124),Z7024,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5098,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6070,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R Z2475 u64 64),Z7430,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3749,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z5425 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,Z6406,Z1942,Z1942⟩,⟨(R u117 Z2739 117),Z7797,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z277,Z4184,Z277,Z277⟩,⟨(R u87 Z1178 87),(R (R Z5670 u42 42) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2070,Z6690,Z2070,Z2070⟩,Z2905⟩,⟨⟨Z546,(R (R Z4583 u42 42) u106 106),Z546,Z546⟩,⟨Z1394,(R Z5839 u114 114),Z1394,Z1394⟩,⟨Z2351,(R Z7117 u64 64),Z2351,Z2351⟩,(R Z3179 u64 64)⟩,⟨⟨(R u79 Z744 79),(R (R Z5149 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1706,Z6126,Z1706,Z1706⟩,⟨Z2496,(R Z7488 u64 64),Z2496,Z2496⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5471 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,Z6482,Z1974,Z1974⟩,⟨(R u53 Z2756 53),(R Z7841 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4330 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1265 121),Z5727,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6792 u64 64),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z587 68),Z4656,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1450 30),Z5868,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2409,Z7231,Z2409,Z2409⟩,Z3260⟩,⟨⟨(R u32 Z778 32),(R (R Z5317 u42 42) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u107 Z1796 107),Z6190,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2576,(R Z7617 u64 64),Z2576,Z2576⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3861,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u30 Z1081 30),Z5530,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2011,Z6580,Z2011,Z2011⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z378 68),Z4416,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1317,(R (R Z5764 u42 42) u106 106),Z1317,Z1317⟩,⟨(R u107 Z2235 107),Z6914,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z635 78),Z4730,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6008,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u79 Z2442 79),(R Z7292 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3325⟩,⟨⟨Z859,(R (R Z5363 u42 42) u106 106),Z859,Z859⟩,⟨(R u4 Z1838 4),Z6272,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,(R Z7666 u64 64),Z2668,Z2668⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z948 87),(R (R Z5405 u114 114) u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u117 Z1909 117),Z6354,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2717 u124 124),(R Z7729 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z225,Z4128,Z225,Z225⟩,⟨(R u87 Z1158 87),(R (R Z5574 u114 114) u124 124),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2053,Z6660,Z2053,Z2053⟩,(R Z2885 u64 64)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4566 u42 42) u106 106) u114 114),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1369,(R (R Z5784 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2318,(R Z7033 u64 64),Z2318,Z2318⟩,(R Z3074 u64 64)⟩,⟨⟨(R u79 Z732 79),Z5108,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1614 32),Z6082,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2482,(R Z7443 u64 64),Z2482,Z2482⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3757,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5454 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1952,Z6426,Z1952,Z1952⟩,⟨(R u117 Z2743 117),(R Z7811 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z4274 u42 42) u106 106),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1182,(R Z5694 u114 114),Z1182,Z1182⟩,⟨Z2076,Z6702,Z2076,Z2076⟩,Z2909⟩,⟨⟨(R u4 Z555 4),(R (R Z4587 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1407 32),(R (R Z5854 u114 114) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2376,(R Z7157 u64 64),Z2376,Z2376⟩,(R Z3208 u94 94)⟩,⟨⟨(R u79 Z748 79),(R (R Z5153 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1735,Z6146,Z1735,Z1735⟩,⟨Z2500,(R Z7538 u64 64),Z2500,Z2500⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3826,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1044 u23 23),Z5486,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1981,Z6498,Z1981,Z1981⟩,⟨(R u53 Z2760 53),(R Z7848 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4352,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1274 121),(R Z5739 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2217 107),Z6823,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u121 Z2937 121)⟩,⟨⟨Z599,(R Z4676 u114 114),Z599,Z599⟩,⟨(R Z1495 u94 94),Z5958,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2425 u15 15),(R Z7237 u64 64),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3293⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5325,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u107 Z1808 107),Z6212,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2613,(R Z7626 u64 64),Z2613,Z2613⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3873,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u30 Z1090 30),Z5538,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2021,(R Z6598 u64 64),Z2021,Z2021⟩,(R u53 Z2820 53)⟩,⟨⟨(R u1 Z389 1),Z4484,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1335 u94 94),(R (R (R Z5768 u42 42) u106 106) u114 114),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6945 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u79 Z641 79),Z5076,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1554 32),Z6022,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u107 (R u79 Z2446 79) 107),(R Z7352 u64 64),(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,Z3351⟩,⟨⟨Z885,Z5371,Z885,Z885⟩,⟨(R u68 Z1854 68),(R Z6292 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,Z7675,Z2674,Z2674⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z956 87),Z5411,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1917 117),Z6374,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z7778,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z251,(R (R Z4149 u42 42) u106 106),Z251,Z251⟩,⟨(R u87 Z1163 87),(R (R Z5653 u42 42) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2059,(R Z6669 u64 64),Z2059,Z2059⟩,Z2895⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R (R Z4571 u42 42) u106 106),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1375,(R (R Z5788 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2325,Z7048,Z2325,Z2325⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z736 79),Z5114,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1623 32),(R Z6098 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2488,Z7471,Z2488,Z2488⟩,Z3417⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u68 Z1002 68),Z5462,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,Z6450,Z1963,Z1963⟩,⟨(R u117 Z2748 117),(R Z7826 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z316 79),Z4288,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u87 Z1212 87),Z5703,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2080,(R Z6730 u64 64),Z2080,Z2080⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z563 4),(R Z4628 u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1441 u96 96),(R Z5859 u114 114),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2388,(R Z7171 u64 64),Z2388,Z2388⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z752 79),Z5170,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1763 u106 106) u114 114),Z6162,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2505,Z7561,Z2505,Z2505⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3830,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R Z5497 u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1986,Z6514,Z1986,Z1986⟩,⟨(R u117 Z2781 117),(R Z7852 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4382 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),Z5746,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2222 107),(R Z6855 u64 64),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4688 u114 114),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1499,Z5974,Z1499,Z1499⟩,⟨(R u107 Z2432 107),Z7275,(R u107 Z2432 107),(R u107 Z2432 107)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u78 Z799 78),Z5333,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1825 4),(R Z6232 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,(R Z7642 u64 64),Z2649,Z2649⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3877,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,(R (R Z5544 u42 42) u106 106),Z1108,Z1108⟩,⟨Z2027,Z6614,Z2027,Z2027⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R u65 Z415 65),Z4508,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),(R (R Z5772 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2259,(R Z6970 u64 64),Z2259,Z2259⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z683 78),Z5081,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u87 Z1590 87),Z6034,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2458,(R Z7387 u64 64),Z2458,Z2458⟩,Z3357⟩,⟨⟨Z901,(R (R Z5377 u42 42) u106 106),Z901,Z901⟩,⟨(R u68 Z1862 68),Z6306,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2680,Z7682,Z2680,Z2680⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,Z5390,Z917,Z917⟩,⟨(R u53 Z1874 53),Z6330,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2692,Z7701,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z186 1),Z3884,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1124 u94 94),(R (R Z5549 u42 42) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2032,Z6634,Z2032,Z2032⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R Z461 u14 14),Z4536,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1349,(R (R (R Z5777 u42 42) u106 106) u114 114),Z1349,Z1349⟩,⟨(R Z2268 u42 42),(R Z7008 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z693 78),Z5088,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u79 Z1598 79),Z6054,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2467,Z7423,Z2467,Z2467⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z5420,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,Z6394,Z1937,Z1937⟩,⟨(R u53 Z2736 53),(R Z7793 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4172,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1175 87),(R (R Z5667 u42 42) u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2066,Z6678,Z2066,Z2066⟩,Z2902⟩,⟨⟨(R u107 (R u79 Z532 79) 107),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1391,(R Z5836 u124 124),Z1391,Z1391⟩,⟨Z2347,Z7079,Z2347,Z2347⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z741 79),(R Z5142 u114 114),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1689 65),Z6114,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z7483,Z2493,Z2493⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3786,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5468 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,Z6470,Z1971,Z1971⟩,⟨Z2753,(R Z7836 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z334,Z4312,Z334,Z334⟩,⟨(R Z1234 u96 96),(R (R (R Z5714 u42 42) u106 106) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2102 57),Z6781,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z580 68),Z4648,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5865,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2401,(R Z7214 u64 64),Z2401,Z2401⟩,Z3247⟩,⟨⟨(R u79 Z757 79),(R Z5190 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1788,Z6178,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7587 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3858,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R Z5522 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2007,Z6570,Z2007,Z2007⟩,(R u117 Z2789 117)⟩,⟨⟨(R u68 Z372 68),(R Z4400 u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1305 30),(R (R Z5761 u42 42) u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2230 107),(R Z6880 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2946⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4708,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u30 Z1507 30),Z5998,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u107 Z2438 107),Z7287,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3319⟩,⟨⟨(R u65 Z840 65),Z5355,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),Z6262,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z7657,Z2665,Z2665⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,Z5401,Z941,Z941⟩,⟨(R u117 Z1903 117),(R Z6346 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2714 u114 114) u124 124),Z7720,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3950 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1128 u94 94),Z5565,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2045,(R Z6650 u64 64),Z2045,Z2045⟩,(R Z2880 u64 64)⟩,⟨⟨(R u78 Z467 78),(R (R Z4563 u42 42) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1365,(R (R Z5781 u42 42) u106 106),Z1365,Z1365⟩,⟨Z2295,(R Z7026 u64 64),Z2295,Z2295⟩,Z3060⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5103,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6074,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R Z2477 u64 64),(R Z7433 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3753,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z5428 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1945,Z6414,Z1945,Z1945⟩,⟨(R u117 Z2740 117),Z7801,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z281,Z4186,Z281,Z281⟩,⟨(R u87 Z1179 87),(R (R Z5671 u42 42) u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2071,Z6694,Z2071,Z2071⟩,Z2906⟩,⟨⟨(R u4 Z548 4),(R (R Z4584 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1395 32),(R (R Z5840 u114 114) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2356,(R Z7127 u64 64),Z2356,Z2356⟩,Z3205⟩,⟨⟨(R u79 Z745 79),(R (R Z5150 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨Z2497,(R Z7500 u64 64),Z2497,Z2497⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3803,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1023,(R (R Z5472 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1975,Z6486,Z1975,Z1975⟩,⟨(R u53 Z2757 53),(R Z7842 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4332 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R Z5729 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z6797,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z589 68),Z4668,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u30 Z1453 30),(R Z5869 u124 124),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2415,Z7232,Z2415,Z2415⟩,Z3261⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5319,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u107 Z1799 107),Z6202,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2581,Z7620,Z2581,Z2581⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3862,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1082,(R (R Z5532 u42 42) u106 106),Z1082,Z1082⟩,⟨Z2012,Z6586,Z2012,Z2012⟩,(R u53 Z2809 53)⟩,⟨⟨(R u68 Z379 68),Z4420,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1328,Z1328⟩,⟨(R u107 Z2236 107),(R Z6916 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u79 Z637 79),Z4732,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z6010,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u79 Z2443 79),(R Z7306 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3331⟩,⟨⟨Z864,(R Z5367 u114 114),Z864,Z864⟩,⟨(R u68 Z1848 68),Z6274,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2670,Z7670,Z2670,Z2670⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z950 87),(R Z5407 u114 114),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u117 Z1911 117),Z6358,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z7731 u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨Z228,Z4132,Z228,Z228⟩,⟨(R u87 Z1160 87),(R Z5576 u114 114),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2055,Z6662,Z2055,Z2055⟩,Z2890⟩,⟨⟨Z493,(R (R (R Z4568 u42 42) u106 106) u114 114),Z493,Z493⟩,⟨Z1372,(R (R Z5785 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2319,(R Z7035 u64 64),Z2319,Z2319⟩,(R Z3075 u64 64)⟩,⟨⟨(R u79 Z733 79),Z5111,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6086,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2483,Z7457,Z2483,Z2483⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z5456,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,Z6434,Z1954,Z1954⟩,⟨(R u117 Z2744 117),(R Z7814 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R (R Z4275 u42 42) u106 106),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u32 Z1196 32),(R (R Z5695 u114 114) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2077,(R Z6706 u64 64),Z2077,Z2077⟩,Z2910⟩,⟨⟨(R u4 Z557 4),(R (R Z4588 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1418,(R Z5855 u114 114),Z1418,Z1418⟩,⟨(R u78 Z2378 78),(R Z7162 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1736 u42 42),Z6150,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2502,(R Z7551 u64 64),Z2502,Z2502⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3827,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5487,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1982,Z6502,Z1982,Z1982⟩,⟨(R u53 Z2761 53),Z7849,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4364,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),(R Z5741 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2219 107),(R Z6828 u64 64),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u121 Z2938 121)⟩,⟨⟨Z619,(R Z4680 u114 114),Z619,Z619⟩,⟨(R Z1496 u94 94),Z5962,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u107 Z2428 107),(R Z7247 u64 64),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3298⟩,⟨⟨(R u79 Z791 79),Z5326,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1814,Z6214,Z1814,Z1814⟩,⟨Z2623,Z7627,Z2623,Z2623⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3874,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u30 Z1093 30),Z5540,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2024,Z6602,Z2024,Z2024⟩,(R u117 Z2833 117)⟩,⟨⟨(R u1 Z392 1),Z4488,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1336 u94 94),(R (R Z5769 u42 42) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2240 107),Z6948,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2999⟩,⟨⟨(R u78 Z679 78),Z5077,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1557 32),(R Z6026 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2454,(R Z7369 u64 64),Z2454,Z2454⟩,Z3352⟩,⟨⟨Z887,(R (R Z5374 u42 42) u106 106),Z887,Z887⟩,⟨(R u68 Z1857 68),Z6294,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,(R Z7677 u64 64),Z2675,Z2675⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R Z5412 u124 124),Z958,Z958⟩,⟨Z1924,Z6378,Z1924,Z1924⟩,⟨(R u53 Z2728 53),(R Z7781 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4150 u42 42) u106 106),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1164 87),Z5655,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2061,(R Z6670 u64 64),Z2061,Z2061⟩,Z2896⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R Z4572 u42 42) u106 106),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1381,(R Z5817 u114 114),Z1381,Z1381⟩,⟨Z2342,(R Z7052 u64 64),Z2342,Z2342⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z737 79),(R (R Z5128 u42 42) u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1659,(R Z6100 u64 64),Z1659,Z1659⟩,⟨Z2489,(R Z7473 u64 64),Z2489,Z2489⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3776,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z5463,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1965,Z6458,Z1965,Z1965⟩,⟨(R u117 Z2749 117),Z7827,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4296,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1215 87),(R (R Z5709 u42 42) u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2081,(R Z6747 u64 64),Z2081,Z2081⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z564 4),Z4632,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5860 u114 114) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u78 Z2389 78),(R Z7187 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z753 79),Z5176,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z6166 u64 64),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2506,(R Z7563 u64 64),Z2506,Z2506⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5499,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1995,Z6518,Z1995,Z1995⟩,(R u117 Z2782 117)⟩,⟨⟨(R u68 Z365 68),(R (R Z4383 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,Z5748,Z1288,Z1288⟩,⟨(R u107 Z2223 107),(R Z6862 u64 64),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4690 u114 114),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5978,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u107 Z2433 107),(R Z7277 u64 64),(R u107 Z2433 107),(R u107 Z2433 107)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5334 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),Z6234,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,Z7653,Z2660,Z2660⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,(R (R (R Z5545 u42 42) u106 106) u114 114),Z1114,Z1114⟩,⟨Z2028,Z6618,Z2028,Z2028⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z418 65),Z4512,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u94 94),(R (R Z5773 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2261,Z6979,Z2261,Z2261⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z685 78),Z5084,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u79 Z1591 79),Z6038,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2459,(R Z7391 u64 64),Z2459,Z2459⟩,Z3359⟩,⟨⟨Z911,(R (R Z5378 u42 42) u106 106),Z911,Z911⟩,⟨(R u68 Z1863 68),Z6314,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2681,Z7683,Z2681,Z2681⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29573 ok29573)
