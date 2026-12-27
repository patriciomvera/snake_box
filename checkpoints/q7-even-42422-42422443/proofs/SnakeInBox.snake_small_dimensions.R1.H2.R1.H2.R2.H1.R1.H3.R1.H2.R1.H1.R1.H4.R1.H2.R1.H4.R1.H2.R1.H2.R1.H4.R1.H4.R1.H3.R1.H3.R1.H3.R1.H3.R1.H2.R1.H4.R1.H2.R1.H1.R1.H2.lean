import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s30731 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3473751) (lf 846777891189915704) (lf 286731)) (node (lf 1417387) (lf 1026932871938015284) (lf 1417387) (lf 1417387)) (node (lf 44535388872717) (lf 1022421578413490188) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 7010483402019495477262) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 1135001673023848492) (lf 13624270987) (lf 13624270987)) (node (lf 1450153) (lf 8412724203990356328502) (lf 1450153) (lf 1450153)) (node (lf 1008921229322191048) (lf 124805307924512) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111830139851395718072385586) (lf 720658409925640214) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 1144027563976278094) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399648923) (lf 112157702914124) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043081) (lf 1022435875822960708) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121530463204868280) (lf 8560081968405024210970) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10551960982613844508694) (lf 1026915279751774252) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 55531042086981) (lf 1135032458745249876) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 8191093036038052151308) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178789) (lf 8191237162221244547104) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3539301) (lf 8191237177614407335996) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 138546787287092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 936861435992506508) (lf 1022420479036063758) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 109412288176133264657432618) (lf 8191147080333092323342) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891648401540) (lf 139646903238708) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4094074917) (lf 9372080996614564446262) (lf 4094074917) (lf 4094074917)) (node (lf 6241853525) (lf 846767996055027750) (lf 6241853525) (lf 6241853525)) (node (lf 8389566549) (lf 828744800982728726) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 139647037456468) (lf 14563877015) (lf 14563877015)) (node (lf 8389107765) (lf 9371972922318135263308) (lf 8389107765) (lf 8389107765)) (node (lf 122059885199514) (lf 127558583386204) (lf 122059885199514) (lf 122059885199514)) (node (lf 140203773386943) (lf 882790195534528538) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013854883) (lf 8265060173910305767468) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8486529212276024311894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 7674692288364302270476) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 8191147092427720228900) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598023) (lf 3424627) (lf 7969885257028256448574) (lf 598023)) (node (lf 8707709976289488486564) (lf 1144039658134208564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606508239) (lf 1022424877619511318) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389501029) (lf 882783598464761870) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288604689) (lf 1135007170581987382) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669463) (lf 102262098264122) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1022439173015715888) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 882787996511272982) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241345549) (lf 1135030260460388448) (lf 6241345549) (lf 6241345549)) (node (lf 17114325175) (lf 8265105228598277226574) (lf 17114325175) (lf 17114325175)) (node (lf 69825364418639) (lf 7969669056758351577100) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 738678305993293856) (lf 3162371) (lf 3162371))) (node (node (lf 56628540153895) (lf 1008900882047959084) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528773) (lf 9298194964217533874272) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 8560226075896518934540) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 6936768496512700645414) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3359103) (lf 1044942872669552708) (lf 1253521)) (node (lf 16040583335) (lf 8412634131997808754742) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434573) (lf 1022425977399590938) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 7010456384819777716246) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 1008918475777507404) (lf 10403111059) (lf 10403111059)) (node (lf 94300641405253634983526424) (lf 9150620990736868098106) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076770979996205891734) (lf 936852083230507068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121032761) (lf 6936696432321592819738) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214780943) (lf 138547525812336) (lf 2214780943) (lf 2214780943)) (node (lf 104466222612656) (lf 1008923970718318676) (lf 104466222612656) (lf 104466222612656)) (node (lf 6510338141) (lf 6493974566855176880140) (lf 6510338141) (lf 6510338141)) (node (lf 3244303) (lf 7010609512704666730528) (lf 3244303) (lf 3244303))) (node (node (lf 3825541157) (lf 100063074762804) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 9372063008604333998182) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243941) (lf 8191029986742780477454) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 7969840213335401267248) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 9518817198302440800262) (lf 3211609) (lf 855785090444673080) (lf 9518817198302440800262)) (node (lf 1532075) (lf 1144026463994478644) (lf 1532075) (lf 1532075)) (node (lf 100344237589254090412032012) (lf 1022435872064864268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 720654011879129102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 113258623778868) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 9371954895824997842998) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1022413883442593828) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007219) (lf 6936714444521079078934) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 123154228576340) (lf 1253401) (lf 1253401)) (node (lf 855787295844155546) (lf 8486466156383682871372) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1117015867454570696) (lf 1022431477910601798) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2072701) (lf 828747000005984282) (lf 2072701) (lf 2072701))) (node (node (lf 270353) (lf 1144008871808237612) (lf 270353) (lf 270353)) (node (lf 11953940565911115702338) (lf 1144040757645852756) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1013431976446263456) (lf 7231916387398939181068) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326245) (lf 7969930276531855818784) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1155205) (lf 3178857) (lf 7969930291925018607676) (lf 1155205)) (node (lf 95119232770189) (lf 117655261069364) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 1022431474152505358) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941675) (lf 8191183109130111352846) (lf 1941675) (lf 1941675))) (node (node (lf 9961593089371192508422) (lf 918834388467810358) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638441930791) (lf 8265060181606887161914) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 1022425978204897318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 7305757412386998288406) (lf 7852433461) (lf 7852433461))) (node (node (lf 972878685320454294) (lf 117656670568534) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 139100906021037) (lf 9371981929517390020684) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321741) (lf 6936615359831718608908) (lf 6510321741) (lf 6510321741)) (node (lf 140203706269886) (lf 936833391063072794) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 55528894308389) (lf 9371873825534146887724) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393167559) (lf 1035945569556414550) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 8560136003903971360780) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522869) (lf 828752497564123172) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335897) (lf 3252619) (lf 972881979291402302) (lf 335897)) (node (lf 8707709976289488437388) (lf 136347495825460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606491847) (lf 124804636835862) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389500973) (lf 936826793993306126) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715087) (lf 927843786745823290) (lf 10805715087) (lf 10805715087)) (node (lf 7010591510958326464662) (lf 8265105217603160948794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 1022421581366280248) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 891795195766030358) (lf 16712130791) (lf 16712130791))) (node (node (lf 4093911053) (lf 1035953267681312868) (lf 4093911053) (lf 4093911053)) (node (lf 17114325179) (lf 1008919573745631310) (lf 17114325179) (lf 17114325179)) (node (lf 15101321431) (lf 6125012663782550487052) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 6789194540624220913696) (lf 3514795) (lf 3514795))) (node (node (lf 10847144912192639614982) (lf 9371981911925203976236) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416069) (lf 9372081019704308629600) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777095) (lf 1044912086343974924) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 828753597075750950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646745) (lf 3473791) (lf 8191327255104513048646) (lf 1646745)) (node (lf 1071961176731369638) (lf 9371864823832450269238) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 101553310987325458780586000) (lf 1044959918455324698) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 693636812161368086) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 1135019265344110668) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 1144016568390123578) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348821) (lf 103360737542204) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 7969714100451206758426) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375612431) (lf 1135043454465704056) (lf 6375612431) (lf 6375612431)) (node (lf 103366442483872) (lf 1117010363385823316) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510338081) (lf 7231844329804901122060) (lf 6510338081) (lf 6510338081)) (node (lf 3277077) (lf 8560136014899087638560) (lf 3277077) (lf 3277077))) (node (node (lf 7046897705) (lf 102260219002932) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 1144052852273938544) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 6789095451536813932558) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490125) (lf 855780692398161968) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 7231979464182001549372) (lf 1597573)) (node (lf 1417261) (lf 1026933971449659444) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1022399588314824718) (lf 114912724082885) (lf 114912724082885)) (node (lf 909421) (lf 6936714440123032567822) (lf 909421) (lf 909421))) (node (node (lf 5167751181) (lf 123154362794036) (lf 5167751181) (lf 5167751181)) (node (lf 12550856883) (lf 9298185933928534933558) (lf 12550856883) (lf 12550856883)) (node (lf 1761491) (lf 1022421580024102948) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 6936723451720333836310) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 8926396500) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504365) (lf 9371909871923351961676) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150593986187843141784) (lf 1044959921408114758) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980541676) (lf 846761398515499034) (lf 16980541676) (lf 16980541676))) (node (node (lf 15100813457) (lf 7527109346167288709164) (lf 15100813457) (lf 15100813457)) (node (lf 918844288368394372) (lf 1135043453861691476) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 8560081960708442816524) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 972865486616985632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3342697) (lf 8191327249606954909756) (lf 188423)) (node (lf 130304007577765) (lf 1026943867054456884) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232238784527) (lf 1022401787874983958) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859787) (lf 8191201123528620867598) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 963870384741597238) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 9150503897146556252218) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 1044959919260631078) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 8191201127926667378710) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 1135024762768031830) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 9298276018015710412876) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 5682272791614206427148) (lf 8389369941) (lf 8389369941)) (node (lf 8523849825) (lf 8560262112390119358490) (lf 8523849825) (lf 8523849825))) (node (node (lf 10773348927599102173218) (lf 94565516869676) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127008023044291) (lf 1135024762163953750) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644005) (lf 8191210129628363997196) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178809) (lf 7969840206738331500580) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1187975) (lf 3219847) (lf 891820484533469252) (lf 1187975)) (node (lf 11879637135) (lf 1144050653250650164) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297862) (lf 1022405086678351898) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 999877188910809102) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 1026922978548154426) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 1008908578629353530) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 1044959920468590648) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783959) (lf 972859989058846742) (lf 17114783959) (lf 17114783959))) (node (node (lf 761869) (lf 1144039658738401380) (lf 761869) (lf 761869)) (node (lf 12819341473) (lf 9371972923417646891086) (lf 12819341473) (lf 12819341473)) (node (lf 140202833862871) (lf 7010456379322219577356) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227913) (lf 792721501521838112) (lf 3227913) (lf 3227913))) (node (node (lf 15503646887) (lf 9372062976718496792620) (lf 15503646887) (lf 15503646887)) (node (lf 7047094345) (lf 1135032458745348196) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 6493929531958414721038) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 936839988132839462) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006739467) (lf 837764097616855084) (lf 8560262142076933308496) (lf 1006739467)) (node (lf 1071961176328683662) (lf 1026920777310175286) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553901350691461164236816) (lf 1022418281220735008) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2089199) (lf 6125039690877872898070) (lf 2089199) (lf 2089199))) (node (node (lf 696373) (lf 113258758045774) (lf 696373) (lf 696373)) (node (lf 1116994424628641944) (lf 927853680941187148) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 103971162662587912732344344) (lf 1022424880303865918) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238713) (lf 738675007458410522) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6375563287) (lf 1144050653854679160) (lf 6375563287) (lf 6375563287)) (node (lf 13624713411) (lf 1035951066443415636) (lf 13624713411) (lf 13624713411)) (node (lf 6510321745) (lf 720652912367501324) (lf 6510321745) (lf 6510321745)) (node (lf 3277079) (lf 7969849211738563002400) (lf 3277079) (lf 3277079))) (node (node (lf 15637749927) (lf 1035930175722176564) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 1022401787203895308) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 7674539167076483022862) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244369) (lf 936845485690978352) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 8191210156016643063868) (lf 1597575)) (node (lf 33538393350157) (lf 123151745450036) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 1022408384407977998) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 6936768483318561112078) (lf 909411) (lf 909411))) (node (node (lf 774698310208405636) (lf 136348368306228) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 1135007169977909302) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1022435873675477028) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 792716003963699222) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825475609) (lf 136348502523988) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860077) (lf 9371954907919625748556) (lf 68723570860077) (lf 68723570860077)) (node (lf 14899888330) (lf 1044959922079203408) (lf 14899888330) (lf 14899888330)) (node (lf 139104597409980) (lf 7969849208440028119066) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 11208532131) (lf 837764096207568940) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649892996) (lf 8486511197877514797142) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 828739303424589836) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 8560289137286418513952) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3285391) (lf 8560289152679581302844) (lf 1237127)) (node (lf 103915460010125) (lf 1135030259721961524) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 1022413882503069718) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 7969849201842958352398) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 100064484524086) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091751) (lf 963872580610719802) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 1022425978875985968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 855766398747000854) (lf 8121147447) (lf 8121147447))) (node (node (lf 221197) (lf 1026943869269082208) (lf 221197) (lf 221197)) (node (lf 12819325111) (lf 1026933971449708622) (lf 12819325111) (lf 12819325111)) (node (lf 6510338135) (lf 6936651388628737638412) (lf 6510338135) (lf 6510338135)) (node (lf 8389599345) (lf 6789140497428692369440) (lf 8389599345) (lf 8389599345))) (node (node (lf 1026913085091496068) (lf 8265105209906579554348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466154191170060422) (lf 8486529217773582450784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 8191237151226128269324) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309881) (lf 882795693092667428) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1187973) (lf 3441021) (lf 8191291225207982391364) (lf 1187973)) (node (lf 16040468623) (lf 8264979114614571089974) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125265038) (lf 1022418280818081818) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413527748780) (lf 6125012669280108625942) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14027202705) (lf 112159112200268) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136309) (lf 1026922977138868282) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 882808887701962812) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 8560289131788860375062) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214813719) (lf 1135033558995271782) (lf 2214813719) (lf 2214813719)) (node (lf 12685090993) (lf 1144027563506401358) (lf 12685090993) (lf 12685090993)) (node (lf 17114587343) (lf 8191048000041778364428) (lf 17114587343) (lf 17114587343)) (node (lf 3195149) (lf 7010591498306157215776) (lf 3195149) (lf 3195149))) (node (node (lf 3288670247) (lf 100061195714612) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 9372081021903331885156) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 7305586271203111387150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 7010609521500759752752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10403029131) (lf 94563637493767) (lf 999917870841036888) (lf 10403029131)) (node (lf 11216124826914660876304) (lf 1135007169977679926) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573321) (lf 1022424878290599968) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584161841) (lf 7010483406417541988374) (lf 7584161841) (lf 7584161841))) (node (node (lf 84023517546404981246148614) (lf 113258624057422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550600218) (lf 963882476215369804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297449857048) (lf 1022439173955239998) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521933496) (lf 7010555466210603302938) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4228046863) (lf 918828887084269612) (lf 4228046863) (lf 4228046863)) (node (lf 8338874188302428700867) (lf 1144037459110920276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288929) (lf 7010501415318493364236) (lf 6510288929) (lf 6510288929)) (node (lf 3490077) (lf 7305793446681575456800) (lf 3490077) (lf 3490077))) (node (node (lf 12416589993) (lf 1144016568389681204) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 1022413881831981068) (lf 1663171) (lf 1663171)) (node (lf 136904835916005) (lf 6051252710184853962766) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490133) (lf 8560289146082511536176) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548875) (lf 3490135) (lf 8191201146618365050936) (lf 548875)) (node (lf 12550774955) (lf 112157702848564) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140365) (lf 1022424876948422668) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899561) (lf 7305631307199385174030) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 100064484048948) (lf 11476885643) (lf 11476885643)) (node (lf 1450129) (lf 8486511180285328752694) (lf 1450129) (lf 1450129)) (node (lf 8265082710607389065360) (lf 1022439171941974048) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023669) (lf 8191075027137100775446) (lf 2023669) (lf 2023669))) (node (node (lf 7896026202252887867526) (lf 1144027564110495822) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399583387) (lf 1117004865827668044) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043033) (lf 124807723843652) (lf 136903762043033) (lf 136903762043033)) (node (lf 1024123) (lf 6936804518712649908250) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613441822734) (lf 94565516607532) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 11953868503918762827842) (lf 1144039658134208596) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 123710025113761) (lf 7010510422517748121612) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195173) (lf 7674737335355692335136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3408231) (lf 7969885255928744820796) (lf 1597587)) (node (lf 97318390292645) (lf 139646433132596) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1022421578547707918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958125) (lf 6936804512115580141582) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 139646432870407) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 7600977394952135344186) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385285) (lf 1022420480646676518) (lf 5973385285) (lf 5973385285)) (node (lf 8389566517) (lf 8191183113528157863958) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 1008923973201428566) (lf 12416458905) (lf 12416458905)) (node (lf 8389107757) (lf 1035940071998275660) (lf 8389107757) (lf 8389107757)) (node (lf 53332555767885) (lf 5682236762817187397644) (lf 53332555767885) (lf 53332555767885)) (node (lf 140204243271902) (lf 891797394789285914) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8338730055520019054755) (lf 918828889500385324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 9150611998930776129622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 7969840193544191967244) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 6936804524210208047140) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204817) (lf 3473779) (lf 8191246185913173721150) (lf 204817)) (node (lf 8707655931444491223180) (lf 126451354222644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 1022425977131155478) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693645) (lf 8191237152325639897102) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 1135007170716205110) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 1116994970223018042) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 1044959919931719728) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 8191237156723686408214) (lf 7986798647) (lf 7986798647))) (node (node (lf 270349) (lf 1144037459580928096) (lf 270349) (lf 270349)) (node (lf 2089151) (lf 963883577471844430) (lf 2089151) (lf 2089151)) (node (lf 6376054863) (lf 675616916093714444) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 8191093047033168429088) (lf 3195139) (lf 3195139))) (node (node (lf 10846928731713944436742) (lf 9298167914032467279916) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436416071) (lf 1117015860944175200) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 972854491500707852) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 792724800056721446) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3383707) (lf 936857580318883910) (lf 1384593)) (node (lf 16040386703) (lf 8486421108292781178934) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192783) (lf 1022431474957811738) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735143) (lf 7305604289999667413014) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013723795) (lf 112159112429644) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 9371981919621785370682) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076798002144061472918) (lf 1022431477239513148) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8120901689) (lf 7010483408616565243930) (lf 8120901689) (lf 8120901689))) (node (node (lf 4228128791) (lf 139646903238768) (lf 4228128791) (lf 4228128791)) (node (lf 104466222612640) (lf 1026938369496236116) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332690018385) (lf 6789122472035066576908) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178773) (lf 7674692299359418548256) (lf 3178773) (lf 3178773))) (node (node (lf 7046766629) (lf 1116992771199516724) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 9372081023002843512934) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 8559964868217642598414) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375437) (lf 846773493143404592) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 8560145035292481929272) (lf 1138821)) (node (lf 1400971) (lf 113255335444532) (lf 1400971) (lf 1400971)) (node (lf 100344827939109294114947084) (lf 124803965747212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 8191075022739054264334) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1140957195) (lf 113258757996596) (lf 1140957195) (lf 1140957195)) (node (lf 3691421747) (lf 8486529194683838267446) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 1022418281489170468) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023651) (lf 7010501420816051503126) (lf 2023651) (lf 2023651))) (node (node (lf 204823) (lf 123154362794068) (lf 204823) (lf 204823)) (node (lf 846779546229620890) (lf 963882477960216652) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008925627905540248) (lf 1022435875957178438) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566557) (lf 7010609509406131847194) (lf 8389566557) (lf 8389566557))) (node (node (lf 794657) (lf 7527091331768779194412) (lf 794657) (lf 794657)) (node (lf 11953940565911115726917) (lf 136347495825492) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 123709958062240) (lf 7674638245168773726220) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162407) (lf 936836689597956128) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3211625) (lf 936852082760745020) (lf 1351813)) (node (lf 103915460059277) (lf 1117010363385823284) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1022435872199081998) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 7010609502809062080526) (lf 1958115) (lf 1958115))) (node (node (lf 13892722831) (lf 927841587722567734) (lf 13892722831) (lf 13892722831)) (node (lf 34638441930775) (lf 8412634134196832010298) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1022431475763118118) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 7674692293861860409366) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 117656804786262) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1117004865827897420) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 7010402336126691033100) (lf 8389402717) (lf 8389402717)) (node (lf 1148553160883421374) (lf 8191291202118238208026) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 55528894341157) (lf 963864884029325356) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 9150621006130030886998) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132933) (lf 7674701295563557027852) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 7010609514903689986084) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598041) (lf 3449251) (lf 8191327250706466537534) (lf 598041)) (node (lf 11879669927) (lf 138546787516468) (lf 11879669927) (lf 11879669927)) (node (lf 122609439662223) (lf 999881587292880918) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315497005) (lf 8191291195521168441358) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 102263507550266) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651925158) (lf 963872582355566650) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 1022424879901212728) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 8191246163922941165590) (lf 16712130775) (lf 16712130775))) (node (node (lf 6241394701) (lf 1117018060974129252) (lf 6241394701) (lf 6241394701)) (node (lf 17114325175) (lf 9298167932724164952142) (lf 17114325175) (lf 17114325175)) (node (lf 15101321423) (lf 6493947545257412608012) (lf 15101321423) (lf 15101321423)) (node (lf 3383707) (lf 6936768493214165762080) (lf 3383707) (lf 3383707))) (node (node (lf 12282306727) (lf 1135001672419770412) (lf 12282306727) (lf 12282306727)) (node (lf 5973286981) (lf 9150621013826612281444) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777063) (lf 8560289126291302236172) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 7010609516003201613862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646761) (lf 3539327) (lf 999907975236386886) (lf 1646761)) (node (lf 1071953479747289230) (lf 8265069186607118663734) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 101553901283135817486237712) (lf 1022407286104293408) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 8191048005539336503318) (lf 16040911055) (lf 16040911055))) (node (node (lf 945853788618670227) (lf 1144026464464650316) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622839) (lf 9298276008120105762874) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 999902478013808700) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 720660608948895770) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375858209) (lf 1135043454599921784) (lf 6375858209) (lf 6375858209)) (node (lf 1597507) (lf 1135024762163740756) (lf 1597507) (lf 1597507)) (node (lf 53332555800657) (lf 7305631306099873546252) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326229) (lf 7231979448788838760480) (lf 3326229) (lf 3326229))) (node (node (lf 11342766245) (lf 963872580610506804) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 9372081032898448162936) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243881) (lf 6936669404126758780942) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490127) (lf 8191210149419573297200) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7305766440476973973564) (lf 1138823)) (node (lf 24741897609229) (lf 113257214492724) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1022401787338113038) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 7010501416418004992014) (lf 893027) (lf 893027))) (node (node (lf 9887797121270329483274) (lf 125353251864628) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12282388643) (lf 9371972910223507357750) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 1022424878559035428) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 747680007689912342) (lf 1859763) (lf 1859763))) (node (node (lf 270361) (lf 7516880903) (lf 270361) (lf 270361)) (node (lf 4094124085) (lf 8412724216084984234060) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454455960) (lf 1022435876628267088) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 139104597409980) (lf 8191201130125690634266) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 123156108083344) (lf 837764094328520748) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412634141899923931268) (lf 1144050653250650196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 6936804511016068513804) (lf 843875) (lf 843875)) (node (lf 3326247) (lf 8191327234213792120864) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 3359083) (lf 8560262131081817030716) (lf 319495)) (node (lf 103915728511117) (lf 1035951066443415604) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232104501263) (lf 1022405086409916438) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859755) (lf 8560136005003482988558) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 1008906381149601846) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 9371864826031473524794) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 846773493613166640) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 8560136009401529499670) (lf 8523817079) (lf 8523817079))) (node (node (lf 102264984453258) (lf 1135024762902249558) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705591) (lf 9372062994310682837068) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 5903633720499123699724) (lf 8389369933) (lf 8389369933)) (node (lf 8523817073) (lf 999883785980575770) (lf 8523817073) (lf 8523817073))) (node (node (lf 10773348927599370633253) (lf 1116987273641623596) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 127008023109831) (lf 1144031961552912470) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474179749) (lf 7305793435686459179020) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211577) (lf 8191201135623248773156) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1253511) (lf 3375485) (lf 8560181070686570725444) (lf 1253511)) (node (lf 16040468647) (lf 1144052852273938484) (lf 16040468647) (lf 16040468647)) (node (lf 8191291231262545068174) (lf 1022407285701640218) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484301) (lf 1044913185855602702) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026940557) (lf 1035930177802911802) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 9298167921729048674362) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 855787289937690684) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 8191327228716233981974) (lf 17114783927) (lf 17114783927))) (node (node (lf 761917) (lf 126452897808486) (lf 761917) (lf 761917)) (node (lf 12819308721) (lf 1035941171509903438) (lf 12819308721) (lf 12819308721)) (node (lf 140202833862863) (lf 7674539165976971395084) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260681) (lf 8191147090228696973344) (lf 3260681) (lf 3260681))) (node (node (lf 8486322021408760414342) (lf 9372080991117006307372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047159881) (lf 1144039658134306916) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 6789077437138304417806) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260741) (lf 999890383050342438) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1812045835) (lf 918828890909671468) (lf 999913472794525776) (lf 1812045835)) (node (lf 1450033) (lf 1035927976699134006) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 846764697520144416) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958095) (lf 6493974572352735019030) (lf 1958095) (lf 1958095))) (node (node (lf 1243039680132481042) (lf 963883579015348302) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 1531963) (lf 9150512914241415659596) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584173080) (lf 1022431477373730878) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 136905641107641) (lf 7010510430214329516058) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4228079631) (lf 1144052852877934716) (lf 4228079631) (lf 4228079631)) (node (lf 14161584323) (lf 123152819290196) (lf 14161584323) (lf 14161584323)) (node (lf 6510321697) (lf 8191075021639542636556) (lf 6510321697) (lf 6510321697)) (node (lf 3293463) (lf 855771896305139744) (lf 3293463) (lf 3293463))) (node (node (lf 11879653541) (lf 102262098051124) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 1022405085738827788) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738601) (lf 7969687072256372719630) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260753) (lf 8191291214212866113584) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204363) (lf 3424613) (lf 8560145037491505184828) (lf 1204363)) (node (lf 33538124849165) (lf 125351037141044) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 1022413881966198798) (lf 130306155323533) (lf 130306155323533)) (node (lf 909355) (lf 7010555459613533536270) (lf 909355) (lf 909355))) (node (node (lf 918813498284261508) (lf 136348502523956) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837769598262853778) (lf 1144014369366868022) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973385299) (lf 1044959919126413348) (lf 5973385299) (lf 5973385299)) (node (lf 8121131093) (lf 8191147084731138834454) (lf 8121131093) (lf 8121131093))) (node (node (lf 5973155865) (lf 138547391594580) (lf 5973155865) (lf 5973155865)) (node (lf 8389107771) (lf 8486529206778466173004) (lf 8389107771) (lf 8389107771)) (node (lf 14899888282) (lf 124809066020952) (lf 14899888282) (lf 14899888282)) (node (lf 2089087) (lf 855768597770256410) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 9150422824656682041388) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1008923971792142422) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 8191183108030599725068) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 6789149506826970382372) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3482023) (lf 7969876249829001691198) (lf 1368199)) (node (lf 130303739076749) (lf 1144037459110920244) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945543) (lf 1022418280549646358) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194661) (lf 855762000700489742) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 100064618741814) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 1008908577555513402) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215052822) (lf 1022431476434206768) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800679) (lf 8191210135125922136086) (lf 8523800679) (lf 8523800679))) (node (node (lf 499739) (lf 1026943869403299936) (lf 499739) (lf 499739)) (node (lf 1564859) (lf 113257214541902) (lf 1564859) (lf 1564859)) (node (lf 69825498701903) (lf 7010438364923710062604) (lf 69825498701903) (lf 69825498701903)) (node (lf 8389599329) (lf 6936714450018637217824) (lf 8389599329) (lf 8389599329))) (node (node (lf 1026915284114751620) (lf 963864885774172204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489772093574) (lf 1026943867859796064) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229092) (lf 891789698207891468) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326265) (lf 936838888621211684) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1253509) (lf 3473789) (lf 8560226106682844512324) (lf 1253509)) (node (lf 11476983951) (lf 9371783759039157452854) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 846761398985261082) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 6493947550754970746902) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 112159246417996) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 9150611983537613340730) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571270) (lf 1022424880169648188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957162926262) (lf 6125039693076896153626) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2214813711) (lf 1144040758115811430) (lf 2214813711) (lf 2214813711)) (node (lf 12685090977) (lf 9298276019115222040654) (lf 12685090977) (lf 12685090977)) (node (lf 140202699579599) (lf 8559982881516640485388) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244301) (lf 7674674284960909033504) (lf 3244301) (lf 3244301))) (node (node (lf 3825541159) (lf 963870381587218484) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1135033558256975974) (lf 15638012103) (lf 15638012103)) (node (lf 9076843046387410583718) (lf 7674521152677973508110) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 7231970450385677025328) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11476770955) (lf 963864887183458348) (lf 1044953867785830488) (lf 11476770955)) (node (lf 11879686313) (lf 1144014369366638646) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573265) (lf 1022425977802244128) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 7305631311597431685142) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782161559) (lf 113258758275150) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178115550791936065562) (lf 1008918473160163404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509769) (lf 1044959920871243838) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521802424) (lf 7674638252865355120666) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375530511) (lf 94563637559340) (lf 6375530511) (lf 6375530511)) (node (lf 1613893) (lf 1035953265466703956) (lf 1613893) (lf 1613893)) (node (lf 6510223393) (lf 7231862344203410636812) (lf 6510223393) (lf 6510223393)) (node (lf 3408159) (lf 7674728328156437577760) (lf 3408159) (lf 3408159))) (node (node (lf 15637815465) (lf 112155823800372) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 1022418279878557708) (lf 1663115) (lf 1663115)) (node (lf 128108608659625) (lf 6493974567954688507918) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359063) (lf 7010609525898806263864) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286739) (lf 3539287) (lf 8560136028093227171896) (lf 286739)) (node (lf 11611234443) (lf 1117004865827602484) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 1022425976460066828) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129425608) (lf 7674566188674247294990) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624369291) (lf 102263507337268) (lf 13624369291) (lf 13624369291)) (node (lf 11879686313) (lf 1008906379606097974) (lf 11879686313) (lf 11879686313)) (node (lf 941365585509941392) (lf 1044959918857977888) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007267) (lf 8560009908611962896406) (lf 2007267) (lf 2007267))) (node (node (lf 963870386017198214) (lf 117656670355540) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 855787295844221098) (lf 1135019264605585484) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136904298930377) (lf 1022439174357893188) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 7010591495007622332442) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 1116987273641361452) (lf 1318945) (lf 1318945)) (node (lf 11953940561512800755778) (lf 126451354222676) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 123709622460577) (lf 6936768482219049484300) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260709) (lf 891800693324169248) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597603) (lf 3457383) (lf 8191246184813662093372) (lf 1597603)) (node (lf 103915728511147) (lf 1008923970718318644) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027697804) (lf 1022424877082640398) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941731) (lf 7010591488410552565774) (lf 1941731) (lf 1941731))) (node (node (lf 5301739535) (lf 139647037456436) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 918836584202731578) (lf 1499191) (lf 1499191)) (node (lf 7852466261) (lf 1022421580158320678) (lf 7852466261) (lf 7852466261)) (node (lf 7852564565) (lf 7010609507207108591638) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563942553) (lf 1008923973335646294) (lf 14563942553) (lf 14563942553)) (node (lf 12685107373) (lf 9150621000632472748108) (lf 12685107373) (lf 12685107373)) (node (lf 68725987057749) (lf 5903597691702104670220) (lf 68725987057749) (lf 68725987057749)) (node (lf 140204243271870) (lf 8191246166121964421146) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1351717) (lf 9371864818334892130348) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 9298185951520720978006) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280644) (lf 846753701934104588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424565) (lf 7010591500505180471332) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335889) (lf 3506547) (lf 936853182272372798) (lf 335889)) (node (lf 8707709976289488486540) (lf 1117019159478976564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439695047) (lf 1022431474689376278) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693613) (lf 891790797719519246) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 1144014369970962486) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 1135009369000935482) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 846777891659677752) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 8560172038198548529174) (lf 7986667575) (lf 7986667575))) (node (node (lf 499745) (lf 1144037459715145824) (lf 499745) (lf 499745)) (node (lf 12819325111) (lf 9298122896727891165262) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 8191029985643268849676) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 6494001599448057430048) (lf 3416479) (lf 3416479))) (node (node (lf 10847144904496058220550) (lf 9371954890327439704108) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1135030259722092640) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 8560262104693537964044) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 6936804525309719674918) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646737) (lf 3408255) (lf 8191291226307494019142) (lf 1646737)) (node (lf 16040583311) (lf 918834387058524214) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192781) (lf 124804905271322) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 7674539171474529533974) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 112159246647372) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 1116994970223247418) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798001593970114710) (lf 972880880249536572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 7305631313796454940698) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612439) (lf 139646433361927) (lf 6375612439) (lf 6375612439)) (node (lf 104466222547104) (lf 1035945568885194836) (lf 104466222547104) (lf 104466222547104)) (node (lf 6510338137) (lf 6936696424625011425292) (lf 6510338137) (lf 6510338137)) (node (lf 3195157) (lf 846764697050382368) (lf 3195157) (lf 3195157))) (node (node (lf 3825606697) (lf 1144014369366392884) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 1135043453861691504) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498697) (lf 5903651735997144842254) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440973) (lf 8191201142220318539824) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 936849883737489464) (lf 1204357)) (node (lf 12550758563) (lf 963883575726948404) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 1022439170599796748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117020816129196200) (lf 8560009904213916385294) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5167489035) (lf 8926167092) (lf 5167489035) (lf 5167489035)) (node (lf 3959857203) (lf 1026920778115612726) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 846766896543399972) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 738672808435154966) (lf 2023635) (lf 2023635))) (node (node (lf 2214797335) (lf 125353251864660) (lf 2214797335) (lf 2214797335)) (node (lf 855786745484361882) (lf 9150548943038434689100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117015867454570648) (lf 124807858061382) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389369917) (lf 7674692296060883664922) (lf 8389369917) (lf 8389369917))) (node (node (lf 6509830161) (lf 819749695819005996) (lf 6509830161) (lf 6509830161)) (node (lf 125907840311491) (lf 138546787516500) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709957996704) (lf 792710506405560332) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211559) (lf 8191291205416773091360) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3260777) (lf 8560226102284798001212) (lf 1613957)) (node (lf 103915728511141) (lf 1135024762163740724) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784583) (lf 1022439170734014478) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958091) (lf 7674692289463813898254) (lf 1958091) (lf 1958091))) (node (node (lf 13892706443) (lf 100064484294710) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 8486421110491804434490) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 1022435873809694758) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114405) (lf 7969840199041750106134) (lf 16712114405) (lf 16712114405))) (node (node (lf 483355) (lf 1117010364258517078) (lf 483355) (lf 483355)) (node (lf 138551150198956) (lf 1135019264605814860) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725718556749) (lf 639588119074684940) (lf 68725718556749) (lf 68725718556749)) (node (lf 8523849849) (lf 8560226083593100328986) (lf 8523849849) (lf 8523849849))) (node (node (lf 10773132750418941878306) (lf 1008900880974118956) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 118211393151171) (lf 9298194958719975735382) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132901) (lf 7969849200743446724620) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424567) (lf 7231970443788607258660) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598057) (lf 3473785) (lf 8560262132181328658494) (lf 598057)) (node (lf 11879669903) (lf 139646433361972) (lf 11879669903) (lf 11879669903)) (node (lf 131405532684431) (lf 1022439171270885398) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 972855591012335630) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940559) (lf 102263641767994) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 9371909862027747311674) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1022431476971077688) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 936831192039817238) (lf 16712130743) (lf 16712130743))) (node (node (lf 6241624097) (lf 1135032459349426276) (lf 6241624097) (lf 6241624097)) (node (lf 12819341497) (lf 9371954909019137376334) (lf 12819341497) (lf 12819341497)) (node (lf 17114603743) (lf 6789095450437302304780) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 7010555469509138186272) (lf 3178761) (lf 3178761))) (node (node (lf 12282290339) (lf 1144008871808729132) (lf 12282290339) (lf 12282290339)) (node (lf 7047028805) (lf 9298194966416557129828) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288199) (lf 5682272792713718054926) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 855775194840023078) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379454317793767374980) (lf 94566925893676) (lf 972891874896052304) (lf 7379454317793767374980)) (node (lf 1071961176731369614) (lf 963870381587464246) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553901350691461298487312) (lf 1022408385615937568) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1958119) (lf 8559982887014198624278) (lf 1958119) (lf 1958119))) (node (node (lf 434195) (lf 1144026464598868044) (lf 434195) (lf 434195)) (node (lf 16711622825) (lf 9372062984415078187066) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769431) (lf 1044938474623098940) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 8191075029336124031002) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127759) (lf 1144050653720461432) (lf 1812127759) (lf 1812127759)) (node (lf 4765294659) (lf 1144031961552699476) (lf 4765294659) (lf 4765294659)) (node (lf 6510321753) (lf 7674566187574735667212) (lf 6510321753) (lf 6510321753)) (node (lf 3162391) (lf 7305766425083811184672) (lf 3162391) (lf 3162391))) (node (node (lf 11879653543) (lf 1008908577555300404) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 1022395190134030348) (lf 13758980291) (lf 13758980291)) (node (lf 66527500754985) (lf 7010456380421731205134) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178833) (lf 7674728336952530599984) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 7969849227131725791292) (lf 1204359)) (node (lf 33538393350181) (lf 1117005965339246644) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 1022405085873045518) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 738668410388643854) (lf 893003) (lf 893003))) (node (node (lf 112711552835723) (lf 8926396468) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 9150620988537844842550) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1022425978070679588) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 6936768487716607623190) (lf 1728691) (lf 1728691))) (node (node (lf 466969) (lf 9060614228) (lf 466969) (lf 466969)) (node (lf 68723570860085) (lf 1008918474234003532) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967005339) (lf 124808529150032) (lf 14967005339) (lf 14967005339)) (node (lf 16980541628) (lf 8560136011600552755226) (lf 16980541628) (lf 16980541628))) (node (node (lf 1335331) (lf 8264979109117012951084) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1144052852273938516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811075) (lf 7010591487311040937996) (lf 811075) (lf 811075)) (node (lf 3375405) (lf 999887084515459104) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3391851) (lf 999902477678247996) (lf 581639)) (node (lf 130304812916909) (lf 123152819290164) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465414) (lf 1022407285433204758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1663147) (lf 7305766415188206534670) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 1026920779524898870) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730988573316399126) (lf 8265069188806141919290) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641372183) (lf 1022420481317765168) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 7674701301061115166742) (lf 8121147495) (lf 8121147495))) (node (node (lf 270363) (lf 1144031962022789206) (lf 270363) (lf 270363)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 6051207673089068548108) (lf 1826911) (lf 1826911)) (node (lf 8523817057) (lf 1044919782925369370) (lf 8523817057) (lf 8523817057))) (node (node (lf 774711505958748292) (lf 1135001672419541036) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7896134315035445444742) (lf 9298276023513268551766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134706081079461) (lf 7674728317161321299980) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227961) (lf 8560136017098110894116) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384583) (lf 3391869) (lf 7969930296323065118788) (lf 1384583)) (node (lf 12819243151) (lf 7527109351664846848054) (lf 12819243151) (lf 12819243151)) (node (lf 8781587041621250719886) (lf 1022408385213284378) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484269) (lf 8560289127390813863950) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879587985) (lf 1135009369605242938) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 9371954898024021098554) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1022421581634715708) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 999881586957320214) (lf 16577781975) (lf 16577781975))) (node (node (lf 6241624077) (lf 1117019160351539302) (lf 6241624077) (lf 6241624077)) (node (lf 12819308705) (lf 9371981930616901648462) (lf 12819308705) (lf 12819308705)) (node (lf 14967038159) (lf 7969687071156861091852) (lf 14967038159) (lf 14967038159)) (node (lf 3293449) (lf 8560081971703559094304) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 837769590141796404) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 9298276031209849946212) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 6936651389728249266190) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293509) (lf 6936804530807277813808) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1812062219) (lf 927836090298646572) (lf 1044949469739319376) (lf 1812062219)) (node (lf 1369121227708629008) (lf 100063075008566) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709085573325) (lf 1022420480244023328) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584194609) (lf 6789122477532624715798) (lf 7584194609) (lf 7584194609))) (node (node (lf 1237015) (lf 1008919575154917454) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 9298086866831360507980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048106303450790821912) (lf 972881979761164350) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136904835801273) (lf 747682206713167898) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375563279) (lf 819749693805723692) (lf 6375563279) (lf 6375563279)) (node (lf 13624729795) (lf 1117015860944044116) (lf 13624729795) (lf 13624729795)) (node (lf 6510288977) (lf 8560009903114404757516) (lf 6510288977) (lf 6510288977)) (node (lf 3326231) (lf 8191210140623480274976) (lf 3326231) (lf 3326231))) (node (node (lf 12416524453) (lf 1116994970222805044) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 1022407284762116108) (lf 1695947) (lf 1695947)) (node (lf 108807456308923179341512744) (lf 693632414114856974) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293521) (lf 999895880608481328) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335435) (lf 3457381) (lf 7969876248729490063420) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 7516880948) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 1022418280012775438) (lf 130305886822541) (lf 130305886822541)) (node (lf 811051) (lf 7674638246268285353998) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 138547391594548) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094107701) (lf 9298276005921082507318) (lf 4094107701) (lf 4094107701)) (node (lf 5704933445) (lf 1022413883576811558) (lf 5704933445) (lf 5704933445)) (node (lf 8121131061) (lf 6936804516513626652694) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 138547525812308) (lf 10805780631) (lf 10805780631)) (node (lf 4094074925) (lf 1026932872743518284) (lf 4094074925) (lf 4094074925)) (node (lf 14899822746) (lf 1022439175700070488) (lf 14899822746) (lf 14899822746)) (node (lf 8523604031) (lf 8191210137324945391642) (lf 8523604031) (lf 8523604031))) (node (node (lf 12013838499) (lf 9297996777246626889772) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 9298167937122211463254) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 7010609501709550452748) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 6936768495413189017636) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3359091) (lf 882809986743828542) (lf 1630343)) (node (lf 130304812884109) (lf 125351842578484) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 846759199962005526) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389533805) (lf 8191210130727875624974) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473613) (lf 1116992772072472630) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 1026922976333430842) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 1022435874480783408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 8560145016600784257046) (lf 8523800663) (lf 8523800663))) (node (node (lf 761883) (lf 1035951068658057312) (lf 761883) (lf 761883)) (node (lf 17114325179) (lf 1135020364117213262) (lf 17114325179) (lf 17114325179)) (node (lf 6510338127) (lf 7231799293808627335180) (lf 6510338127) (lf 6510338127)) (node (lf 8389533793) (lf 7010501426313609642016) (lf 8389533793) (lf 8389533793))) (node (node (lf 1026915284316102788) (lf 9150548925446248644652) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466157489704943750) (lf 9371972933313251541088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003056068993060733092) (lf 936825694481678348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 999889283538714660) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3506557) (lf 972885277826285636) (lf 1384581)) (node (lf 12819193999) (lf 918834385179476022) (lf 12819193999) (lf 12819193999)) (node (lf 1712209) (lf 1022420479841370138) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 6789095455934860443670) (lf 7584211047) (lf 7584211047))) (node (node (lf 188435) (lf 963882479369502796) (lf 188435) (lf 188435)) (node (lf 66524279119897) (lf 9371972912422530613306) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191327264458147414166) (lf 891816086956720188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 6493974574551758274586) (lf 2039929) (lf 2039929))) (node (node (lf 4228128795) (lf 1144040758250029158) (lf 4228128795) (lf 4228128795)) (node (lf 12685025441) (lf 9372062995410194464846) (lf 12685025441) (lf 12685025441)) (node (lf 1144037465621446862) (lf 6051252709085342334988) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162383) (lf 828750298540867616) (lf 3162383) (lf 3162383))) (node (node (lf 7046766631) (lf 1008906378532012084) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 1144040757645934694) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 7969669057857863204878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 7305757426680649449520) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624254603) (lf 94566926385196) (lf 13624254603) (lf 13624254603)) (node (lf 1450157) (lf 8265105215404137693238) (lf 1450157) (lf 1450157)) (node (lf 123709085556937) (lf 1022431475360464928) (lf 123709085556937) (lf 123709085556937)) (node (lf 7583965233) (lf 7674566193072293806102) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782145171) (lf 1117005966212005966) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124557991190806554) (lf 1026932871938080844) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930391) (lf 1022425980218163268) (lf 136904298930391) (lf 136904298930391)) (node (lf 9187586568371679461560) (lf 792718202986954778) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375858199) (lf 963864884029063212) (lf 6375858199) (lf 6375858199)) (node (lf 55530505150531) (lf 125351842578516) (lf 55530505150531) (lf 55530505150531)) (node (lf 106389051217826615441096736) (lf 7674584201973245181964) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3490079) (lf 7969876233336327274528) (lf 3490079) (lf 3490079))) (node (node (lf 15637881001) (lf 963882476215304244) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 846753702403866636) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 6789122473134578204686) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408215) (lf 7674692312553558081592) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 548899) (lf 3178841) (lf 7969849224932702535736) (lf 548899)) (node (lf 1400995) (lf 1135019264605519924) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 1022431474018287628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425576) (lf 7969714093854136991758) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7453250302387237781643) (lf 112159112134708) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 9298167919530025418806) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 1022408385884373028) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007251) (lf 6789140491931134230550) (lf 2007251) (lf 2007251))) (node (node (lf 963870385950048390) (lf 117656804573268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855787295844221082) (lf 1144026463994544204) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904298930329) (lf 1044959921273897028) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007675) (lf 7969822186842263846938) (lf 1007675) (lf 1007675))) (node (node (lf 270361) (lf 1135001672419278892) (lf 270361) (lf 270361)) (node (lf 11953940565910847266882) (lf 1117019159478976596) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 123709958062288) (lf 7010555458514021908492) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309861) (lf 8191246169420499304480) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 8560181066288524214332) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1026938369496236084) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 1022425976594284558) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941707) (lf 828740402936217614) (lf 1941707) (lf 1941707))) (node (node (lf 5301723147) (lf 837769595174993974) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796951) (lf 7896125300132025040954) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241820741) (lf 1022424878693253158) (lf 6241820741) (lf 6241820741)) (node (lf 7852564533) (lf 7231970436092025864214) (lf 7852564533) (lf 7852564533))) (node (node (lf 14564139161) (lf 1035945571099918422) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 9298194953222417596492) (lf 16980091067) (lf 16980091067)) (node (lf 6510321749) (lf 6493893502061884063756) (lf 6510321749) (lf 6510321749)) (node (lf 140204243140798) (lf 7969930273233320935450) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 55528894275619) (lf 927836086876094508) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 9371972927815693402198) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280612) (lf 8191201122429109239820) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473717) (lf 7674674287159932289060) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598033) (lf 3539315) (lf 8191291221909447508030) (lf 598033)) (node (lf 8707709974640019669132) (lf 1144040757645852724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439694991) (lf 1022435872735952918) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501005) (lf 8191246159524894654478) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 918836587491065914) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 1144016568389894202) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653084887) (lf 1022420481854636088) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114800375) (lf 7969885235038023893014) (lf 17114800375) (lf 17114800375))) (node (node (lf 761889) (lf 1035953267547095140) (lf 761889) (lf 761889)) (node (lf 140200551866551) (lf 9371909873022863589454) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523604047) (lf 5903651734897633214476) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 7010510433512864399392) (lf 3449251) (lf 3449251))) (node (node (lf 88859811120682653817520134) (lf 9371972904725949218860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 1144037459111051360) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 999876089399181324) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 7674674288259443916838) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384601) (lf 3441023) (lf 972886377337913414) (lf 1384601)) (node (lf 855780697633505422) (lf 9298077847537477845046) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 101553901350691461298487368) (lf 1022439171539320858) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8523735119) (lf 7969687076654419230742) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 1117004866834595916) (lf 12013756563) (lf 12013756563)) (node (lf 12416639145) (lf 1135009369001164858) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1022435875286089788) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 7674566195271317061658) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228128783) (lf 139647037456496) (lf 4228128783) (lf 4228128783)) (node (lf 104465954111648) (lf 117655261069396) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510338129) (lf 7010483400919983849484) (lf 6510338129) (lf 6510338129)) (node (lf 3227925) (lf 8191201133424225517600) (lf 3227925) (lf 3227925))) (node (node (lf 7046832169) (lf 918836583665713204) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1144050653250650224) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498665) (lf 6493947546356924235790) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457357) (lf 8560136023695180660784) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 999900278654992440) (lf 1335429)) (node (lf 12550758539) (lf 1008919572671742004) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 1044959917515800588) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020815994978472) (lf 6789140487533087719438) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5167521805) (lf 117656670355508) (lf 5167521805) (lf 5167521805)) (node (lf 3959873587) (lf 9150611981338590085174) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1022420480512458788) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 8191093041535610290198) (lf 2023603) (lf 2023603))) (node (node (lf 3825410071) (lf 126452897726548) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 9298122895628379537484) (lf 1548349) (lf 1548349)) (node (lf 1117012018962432152) (lf 1022439174492110918) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 114852565098911132447113276) (lf 7969840201240773361690) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15100813465) (lf 9371765739143089799212) (lf 15100813465) (lf 15100813465)) (node (lf 125907840344261) (lf 139646433362004) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709555343520) (lf 8191147079233580695564) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260711) (lf 8560226086891635212320) (lf 3260711) (lf 3260711)))) (node (node (node (lf 122887) (lf 3309929) (lf 972880879779774524) (lf 122887)) (node (lf 97318390243469) (lf 1144031961552699444) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 1044959917650018318) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958059) (lf 846754801445732366) (lf 1958059) (lf 1958059))) (node (node (lf 927820697673220230) (lf 100064618512438) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 65424767508503) (lf 918836586081779770) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232775721031) (lf 124805710577702) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549861) (lf 846759199492243478) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627475) (lf 1117010364392734806) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 1144026463994773580) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 8190993956846249820172) (lf 6241820749) (lf 6241820749)) (node (lf 8523849841) (lf 972862188082102298) (lf 8523849841) (lf 8523849841))) (node (node (lf 10773348923201055662114) (lf 1026915279752036396) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 127007486173379) (lf 1117010363386036310) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705812644037) (lf 855760901188861964) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522871) (lf 7674692301558441803812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205152083657228294) (lf 3187075) (lf 999903577189875774) (lf 9740205152083657228294)) (node (lf 12819243175) (lf 1135043453861691444) (lf 12819243175) (lf 12819243175)) (node (lf 131406606491791) (lf 1044959918186889238) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906676941) (lf 8191327224318187470862) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 963872583764852794) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 8486511182484352008250) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 1022435875017654328) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783975) (lf 8191291199919214952470) (lf 17114783975) (lf 17114783975))) (node (node (lf 499725) (lf 1144039658604183652) (lf 499725) (lf 499725)) (node (lf 12819341489) (lf 1026933972255146062) (lf 12819341489) (lf 12819341489)) (node (lf 123710025162959) (lf 6936669403027247153164) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211529) (lf 7674638256163890004000) (lf 3211529) (lf 3211529))) (node (node (lf 127005875298467) (lf 9298276000423524368428) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352521) (lf 9371981942711529554020) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288167) (lf 5903633721598635327502) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 7969885243834116915238) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 819749699107340332) (lf 8191327260602071187536) (lf 1138699)) (node (lf 1071961176731336846) (lf 1008906378532257846) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901350691461298454544) (lf 1022413883174158368) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 6051252714582900473878) (lf 17114718415) (lf 17114718415))) (node (node (lf 434201) (lf 113258623828046) (lf 434201) (lf 434201)) (node (lf 16711622809) (lf 9372080998813587701818) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769429) (lf 1044959920737026108) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238745) (lf 6936714446720102334490) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4228079639) (lf 1144050653250650119) (lf 4228079639) (lf 4228079639)) (node (lf 13356277955) (lf 1026943867054456916) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 7969714092754625363980) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211543) (lf 7674701306558673305632) (lf 3211543) (lf 3211543))) (node (node (lf 12416524455) (lf 1026922976333217844) (lf 12416524455) (lf 12416524455)) (node (lf 1679563) (lf 1022399588180606988) (lf 1679563) (lf 1679563)) (node (lf 66528037642341) (lf 7305604285601620901902) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211601) (lf 882802290162434096) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 855787289467928636) (lf 1335431)) (node (lf 26941055082509) (lf 117653516222516) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1022407284896333838) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 8191093037137563779086) (lf 892971) (lf 892971))) (node (node (lf 112711552868493) (lf 9060614196) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824099) (lf 9371981917422762115126) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1022431475628900388) (lf 1728707) (lf 1728707)) (node (lf 1108019663920054450) (lf 7010555464011580047382) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 729113) (lf 136348368306260) (lf 729113) (lf 729113)) (node (lf 4094124077) (lf 9298167931624653324364) (lf 4094124077) (lf 4094124077)) (node (lf 14966939803) (lf 1022439175163199568) (lf 14966939803) (lf 14966939803)) (node (lf 16980476092) (lf 7674701303260138422298) (lf 16980476092) (lf 16980476092))) (node (node (lf 2617548835) (lf 8486340038001930223660) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 8412724221582542372950) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811043) (lf 7969822179145682452492) (lf 811043) (lf 811043)) (node (lf 3440941) (lf 1044923081460252704) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1171591) (lf 3506539) (lf 1044938474623041596) (lf 1171591)) (node (lf 130304007577741) (lf 1117015860944044084) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 1022408384944848918) (lf 114912858300615) (lf 114912858300615)) (node (lf 1071986468854513834) (lf 7674701296663068655630) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3288473615) (lf 1035927978779656246) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957911) (lf 927843785336537146) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 1022424879364341808) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 7969849206241004863510) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214813709) (lf 1144031962157006934) (lf 2214813709) (lf 2214813709)) (node (lf 8523341879) (lf 1008919572671791182) (lf 8523341879) (lf 8523341879)) (node (lf 53332690001999) (lf 6124994649384040972300) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523751521) (lf 6493992592248802672672) (lf 8523751521) (lf 8523751521))) (node (node (lf 8412490009117514285188) (lf 1144008871808499756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 9372081014206750490710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705543946405) (lf 882782498953134092) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277113) (lf 855774095328395300) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646727) (lf 3416479) (lf 936856480807256132) (lf 1646727)) (node (lf 16040583345) (lf 837769591886659638) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297806) (lf 1022413882771505178) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906480301) (lf 5903651740395191353366) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 927853682484691020) (lf 14027071633) (lf 14027071633)) (node (lf 31339772813353) (lf 8486529196882861523002) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 855787291548303420) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 1044917583902113814) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020239933452) (lf 1135033558861054054) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12819243169) (lf 1135020364117442638) (lf 12819243169) (lf 12819243169)) (node (lf 17114587351) (lf 693631314603229196) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 6936804522011184791584) (lf 3326217) (lf 3326217))) (node (node (lf 2751782949) (lf 918834384642424884) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 9372063007504822370404) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 7010438366023221690382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342661) (lf 828759094633889840) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597722763) (lf 94566926155820) (lf 8560289163674697580624) (lf 9597722763)) (node (lf 1369155862660448272) (lf 1116992771199762486) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 114912858316945) (lf 1022421579755667488) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584161873) (lf 6936696430122569564182) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838921751) (lf 1008919575289135182) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 9371873843126332932172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297584074776) (lf 1022435875420307518) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521933528) (lf 6936768489915630878746) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375858203) (lf 837764092583641132) (lf 6375858203) (lf 6375858203)) (node (lf 14161600707) (lf 1135030259721961556) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 6936714439023520940044) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375389) (lf 8560145022098342395936) (lf 3375389) (lf 3375389))) (node (node (lf 15637749925) (lf 1135009369000722484) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 1022408384273760268) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 8191048001141289992206) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342673) (lf 1044931877553274928) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597579) (lf 3506533) (lf 882808887232200764) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 136347495596084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963875027697860) (lf 846754801915494414) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 614443) (lf 792711605917188110) (lf 614443) (lf 614443))) (node (node (lf 918828891447050372) (lf 138547525812276) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825639461) (lf 9372062982216054931510) (lf 3825639461) (lf 3825639461)) (node (lf 51133264076869) (lf 1022418281623388198) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566565) (lf 7010591492808599076886) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 139646903238740) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810925) (lf 9150611993433217990732) (lf 68723570810925) (lf 68723570810925)) (node (lf 14094516378) (lf 1044959922616074328) (lf 14094516378) (lf 14094516378)) (node (lf 115457101795695841518534718) (lf 8560145018799807512602) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11476983971) (lf 9371783753541599313964) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 9371954913417183887446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 7231970430594467725324) (lf 1859747) (lf 1859747)) (node (lf 3260721) (lf 792723700545093668) (lf 3260721) (lf 3260721)))) (node (node (node (lf 204807) (lf 3391859) (lf 7674737351848366751806) (lf 204807)) (node (lf 6936768500368374268044) (lf 1117018059967332404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 1022420479572934678) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194605) (lf 8560145012202737745934) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 1035930175722389562) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110882003) (lf 124806381666352) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 7674728322658879438870) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093861901) (lf 123154362925152) (lf 4093861901) (lf 4093861901)) (node (lf 1564855) (lf 1144027563506171982) (lf 1564855) (lf 1564855)) (node (lf 8523620447) (lf 7674521151578461880332) (lf 8523620447) (lf 8523620447)) (node (lf 8121098337) (lf 7674584212968361459744) (lf 8121098337) (lf 8121098337))) (node (node (lf 1368103) (lf 9371909854331165917228) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1035951067114553440) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 8191291194421656813580) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 8560289139485441769508) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3539325) (lf 999906875724759108) (lf 1646725)) (node (lf 12819161231) (lf 7896125297933001785398) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412365) (lf 1022424877887946778) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523751535) (lf 6936669408524805292054) (lf 8523751535) (lf 8523751535))) (node (node (lf 221203) (lf 963882479503720524) (lf 221203) (lf 221203)) (node (lf 11511025036863824265240) (lf 1035930176393625658) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061571222) (lf 1022425979681292348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121032793) (lf 6789122479731647971354) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375612443) (lf 138547391594608) (lf 6375612443) (lf 6375612443)) (node (lf 12416589985) (lf 9372081009808703979598) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 6125039685380314759180) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 8191183119025716002848) (lf 3211535) (lf 3211535))) (node (node (lf 3288670245) (lf 1026920777309929524) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 9298276032309361573990) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 675618015605342222) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 7674692308155511570480) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10403045515) (lf 1116987274648551468) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 9150548930943806783542) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 1022435873407041568) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059))) (node (node (lf 819738705199775878) (lf 1135020364855738446) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105016045559963) (lf 1035940071327039564) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622509721) (lf 1022431477776384068) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531562716496056) (lf 8191147086930162090010) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375858191) (lf 1008900880973856812) (lf 6375858191) (lf 6375858191)) (node (lf 55530505183301) (lf 1117018059967332436) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025179345) (lf 738667310877016076) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522847) (lf 882793494069411872) (lf 3522847) (lf 3522847))) (node (node (lf 3959791659) (lf 1008918473160097844) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140421) (lf 1022420478901846028) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915945) (lf 6936696425724523053070) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424599) (lf 7969840217733447778360) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p30731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c420c84b10821a02405c84910151d76427875c8b8b1b0425b88010b891d664288758a2e3049406a806ca2df0f8c37b516d81ae01b249dc12506d124e649c893b00d91eae3df87aaa2d70ccc5384753809e1d4c40651698ea221243f84951929e25440365167819a01b28b2c12700d944ee0ff831905f144ce24883770769448e16982cb01c2047c08051198cde0fd4395868d0a31226614c8297225120de3389132906b1b3c33487248fff44ec392470d90961ffa21ac43513ea4494528870d0a9a28dc41a8a4f0e7a292241ac43513ea44945288621867a448a21ac62114a2188c21a87230d1a189c28c4621886a44645278655130a07fc3298a050c9a28fc38386271132453c310830f0a3214744318a1f092e04ac3de83810a5e0e5c17c871d20bd1fae06c806c8c431e5440c9119149e292421a8655130a07fc3268a3f0b22194c50286390c4e453c1878091143e087c35283810cf2169221ad119149e19544c281ff0c9a28fc2c88653140a292438386390a6a10d4528865f0e6e28dc2a4854b1456285419a86bd07d220d438f4435a232293c32a898503fe193451f85910ca6281452487070c72459c2a685570ab228dc5158a1508be0fa43108837102e1fac21a91648f8f1f2c3e351678cba459652291638d9e430a8b0c3e50c1d457e13e826c904b20ec4125119a2322944524873d146e45762a6862306861ca288ac707066644528adc48710a5456606580aea2af18c4348851ea2ab0e742e25153860a1a24389515185220ce4186514b87c201b28a4c753009d420e31a820d041e420a3dac8490f69203e40787b990261ee23a5c74b0f2944ee3478304a257048c17850a3864e1c5c38a86290d12428a386c33b225604c489d889b1132452c527870d064a447c8a483ef22a214628a4c9851132281404f9148a2a31a34393913fa2322942386c899113644ac8a58a4f227644fc80c870d209d452e193914b229e18d4182514f8e2a45363438518a25744ac10783fb0a421a548a7512b9132226c895914d229f0cec186514d8c6a0834840512b8d2a0a5c14c912b0a41452e34a8297225a146242ac51b0d2a0c323a2c74510a945260488dc6a25f08248975147841218da8a2d1290c6d219e43387fea28701940348192a2830ecc83f513f865e0824182868f0522278c19b8a510ce21caa880c04f22020b92286c0e1020d142628480690a1944ee89d84e314a214d489ec33d0e5144ee89d8a2b09c629443378543142944ee2718a510a6a1b4489cc33d0e4d138e2718545145614d488844e38a8e0fd450a44dd89c61a3426e48679096219a1f9c3f707e6009a892d125149144de3688722a26b36c40a79018a2670d24392513183e207ac2dd48338e9620cc310512f86760c22896c085025e44ae1fc8026a2530fc41f68026a24f16742cf80268fcf20ec3f3440b8c7e11841f480910815449619d872f149e448e1939121a2420c143448714a24318a438b511f8a62287a88ec5990d5e19342dd511b841209b288cc72f14912006412883b1001445e19c8304a22b0a3c17a5113824203fa887c62b0c46443a888c4910a31443e35785ba9ff319f433b8ff8a21b1244272510b8cda074a884c66d2199441e36682eb0df944164c189890e5e261a881c2e3009e44063db875390721d4a87fc2950d2e039416650fd86de0eda87dc02b03d606640dc4099805208cc04c50f98922146a87bc0ff0db2040287ac07d041618da83fc6d720fd43ce347869509b543c625f84c70d2d174e2cd85d30c6d43be0cc81b4a1db06640db4375807a0dd41f583b4a1d716642ce8392a1d33db41e38f769f0707b40f582409ef33de41e183c11ef53de67c183c91ef1439e3278608888b11141ba83b4a0fb111483e50e587d618da871c03b03de01b2870c1e505bd437e28b8636a1bb080432b83ef0c6d1356032806300a2074c01283b8899f13542678696a1b70f5c21d8488a1b300f41ed806ca1af0bc42fc81b89f1f19e433e8f8ea1ab434404d86570481434e17f8132a1a300a404c478390a21e0a864c03b219143360f590cca19f0d541af835b1fb1433601d819903a5432e01d81ef2193074c007806c8fb3213c3ec50c78d8e430a862c47d00d9430e33883430e4943060d5831d0b5142fe32686af0e2542f617682ef00d942ee38286bf066e1c7a85cc3e500d942de85b870f10a61d2c3de883d05ea187434050b78c26185c85ac68105ea4296420884b0f8142662a590988e8f1c1419a90a521261c7a2d4c52f07021a9404885910b52206c3a387970fca424430f840c8fd3018428547498fd218843a48836a167123c27484b6a16319cc22d448790c61ef2240c48100ca121a840d0810a4142be1018325061142463259090a11b16443538645211942b62cc85b8a1570fbc28f47198ca60fbc38c90a98d0e147a853c6530e2d42963828335025a0c5c0ff82f8a1470cec18250a1970a03c4521509f87be1bda84ec0f70301426e248855521330fd428c50978922155484ac3f50a41424e43287bf90ae1efa848c0910441423e1048304a11b06ac2d4508b87ea124429048358c42219442b8834a1130dbc1ea86ad0729421e4318860a10b02440ab50838a3e420624b8499004d41fe2cd866d03a2177283ec3750779181e369872a886b14dc1f4839d08691816302806b0c0d) (ReplayFast.packedGroup 6 0x1842455243825a0bda769ced302c2393a920c11d01fd48fe24d8840a47b193c1ca523b83fe0be291cc203060945a68b4846aa46f01ec868523587de1462919c3810a5e417a914c6c92451217642e81578ef2055a918c3b308a148be1b98390a45b1b3c3348722a4570cec847486790ce12e2914c5f9244f19b42eb52258d561b242fc864d217e46ec2dd832b05da488e0ce81b4896f1b242fc86f70df2139c17684b70736175c2ed8623221606642dd522186de0ed2401c8031079487e0f8860ea11714142fe86f6875301a4248908b075213ec26d84dd21ef038487b521d87ea486e3398450a4330c84387521787061f24027521587b20f6c37b45b98c0216e2909c6ab237648461f386faa41f0384906c11f01fd482e0c890bca41307f4304520783fa1832902c7910385480e10580ae840f09b4137820703a548063d0874ea3ff0a6c00e8132a3fb06ac3d151fb8e9e1e8413b51558c8645528fcc4750b1947de3168518a3eb192438751f38a1a04a2783cf070dc23cc28f8c0f90eda1d0a8f7c6cb00ce140c37f918b0df547b6357864d0e2147ae03f9158a3d301fc05751e78c4e1c428f2c0e10265478e23a83eb08a1478633891df8d8e1c8a8eeca7501e227828edc283050201b28ecc671226d475e1a191d58ce21ca28e9c6710e4542160c59084903f169425487f9103d47463298710a39f1b4486151cd8ca61c4a8e5c66f226d472633785530e45471e0f981bca3771aac37c428783f61822142c287050a01b28dac0e101fd468e3a787a104f1466e064806ca2231524888519583f6462e3568608a2ab0e042d2513b81aa064a891c1fb0c1943be36390d78cde1c8a229c62d08a543561b783b8a1a71d043a147a38d4e1e8a85bc035238d218e0fa90d690a31c0c85b484f8b3246ea2e2c5930b89212e8d19122909300ac8774847805243522dcc5990b71211636091548b53192c2d445c78b26171a421c68d233520e60a391b4906305148ca482d8522462a40dc7072275205e03c90d285f31c1c17c45a58b22169207cc03101f102a601780a8838b00cc0e241c78066071a0e1c0330385072601981c8874300d41d043a3806a0e8a1cfc035073d0e9e01a83a6874b00d41d2475590c61d523fdc8630ff51f4e41c87d28f1f20e43c7478590721e123f9c83910591e7e41c879e8fbb20e43f947d190721f723e5c8490fa11d9e42487668f5f1f2c3d747a98f961ea23cdc7cb0f351dfe3e5877e9007205c40147f9902e1fe23bec8170ef91de640b87788f4b212c3d247d79096206a3e4c7c90fad20be3e4883090231f2440847f78f921fda3f0c7c90fc1204e409882e8f43204c3d0479190261e423c3c8130f0d002642880088f9f21443e74741909e1d023c5c84f0f151a064238680907b2114340475790861a023aac83d0d01013e3ab804e8e9f1d54027474d8e9e013a3a1c74d009d00263a1800885eb1c1c17a42fd8e0e0bf217bc70705ed0bee38382fa8e1f1c0c387471f8e0a1c7a2d3c5910b4d430632590c0810300dc04051138072444a8acc03722b144ce01e9132a233156488c513d8ce244f287bc03921ed442e01d910a8133034404c51318b3244c287ec03d21f9143601c850ca0fb00f483e4445807a1112876c1eb21d9074e01d81d2877300f41dc43bd807a0ef21dbc03d076d0ed601e83b4877700f41dd41b7805606da04fc029013d026e014809a8347167c0d143798b3a0de22eec59b0bb9040601c8100820700e408141078072041a082c039020902be01b80ae813b00a404e40a18052028207fc03901fd16ee2cc85ba8b7b16642de45db8b36176a2ecc59b0bb1175e2cd85d6836b00ac0da41bd805606f20dcc02b037106ee01581ba872700b41c94391805a0e421cbc02d072d0e560168394873300b41cc45bf8b3216fa21cc037087143ae01690eaa11300b484447418e8200228e3c3c308dd0dde1dc859d06ee1a5a8e2cd330272395a107c633041e083434b91c38926125401351c19f823f541568e948b8f198c2e34439819a10e404051bf8d0a1a2c37b4081810202ba8dec5470a8a2d1210ec645035608728ddc59f0c6606e412145b98d5a427c2dc47019efe168c7a046ff8dfe1a0c38051b990ae163a8dbcdaf02863dca42bc50510ad46d609a81431aad46ce090811f0df546c60a381431b8d46be7a1829f1ebd46b66b391ab82a23dca8d4c5050b1d469e71e9047085e410a8d2cf6d1c0210bc7b751a3807200ec16951a19dd63a040b68e08a33f3c8409c8db690c3218c43090baa33b045488147bd880a23623a5c74b0f79466e34384c30df51e8e2c888190f46169c15185df05aa1be22e9c4370ba51eb63e0884b0f5a0aca41dc6c7106d1e9e3d3879990761e6276dcedd027235826afcedb0272357a112c2250c6d466680d85a32021465e8ca8d6502723b828cac1350286353a8c9c58503252076151881d10761e9a8c8c21d0f2f206c4258796a31f0a7c6fe50a5a14a1a028c6c1ab191d462e17583390595462636584fd0ded461e17586cd0df1461641d881c8ea321243a8804e88df11bc8b4d169009d460e40d884b10b1460608f806c8edb213c3b648578a0e01b241fc857107e1a028bfc4b311e51d964288764932b0c544ca517d93120c544cf517b84ee0b8c8bcc7b50f3945de01b803b04d545d687d8268a2e7)) (q (ReplayFast.packedGroup 6 0x1061e783c51ede3db41d78e7908ee0334700836b008210ec3afc17b1ee91d662d9839488ef0ebc73c83cb1ed60f147b6836f007a0f3c7b783d31eee00041df8c77229607c40fb81fd03f63d1c79e8f591e9a065c15692eb07fa106420884171ace085c23b8e01087e0edc2e492030c6d11de023804d00e21d640e1404187a63ddc1e58f6b078a3db41b783bf072616cc79e85a1079e3dbc02683b7090a17042e880d301b23d1c6b38f4d032e01021d7c3c51eda00f41e58f6b079e3dbc1e98f770002011c1df83af21fa10ac21f8e0125aa0ff420c84771ace452c03881f703f63cf47a6821701521d7c04952d5878a3db41e58f6b14ef0efc97543af877e0f3c7b783c51eda0f2c7b5836f075e139c2c58a768083085c0e28041035d1d6604987590f1929de1e28f6d07a63ddc1e58f6b007a000496a8a7725c6452a53bc3cf1ede0f147b6843f07a63ddc2e885c914ed4b561e28f6d07a63ddc2e483bf079e3dbc2e88489019a29de06c826e875f10ec26b83b4875b01e404d400180023dc41e58f6b078a3db41b783bf072200047b8836b87963dac1e792f0800301341df8121024e39e47ac83ad14ee00047b783c307920f447b68f6b1eee43541d785d10b823d1c15683950b4216cc79e829f032e06c40e380418f161e02000ca77024201841df91ad25d200040908e7914ee4bbc1df84750afe4b547ba8f6b07823db421f92ec80034be48d681211cf229dc977842b075a03740938f5900c2019c02683bf1e7a0a7c97b804108ea141c7b9860d106a4bec2538f6b0722007c1b5836f013a3db410881b30f02009400052fb96d22db43998b66a5f346b40908e7914ee4bbc03083bf0b424be4974c48b1cf210647b583c125d23db297cc0670a0e183a020c1271eb23cf414f81211cf229dc9778067009a0efc97b857f0a0e01047ba860d0f1a12d43c18f6d036217440cb8f46a5ef46b40908e7914ee4bbc1d6806100ce0efc97b848b077e10643048f6b1ee620d42538b8316de1cdc5be52f78a121bbc2458419083616fa020c1211cf229dc97781271eb2019c02683bf0afe141c7ba860d096a17047b685d11e8e000e1568197038d00063ec8001000617041d34003809601043b6874101f2065c15292f68003012c0268001000606c43c087d90eda0e9c07c85c1054a0ab497bc1d31e8d4bd61b790d50bf20e52977d0e925d310ec977475f8eb21d7a53bc3ad024e3d640908e79077e120c7b792e91ed60f341e08f771eda0eec2e485d10b9a3d1c16882ad00c212242bf85071ee61ca42538a7714f61ccc53a52f380c21212974c3ad09063dbc03083bf090a0eb49788483877e0f0c1e48f6d24423daa1d6c061077e13fc97483ad09063dbc1e183c91eda3dac975c36f07214ba69758f6b25d24bc67b7841923594bbe21f92ed1ee94ba6977850300ce0efc1e183d11eda4ba47bb52efa5d63dac25581211cf203740938f59009601341df92ef1ede0f0c1e88f6d1eee0dbc87e83950ba216842d98f471e7a0ab40cb829f01f206c43c38772a5df13fc03083bf09114bb60bd8e00a5d713fc281806100ce0efc1e683c107923ddc7b68f6f09124ba61d9860c875b0efc1d6848b1edd0eb61df83c307923db41d683911ed502a603880a8a5cf13340bd8e78a5cb1bd41b352e383fa07ec1b352e18b560e5296fc5af07294b7603b80c7015d4b6e349868b059d4b660f981b8a5af1b34165514b805a452a96ac5b307314b4e24884dea5a30a3c42852cf816e02d47a7446d818602e46fd446788ce011c23652cd879e3462965cd0b195a170c68f52c985760412963d1c309bd43561ea90d4a58b065c0d652c3845e06da960c2a119354afe1ca841ea57b0c9c89752bb824a142c95cc06503254ade5c78b2f149a2f4c86089cca56b0c9c94982030d120c2a8cdd19b04d94ace06780a0a5630474082515184124542957c66b039e1772956c66b0c6d4aae06380a0a55305b470052a78c520c2a933c6a124cd4a961a48209106e1a3c186430785220ce418351f5864647d2951c48f097147d635091f4a54316443528840a53f28d45dd81ab138149261a49248a53b4a745b384ef175d4a7627684e917154a6e0e882d2a533038408042b385160aca1a3c6d3068e1c9294bc6550e254a561488696a5271954948c32b0e254a1e35492871439445e1489116a51f03c4526528d8cd61b541d985d6a5170a4419c908ea51306ac35385a6a50f1a9451e52858e622dca941c32524714a0636990c2a4ff0bac35586faa4fb185c387527b8402091293cc20104d949de10086368feb0c0434b47a18f421fd293ac7311469492e39387290d1e492a939c6d50d2d48c63359230a4c71a8c3249262a4e30cbc393526f8d8e1c9a936c077004d12de35684b6a4d70cec13e8364a4331a8c90c52698cce42ea933c6470e1d12e607b84eb0971495e1479256a4cb03dc1ce84bca4c70c7c38752618b261b0c4204be78e621cec5f3525f86622ba25e1cbc324bb1cec3968bc697872f9c3988bc2a4b71d54429525980d6019c2894ae595ca2b42401c8030971495e14589f2a4ab18d41225253851e0bda928c12102092b9639d8ae4a49f493c525831315cd493e190831b13e5493603180670325492e3178304a49319c410487fea48f491c190831d1395491e5258323130545e68bc8278a48b) (ReplayFast.packedGroup 6 0x93412c863694370efc03287cd14360ff404d53bd81a6104c03e809ca77716c487d53b98242132408053b78e9e1ee416f53b58f22071a9d9c4d101ca04029d8c4470101444e0709112a75f112c1da47e980ca1fa29d6c1d7032e06c29d5c1fd03ea16ea9d4c44b23d14e9e1ea844b244142e606c90b8a74b1abc0dc52918caa1a1494853978c6616642cf82470136018c0689396a74712cc62753a180fe449a123c633048d4e7e01c803b25b54dfe9c98c8b0542331a5bdc0b51851091e12392d904892cae2f48b7a9647166c591937f07022cac592c5e116492c8e2f785e316460e045c25391a722341c1e48d18a58b0a84962539d857a074a9cdc02b0052091a9ccc6330b32167c9cbc1b904814b662cc859f25b12ebe1ef8394890716642cd8baf09062e8a9cac2ad13b14e4e14e829f191d4e461e883cd19fd31760a2813518b94e3e05d80c3180d4e365b28b68a71705140a18bfea713004c028809aa70f4dec120536587b24d929c2c12707b2144a9c1cc79026a317a9c0c7790f894dfe2cc859b17162e1e5bf85e1170d4df60599148a16f10b485b537b8b32167c9a9537997762ee42f78bbe9777178c2f48bbaa6ef316414f8c52a6eb168c63c53738fa61dc29b8c0350062310a5b2c5990b362d942f18b62a6df1a2c348859b0b3a138426f843b076d4db69b686df0dc2333a9b6ccd10dc6347a9b3d36326cd207e2cc859f03ee06e2321c6430702207a9b5c44325b94da62cc859d07294d9e63e857518fd4d962cd859d098a0ee29b1c5790af6344a9b0c2ad18654d7e64d829f19a14d7643287bf05ed4d6e690814719094d660a3814318154d5e64585a3199548060e9826884eb480413a53559a3219f4661516f8d161a141f2916ea42b1a2c34292149683151c5a0535383ea06e29a8c6a70b460a8a68ecc71053e31aa687cd0f1a3a12cc626534f828e34829a6c5990b364d2e03480670c114d261f2934781b212223a9c75309e143863a787b921c14d16311862904d94d0e1e2836d09460e8c27a87d110194d0632890aca67f0f64287533d86de0e5299dc7d310194ce61fa8456a66f07bc0e953358ba2175437b533381a24342998c297041a0c12997cc5b02722ff2996c5bf03ee42b2976c69925d94cae6d38fb3042e3f92994c0cf08494c9e7058e8302f23dd2992c3ef0a394c8e0fa81bca64300840dc531f8d9a0b32422c59310894c760bc8dfea637047408053198d2a1454841830ca62f1b4439353158d564742989c0f71d054c4608f8104a4df0cf4937530f8922136a986c3b30daa136a985c327222d4c262a490f8a60f152491a527f8d9a49fa982c55321dd427e1cc83e1213d4c0e2a68722a60307dc0de52ff87c20e6297ec5f90df94be60ff82f4a13b0cdc84e52f78a92136a977c77d03014bb62f785a4a5d717842d240e381c60394973519381ae464a974d2e907214b9e37786e90d2d06b614f81ac86eb0ee41da837525594b9607280e30d2d4b8603b80c721a2026c96e83eb0ce61d7a901c66d04d146ae010811d039a03fa23bc12108ed43a6251842981ba03ca210c4290c4e1082873c5c3038943961ca83910c9e43927b6c78b0385173605f8742889b172422683b68997173426583b8835306a41c34f6b8fc21dd250dc4a306da0e0a22cc29f0946286a229c45308b114460338510975703642454a7781a612221ddc3db077522ce311862d08491ef63de84ef09da26aa3dec9b309d226f23afc65724ed14960928510890717845d5443d80d6018c24444378dea1832208c3c70ea10dae36b866d03a21762168c413083618da164c2d10d1e0b22020c11701ba12cc07c4001877e46ac7a6836b01b23dbc1e183c91eda3dac1b78391077e01047b891ab1e9a0dac06c8f6f07923dac1e88f7707863db41b7800125c203442128375098a1632000d1ab1e9a0dac06c8f6f07863db40208f7100020efc20884c50a1510468d58f4d06d603647b780cb1c020f0c7b680411ee23dd420892e7090510467ba91ab1e9a0dac06c8f6f07923dac0658e0107a23ddc1e18f6d00823dc41f584570b924b9c86a436ba3563d3400083bf06d63dac1e683c107923ddc7b68f6f03f6436401484110a4a122421e843f086e109c31490e70ba209c2292c41100020dac7b583c11eda0f347bb91ab1e9a07ec86c801107923dbc0208f71077e11d42bf83b5098248d2208c00106d63dac1e08f6d079a3ddc8d58f4d03f643640148d670ebe1ef47b9436ba3563d34000802d06d63dbc1e183d11eda3ddc0fd90d886d700b48d58f4d00020efc20881fb00da00ec7a383bf00823dc400c92df007239e47b980010722105c1b5850b0a261b2c38886f505a23d6415688af007600e416a82ad05a222cc29288c286d700dc700803906d639e2208c0411ee200041df90e906de29dc20892e9098a130428c51ab877e46ac6b392eb25ca3db41e08f6b07863dbc20c80d304e600041c880192406452a972d1ab1ace01047b892e5098a13347ba8e7925da46ac6b392eb000200a497752e5a356359c975827300823dc400083bf25ca143a976c0c725d94bc614a82f0a5df43640fe827306cd4bae1df8f7721d20f441e68f6f1ed6106497552e98a1611d41da52e381ce1a5a96ac5b10371480e0fe83668ebf129c7b94477899a04021d7c2c1056e1a5a1b5c57f0ebd))) (q (q (ReplayFast.packedGroup 6 0x4f0a2e5c50f024a3d2c21bc1471fc50afe2e5860c83c705947a541c186da013402481c121d2128c2d087690fa60e1a0e0c4b3009a012487484a30ec61da43b587d90fa6204427884f50dba4ffa0d4c1431e95025e04b82bf03aa00840118cb5086e06a47f381e303ba3e747e081b503724d040e9910b0ca248a410082f1048a18dc0348415072106a604b8fdd057e4fec74a804d03aa008401188631fc212cc0d485a10bda074c7e081d71f3a1d647ed836d09460e1c3e687d90eda0e8c0e080408fa34cec27845eda7f63a540ea82bf24521f420d4d3fb1d2a0754010802303723e740eb8fc103a617040d485ec90c7049c37a82f083530db402684b307461f6c3b287cf035110de04b82bf27f63a540ea80210d0610dc37887d185e2048c2eac7d11e9510de0ea8fe703ba3f040e9910b0bad025e0ea8021086e17547f381e31f3a025c35681b8812f075401085d51fce078c7ce9207036a06e49a0865104020f549fb8245012e4f6a2ead207086e0afc0ea800d00421bac1ed86f10dea4bc47e081d71f3a218c9fd8e95003600540068021004632d41db83b92386137c34b844b01ce175470c52f18ba2074a903c2ef086d17560b68ef6886f10dc15f93fb1d2a075400692071e96048c86792f10baa3f040ee8fe721b203240bc8e188bab4fec74a81d5004232d40e985d52809481e9fd87d11d2912561eb843b076910de24a82bf27f60754343868905e201a4030812301d63d2c90393fb1d2a10dc0119385a75e4fe470c52078d0e1a0c9fd84df27f24ea470c47d182864fa46c24495a7f63a540ea8015001a049c1ec938500da143c0c884c51e9610de0b28fe4857f006c00a800d0042008c65a8295092a3e740eb81e31f823f9c15f84370ba20f6c2da91c30d2e1bc490344379fba12547ce81d71f820afc0f18fe7052a0a949fd8e95009a01240ea80db003600540068021004632d49d283e727da12ac8e180f90d2e1dc496f87d11fb60db41d185c1086d4e967ee93a51fc14ffe02681d506da0e7c1d183830b82117c30583e51fbd4e9606d93fb1d2a0a9402484b301f21dbc3e78765092a3e740eb8fc105723f6415f81e31fce0a549d28fdb06da06a6026804921d2128c0d453a5a7f63a540118cb507c20e542d794048bdb3f6c2dbc3e10729125615293fb1d2a012406d8023092a1b5c15f86d91f8207747f393ed1fc216d47ee84b301f21dbc3e785b68bd71d647ed45b7809a075401081b90b4216cc7ed836d281116d61ed83b8892b0a5415293fb1d2a01240ea80db004232d424a8fe703ba3f0415c8fd927fe1a5c0dc86ad274a16dc7ed85b5095603e43b887d1281a17ac0be8fe48bd712ac7f3804d098a3f741b683a30bda17ac1b2858121862f0c5f2540d8eea2044255804d00923f847f1849f280f1b7c27a45b5996a0a5424a93ff0d2e00840ea81b90b6e3f6c2d086ad1fce07747e082b91fb20a949fd8e95009a012406d801b280e3f84a068fdd0b6a03e4258816302f23f947a58e190192174e22580ae8b6b00840ea81b90b6e3f6c2d085b5036a0134011876f0f9e3f8c24f838b07fe10147ef8d8507ae08a41dc85d3076950361b684b301f21dbca05c7cf2813128c1c354079fb2049c284850f07c60f647ef8fdd06da501c3b787cf070a0ffc7f1540781f212d40b18fe50b023d2a9ffcfe703ba3f0415c8fd927f64ffc74a5341836a4d040dc4495852a4fec74a81d5004232d40dc84950b62501634b93ff81d205bc77b53ed824e1bd41f3850e892b32d414a81d5004206e42d88697092a03a477b82e9219e4fb47a553fb83aa32d49ff94051faa0af41608fc103ba075c7f393fb1f3950169ff8cb503b607840f48fc11f3a3f9c1639406a7ff038477b81d5281e3f5408f82f1280a3f6ca0590cf281203249ff540983aa005401093db22960f547f381e303ba3e747e081b92452074aa02ccb503aa503c7ea811f280a3f8417886dd009a01242519409281a13d2a04d4151fba503c7ea811f03aa50247a58cb5280a3f840708ef7009a011400d8015001a20343ee81391b0a033c9e1809b21b20f5c1fe8fe71fbe19dc2ba8470a82b503c7ea811f03aa50247a58cb5280a3f8425182f10dba038477b804d0092006c1b6940d09ea20243e7813907063614a09c3fd2823033c04d540f83d23f9c0ea802103b63f040e981e11f3a32d42e79406a81b12ac082540b826a3d2aa04c0e1026a3bdaa03d3bb25c9501617886ed0de64b929f8d3f11c31500e06790d0a80302bc70c53ff82e638629fec3fd0802026c6c253fb80424b5497253f982c2056c74a80e11ded4fde1b783d507214fd61e1839ea7e707f403653f184be3f629f7d2e502014fb60ac815d1d2a4b247ec53eb87b20ed29f4ccb502c24f9e9708e18a7cb01dc063809aa7c7106404d53e1896a0e7a9efc1f721b14f7603c8846882300d420853db801a005403653d98016004c03653d780c2019428953d586e20e4a9e9c3e3087613141da53d18d961b241dc5217806a0db490b53cf83fa182a9e6c47b10ad4f2e33585d8901f0f8c09084c90a1513e627c880f05c91d661f08758909307ac42453c986da170c1d0409380e2100404953c782424a629e2c0c721a14f0e01480cf00d94f061e0836d073e0e0c3e787daa77f19bc39551cb87d6486a2adc55b239509661b98396849b) (ReplayFast.packedGroup 6 0x1f3c1c585a10b4606e47ce476d80621db449d8f4a8edb030c3b6493b80621f4c3a9855f03251f4e65a8295817e0a522eac4370baa3d2a3b6c5770ea517563e984ab1d2a13d67f1803103523f9c0e08fe107a611ac04b80db003600540108cb5094205446c292e12786033c70c812321a2026c7ea86e509ea201c406876d229203e405c82a50baa3f7c88584130ebd1f4e74a803103523f9c0e08fe107a611ac04b801b00460ed421587d312761d443f88a1b1fca10ec9d78fdf1c324fe47a58fe302a215ac6c2941308d1286e0e08fe108d6036c00a800d096205940bd817d01f23d2c70c8fd90192097c2ea806c92771f4c0e08fe108d6036c00a800d004602c40c485eb00da3d2c7f284b102f605f407c8e191fb2097c2ea47d3804600c40d48fe703823f841e9846b012e005400687710eea452440880b100da17ac7f284b1086e3d2c0918fd50dca172c27a45eb876a10ec9d78fdf017238622d6c01b02ca4fe47f28e1906eb110c06680ae8383070423581a91fce025c00a800d024a0dd47ef83d1089a3a5401885ad1fba17ac7f285810fa64f0c0368d85016203242e68e190eba1fb621780a88fa7049495c45eb8b5a3f742268e95006206a47f383751fbe0f44092846b012e32d425a842d0bd60f7c7ed836d073e1f643a185cd052b02e414a45eb802a003403680c902f638622d6c44d1d2a049400a800d07b201b40648e190b5a05ec7f245ad87b2049426285810a1511ae0858e9501c23bdc23581391b090dd61f1837488d7042c74a81151faa045c7f081131e96010c025810903523f9c00d80150042033c9e183d907be0f8c7ee8fdb1fbe16b4a0985eb0fb21fb433b846a8bd70db49e483a11f8217049ce45d5823a048c8e045d3853e0b922e7c43f015d06a60d481c10492005416b8fe10b9712847f142d787ce17b20e0cf4b026a050c77b8d8501c24fa474a41a983820b5c74a85d50352172c124cd8502a23f8a11fc23f0c5209222e5c01b019e4344100884685af00540708ef7026a04e47a58d85023a4f0a0e0c065077e0f6c1f283e707c23f747ef8fe11fb6045c0e082d71d2907061f38fe107c23f6c1ed8fdd06da0f947ef83bf00ca006c25981c10fb24fd42d6c42b085e500216bc097003632d40708ef702723614970809b1c320ff416b41a98352133e74a844d81c23bdc09e8fe285af02e490b4295a7ce36120f1ce190ba63f920d4c023052a3f741ed82d71fb606a41e583c91fc23f7c9e98fe503c60dd609280d727b506a614a8fdd05ae3f6c1ed810b0062025c00a80210352113403080b10ea21d6c1ba8f4b2786035c0648d851fbe386404982110369113600690d9024a3d2c1bac3db004605947f284c5270906a614a8fdd05ae3f6c1ed80211fc2128c99085a1036a06a47ea844d0b5a168425183db0216036c00d8023196a133c1c587cd0f9e1f243b688090ed643a493d822901360dd425580f905b213d2267c3db0062025c00d83fd013636142008fdf090a10ec21f8fe51c32159425880b30ea51136251810b0062025c00a80b1009e1f24267838a835300840da85a107b6042c0188097002a113402787c907160ff40d484cf8baa01849e180d71b0a10047ef41a98036003486c809b024606a46c2444d87b600340118cb5016243640918f4b0176030c05a8d851fbe3864114843f089a0b4424242958046133c14a8fe10bd60296259810b0062025c00d802106da128c0dc85a1070e1f343e787d90e9a0e7c058842b014a500214ac4cf052a00841f382d71fb6173c2e581b88b9f03d400a800d016201b409381251faa47047a582ab016a4fc22e5c5a106da0f9c152810b006203d404b80210e86013c3ec87c9070a0ff42e593db0b9e074c8e086f50a2606442ea45cf87ce17042fc83a30956143a2e5c3e7054a03d403081271faa470415581d31fb2170412f83a11c3210ac21784851fbd133e1e082d71fb50a560858031012e0a547f083e705ae3f6c1b684cf096a3f942e5804f0f924c842d08387094e3f8a2e5c01b002a0034058806d024a3d2c06180b51fbe386422180ae899f133c1f38031012e036c00a800d01f21dc48a480b1127601b2267c3e70062025c06d812727b64fb405884ab23e10b6e07c8f6b07450b5e0118758852b008401182db0bd507060858031012e006c1f283e11fbe3f6c2e68a1b1b09025e01081d5009a4fec74a80971faa07840f48f9d1fce0a541ed83e707c23f747f08fdb03820b5c16dc1b90b42173a14ac0971faa07a47f381e11f3a076c7e081d50042008c65a87591fb606e496a85a105b6074c14a84cf0fa64b9c34b86d90b951f4e04b8fd503b63f049fd8e95196a1a3407490ff1dee097c3b1c16d1c31133e0ea80971faa076c7e0802103a60a5415281e91fce4fec74a804d003600540068023196a3f842e78fdd0b6a470c36c84cf09bd173e251836d00824dcc1c342db8046025c7ea81e11f3a07a47f387591fb6076c7e093fb1d2a01242e085d11fba173c7f081c109660b6c9a145cf812e3f540f08f9d03d23f9c0ed8fc1004207540dc85f90b9e4b549fd8e95196a1d8c28781251e96481c34b80e90fa5481e9fd8e9501ce1f4e0ac8ef68ec7025c7ea81e91fce07847ce802103aa06e42d692d5036a4fec74a801b002a003465a91c304021a5c12280e71dee05647a585ed824a)) (q (ReplayFast.packedGroup 6 0x481e20c93f6814b034c052414182823aba85cc1fb2171021604280830c6d4816758913182d2375421f91e88f13035c24545fba40e013403c846781a64f8a026d3f7077e4cf42d09207083a0ff41b78eab079e3ab41e88eb325be4814744803d009a496c73b812505ae44c49d586030bf607ec7488e9d0a260edc74a8197053e157c21581b10f1219f4233525b828e3aba8f8d1f11ced485e0a88d3888cf1fdc2335205a40a481e69c81511d5d48161b783bf07221d6420c8eb307a23aaa8f8c14b1d5d474e840916d825e009a3e8c11d22d90e0e3e88382880f0fa420351c1a4320a2c92d4fc18d0e1a3437d426f87ae0eda133c26f0c5e099a2e0c6cd0ba913de27b8fc10b822dda2e5c33f059917062e585c116f143a628e851f092215722e5c5cb07de43a42ac91c10a3e20ac338834321d2156459b83ef0fda20445b09143249a470c55d87d306360ed441a928116e229bc103839d01ee0d7475451c38ce20d0c104826d06ba1ffa8e0c68d218543a61f785190d1a474a727ce4f0966391a867c73317893f0627b8fc0a19742743bf886b217542f620d906980f2455c87a44f989f2107a7f0c29106724a0a408c11d102204047eec4990a313f5691e84249f8314c47cec0f1147113de29384f69ed70a4419c85d4943718ec975493b8b3a16640348394905703248f44811823a4ecc94c851e89ef14ac27b47ed8922155c28c47d3803e008c24b81330a3d1dce34482cc89ef1dcc27b8b948ee72e34863873f17211da6067876380f243422f5c1511b61175617582cc8b9714cc2988afa8b831cbc5b945ad9c9e41bc217906889f3195c868842089ef1cdc5c644f38d1a1a1c37b44cf873a178c2e2446b87920db421693e0886f047c15d80fe852b452440684f683670e449fb837108a106a603580670a15029620c809c812f133c08581a909560294033806b00460a547f0850f086e025c9e88fdd096a3f941b485812499025e21b8fd5035212ac052806b00ce0a547f0850f0dba03d404b81b303e207dc7e091c11f3a065c14f82e11eda1ec20d9c1a90956029403580231fce11ac20881eb1f3a13cc0d484ab052a3f8421b8fe708d60294011806b082207ac27c80470b5a3bdc7ce83b90b823f54033850f0dba018c04b801b0bee20ac3c1829f036604e410890d11b0916b67ce80a500d6008c1dc85c11faa019c28786dd012e32d41d29089053e3f6c2d185f7105e1eec17244f98046029403581a9095611ac7f382951fc2019c27c83d1079a3f7c9748fda89f30294011806b035212ac235841103d63e741dc85c11fce019c14a8fe10a1e1b7401880970e9e204c2fb84f38b42168c1ca8fda88d710dc0d484ab052a3f847ee84b51fca029403580670a1616041b44437835212ac052806b00ce0a547f0850f00c6005400690bc88230ed49e583b8874b03a49714295835212ac01880a500d6025c01184b309623f747f283b508224ebc215843b1c323f7c1e782951dee1d443f880a527f20e947a54295835212c47f284b31fba008c052806b09564ebc3b141a98b5a3d2c0d482951fa906a62358fe1022216b47a580f5014a025c06d82d5035203e48e0924d03d607c42af8f9d1fce0f4c37285cb053e13e20d4c1a90eea20442358fe102223f9437185650b9613ca0d4c1a90b5a3d2c052806700c610da235c5ad1e9606a42c2924d01490a5686780a503de3f040fa8f9d032e025c1588295240a1dca14ac0db021603e20d4cfdf021606a20e0c2290c6d06a60e081a9017e02e46c292dd1c31078e21693f4835307042d68f4b00620294031809701b6006c0f181a903de07ac0f880af1faa3e747f38e19053e0f440bd91491fca1da40798fe3094249342c08fe083c71dc404b85d52292078c7ed41a99f8216b47a580f501b606a407c41e3814a01ac01183d107863f9c7ee83b70bf616da0e0c031014a025c01181c10f0a1f4c2ea91491fb60f447f381f103ee07f47e08f9d1faa065c14f81b10b4216da0e0ccb50ee20a5406d80f90856070477b80e901ce11aa0e0c031014a018c04b801b02da078c70c8fdd07860e2c0e0446b885616b47a5803101ea029404b802301d611ac3a887f1074b3f8c1d281511b090e9603183ad249a0ff42af8468838303d41d285c103823f048e085c303fa3f9a0e0c2a500ce018c03590cb04be07022d6c03101ea0294031809701b6006c011810d02b23bdc07480e70b5a3f7c061846b22921d0c3b887d901f205940b193f91fca3f6470c825f015e4ea47e091c108563f740fe85eb07491db60cb81c28ec30b4404d45eb8b863f9a2eac3c9229113d61ec806c89970e8421592dc88d70efc1e883c31fce3f7465a83c9079e3f6c7f092df09961a5a226cbbb2141078e0b8816d03c5029622680a4886f160c0c944118bd60f5c7ef80bf0172361470c844b25b90e2e3f0804e83833f641558fd48353470415890ce814b3a540d48fe703823f84235809707163f7425984371e9602947ed84f50162033c06480d70822361470c8fdf0ec21fb2052c1c11fc212cc0d48fe707a611ac251836d014a3e742d183870f9e2024a0344f5803613d47ef93e3049113d60d48fe703823f8423585d500d213d22eac3d3012e172c3b6438b9d2a006c2ea806507ae0f547ef8fdb27fa1f4c0e08fe1094600c40d48fe707a611ac04b80210e9a) (ReplayFast.packedGroup 6 0x3240575483a90627faa4bc63507f20fec9cd8026a92b18b4a4a5483946a118450752a3813e506c03e851e9037456c40d47fd851e4a8c24794830ff9525624885570a41524e58c8bbd218228ea9dfc559277d3d367a68e9702c2386aa48c4eb1b85520e38387bf29052d062a28b40a91f1a1c27251478ce2451a097c131025e449aa46c6d12917155c39350d78ab2435aa44c6850e25521e2ab9136a90b0c0c31b54838c3a20faa40ce3b1d7205847b9542d829e351a93bd39d07ce50b23a4c655252249da1ccc3df0731101e3a48406a8ff00b401585bea8fb0fbc2125455884a5154213547b8c621a5a428c28f0d422142360c3d3052919fe24786c08c3b187433f82f4a8f30fd428e4851891e21421c2c5a307094cb6356932ca8ef04e46b8547581e22282a39c3cb052951c64e385e1139151be36485d6a8db05b472848518d8a2142a35c03b007a1772a34c63504854b4635c92d0a8cf1fc43e583848d83164c360546587ea152c28e540187ea152ca00521b874a04ca41ec3ef24351fe62518f908b4b19142d244a989521fe441e546389221a5a987c549261d518627f8128a8bf19cc1fa8636a5db0e04976545d83a20b2aa0cc36b283241fa90dc4750a96486aa2dc069285b019c307542b840250b4a15910904811b063608840a8b315341a54f9987be0e42303cf991c1a05ec742434b8ce20d2c3035457803e008c099545386e6514aa2ac47d0729514e1f083908937126c3aa54519ea2387c0b08e98843f0244325821ea89f36940a18f649ebf39fc0bd8e069d4737fc73b817b1ecd10de07084369c63053c0a88f649c533824740817b1f2917ee71485fb1d6138a60b281611c61374e6e98f5f1cea05ec6fe4dd39c523a8c0b48dd2a89b35cc692817b1a653a7e0ac8e9ea89705a46e8544984120c225f2cbe517b72f442f18bdaa88f17bc5ef54458d1a148220ecefd0272363220ac415083a18daa21d0f5013551063aa8818a87f034405054358c4618b420f437186e20e5a8dbd435028e46daa1ec5f90d921762a1dce2f1eca05847575439a65a507c1c85437809e1fdc23445bb8d5a17e491485bb0b7a0f541b7864f072146de09e8edca35b46dc0a391aca86b3d4409a8efc9e133c2409c8d98a867034c3b154318bc22f8a990c2692642099a901c1d124054a6e36b929aa85f17a45e7542d848a4f94133542b848a4f9493c485590aa18d428e46db8d1a18b433685190a921b6aa14c6950602147aa13c5990c6e0fd41f783fb07f250941c888490b7d5096134915904e1443e357864d283e448c9c2910ea847007c05754218c1a16ea15fc849057e443aa0fd32d00d60f840da85baa83b18fc10f532d8b7e4cb40da541b80f2027aa0cc1fd07b6183aa0bc72d0e5e2e2aa0ac33114f547662a891d8a8272c0c04889b2a81f190434f85a6a81b0fec0135407892e0fe428c54058cae109a862c47f2189500634a851885fb1efc17e53ff840609029fec65513614fee3638724a7f341fc1b583db07694c1e2489306a7eb1c5c38a86230d061c928a7c7170c4e453a9f8c091063a35da9f4c6550406454a9f3c28d0626490a97cc28d06224be29f1c6a70f861f048c287a50b4e1b841514b2b8bde2caa1c1c3cb07054e66312939889731b1425c50858a5242121bbc03d06ed432e2a290caa72f18949cb509d8a8a4272951c6c5254547be03491ee909f189442753d1851e4f423e8c0390fa14f261e693c8857f07c415f40938172024a3e9c3f90fa54b160eb92c4a1cf077487341ad83c206b297ac3e125e9422e364908aa3f3152c8fc526b864a49aa1d4c54b07512f9e39e8be69d4f07dc75353e187ca448a96ac1f725a9203e2bf880e90c707f443152f183e24bc2976c63b25d9091e3128246908b199442252df87c24b7a957c6d7255d02a605980a8a3eb14c48fa52c383e64b0a967c0b9259d11b6062846ca593047c96452698a8e49a22e3c6bb0b8d20b6366882ca78b01dc9e2533d87aa4cf29e9c3df26d148861ea9220a1fb0f5487e50ed805643b29e8c1ff06660bd2714c16102ca38a29d5c32b0e2d4e9636b85dca73b0f9c289516583f245929c2c1f303694dce1f2934983f6183a9a1c3cf018a1d0a9a0c0d301414cee33992dca64319cc8f441af832e06ba974c6ad0b754ae6066844323d148163138456a26313f426e4ea78b6606e2262c0d10ec5105e317863508b5013620b804d1d4e0f2475583cb1d5a13142c28e770afe3ac406685fa882f013475383c91d560f2c75684c50b0a39dc2bf8eb1082e397c1e091311d51131695c84171cbe013475383cb1d5a0f0475483c91d560efc289850900c2049426292051ced4ae60268ea707923aac1df92b925d24bae0308488a5d3013475383cd1d660f2c75692b90dea0f24755934906d24b8e06b8192a573013475383c11d520f24755843b087e3ac46ea92b902d239da95cc04d1d4e0f2475580d707963ab492dc1250325464e0929192882f04f4757404d809a3aa41e18eab078a3ab420b858524b639da8f8c6230c5e09022fdc1691ba916ae1b88390882f013475483c71d660f0c75583bf0bf6105c2d583988bf7013475483c31d560f1475683bf0bf647c2903c6cb09c947c624587e9213612022fdc04d1d520f0c75584191a723abc8f8871709ed013602685fb1cbe481c0a0c1411a71)))) (q (q (q (ReplayFast.packedGroup 6 0x171415f873f05ba4a3a2e2c2dd0b8a03c45294bbfa3623e540a88d728b8b17145df927183020b740788a08977f456c16e87c3230a03c452692ed277d17168f6818105ba1ae41478707061e453c38b85490caa49c49f183310b8a123c5df8313277d1ff629c87fca2bb15348ae871115061a0c3169302900b191c387880510a544de3119136a5a30c4c18b8988a4e30c5c4d245c585ba2e9c4df85c5145d28b639387290d06188c389418181e20602402c48722b51dfe33c8cb28303060439d82bf0efe14c418d92708eff060439c82dd149906063bf8805057e4b448e78a2d066204b40c58180a5a31dfc40282bf09de1b74a4e90a70a12149c198818b20920d447c84805a7ee1dfe16e8a530972429c29a830f0ffa28bc98382bf0e7e293225cc3ef0ca62a0a0c0c48f097203dc29c88050efe0602938c69b0a9a48d4246868d24e24b423fec3310d361ae43fe541f8a5e28229fec31113a54bce03492f2a7ef15348eb44b98a7212e29dfd1ed14814e06326947e935302444d45243825a456c9c090848e971d2c848440787d2101a8adc28f0662490a7b8cf7102c238e2879c6d10d2e1394879812125ca03fa59cc6d5277d1a662768b6a8b8b1a6414782d903564be418885c50f811a06096908485bb1ccc16e872d22b62e3216ec2dd0e662ce434093e3862e0c4c4c14b398e661cd459c9273857e2dca913c20104812ce616e87330e2a2ce434390990e2e489c9fe4b39a7a21f1c43587c10f4a0b7485f873506660a3c9f182d90d3a49cc15193f7229e152c9138b38a7c71ccc39a86b9146a453c2a5854927c54fde15f8b6e908319cc93c42dd85ba210439693e98e662e3259cc73303562df216ec73305ba1a6434e8913a3da28f216ec32b05ba123439a8841061e0a3c4898a19135a4f449398a0ba3da2dba489c841061e1ae4147909923da244ca558b3892270a3ca558a0a85bb0c3c399884123da2df448989b105ba28729f1ca290a82284a59cc841061e0a3c4d38b3924e64f429dfc3b309c949ce0d5864527c521064208735057d443e3338a1290831cb4887869b061e0ccc35c828f0e0e47b4913909928ca123409582f70e661f04420859101e228f2913c7330d720a3c07894ab1425479e28d851d0d0e479a2a0c6670a821c7a8afc54b0b19456e396910ea29b08c41b45119840209aa0abc1570f89443e39990b581e2292a118c06300c20bc2111c223046218da254c591070212a21c6c64f22520e340134f9d8daa137a1c6c38d083d0ace16c82b297875254a434bbf8d361644a1542bfa16a0afc1a194ae9777166c9394a83a29a1c4253ec313147129ae2ac83f5288a435a428d15b0e1d17163d282a2857f171415f86211f3a1ce43d446b78ce2457a15fc5c5219e0c9c9f490b50b8a433c19386dd24561a248e682bf15911ad63148712857f1abc19393310c9a507c104912f284e19b488782bf2842018c99045f18246064a2e2c5f10d6e42d4544948d14fa123c5428835150617a435a85930b8a1c1c34d93bf107e208c422911914d517c642891ed0be126e685693f7244d17c62f880f1146117c6428944106560c3c5df8bbb0b8a42d436e863b0bde52bc41a860506621b74284828f0d722f0c82684eb0be226e2a20cbbf1776171414786b9216a1c1c428869b27ea2ef45cf8591091e52a25dfd0b5291a52ba5ddd0b50b8a1b745e38835291a18145df850917362eec2758331209950aea2092eca4e71244939530d87de45348e650b58e661ea267ac31727a12f1613e942a97871b7428487070d3628944bf848f09d607fc85a4ac9a926271255ac021026517165e18835159e2b448e78ac923ae13ac247865d0bd214d42e2839d0ab22ad252cc33714b12f0e5e18ad4978312442aa930d212d21464288bc10d6e0cc4543873915092f0667a8ad297334b9408348518d6e1b74a5a90cf291a14244288a8714fa14c4a5b4851a91a20d45cc87070d361ae41478851173a2f04247883f10462f148eb85e90ab221145a54851a91a1ce4298831b10a22e6a867d25d219d52e6298831b10a152d636e8ad30a6252d456a948d0a122b24a5bc4eb209152d63968ad2a95b43341344cf58e722b425ccc6dd0a12164c67a84eb17314efe14689dca61b1b541d9930d222613925e1c73315a11ade3d48733296a52b45e186b7295e18843698ac9091e13ac1a093bf0e4e20d43928ab50a6a52dc56746b7a96a52b42c8869b0e0e52e41978341173e28ec9f3848f0d6e0a3485254b981e252d4a568a251476123c27586d3277e1c9c41a8725141e14d451994b78cb6133aa5ac7a90e66522ca5747978f2e0872a59c34127e9522e36c83412915504603c9410a9630c9c91554af81e228eaa56c7a9295e4a04a5654afa3da2f0aa56c73317794eae32a93aaa957199c09683350a8e4d7438f47a981e228d2359c08502651a0632a87168be719142f8c28d06224be40d593e285bb0a340ff86b30e0a164432281ab0eae1a048c287990f524a2410e8221054617cc2f880bd05ba47eaa54c75510324bb48538b18a94f0beca52c48710312f0e5e19281219f433c5e4525d8e7249725e1c7390dba4a045e150b599ea42d2a51c65121f552863178244a93f0734165540da80e503428c4bb98bde2ee2870c1e521c152761f787eca937080413e9202a84306d4a0f9420a933) (ReplayFast.packedGroup 6 0x303c03c80e10052009aa90d5210e12259431886910b32166c3028bd717ce347ca928c850b021462a92cbd7269d548ea91896496ab19743308b54aa43139ca9295210d161a4c2cc937b21f6445aa92c9650d0a177c8838bd6aa43139c38489652a42548e17587392a0954864b2868b0b32166c34286fb0c0a4d7c9f4551f8e722e4aa8ec4a3196d546e2cc859b292b01940318608a8e3166c2ce9494a85f1814345868527412f5e2cd8bd697c316642cd947097af2f5c2f785e117c12f5e2cc859b285e2f5aa8cc5990b3e08b4a8bc1f3036d1e9e0d589cc85470a3435381ff035608743d382a2aa2b18c42cc86250b3a0f74a89c425072d54362cd85990c0a1a2c342836927431bec1f3828692cb0cfc2cd859912ca1814175868b0d264844165496592ca16645e9859b17ba4e841758a490bc64d6a9d0c33f12ca16645e9896712c6166c5ee868b0d261a1416691871492178c6428cfb02ce05746178c69233703849d05117867e0b2a4b2c59917a6259c4b1859b17ba1a2c3498685030a543488b835106ba0b34165811d24221be452485e326da33444b281cb0c5618cc8cd5511819209b24b2c35d0b362f742cc8bd30bc6330c0f28965077e0f8c68c80c5022a47ea908c68b0b32166c342860503e24842a87c3e70c11445e0c2950d2a1e445a908d2110c11543e40f937f1499445e0c2950d222e292434586850df1445e319911715d216645e9859b17ba189434286dd0bc61814677871306362fa2a86c59917a6166c5ee86330c4a0bac3028a4926f629342f18c9b190a06ac1ad835f048227329d2c66b07664e92a85d3d72a130f8c24454fda9fa28daa83c3e52979541652880f117252f7ea82857b0af241b25edcbdb14921cf45678bde97b71cec39f8bdaaa0b3e442ba8f8aaa07294452085e3148d540652980f1172953fe5c78b930bde2e0a9f4ca530e72294292ec72d0e5e2922867d3e917212fae5f38beb146e1cdc5244beb8e6a433a5f3cbe729fa497439f8be897cf28dc5f38beaa9fb0afc5bc516787c6459aa7dc2bf146d53e637990f0a40b188c90254f7914203c448f54f5828e3d2aa79c6830d0e5392a78d0731ca210bc835448b80a2015c24554ef892248d2a62c6d10922539240ac3f529890fae33783eb08b515f640a857ca9db19a4367946aa9d705847c2842f1f1553a62178dde8aa7154c8ea54e3824e142a9efc02b27bd537e193914ea16b42d45c6440f881e4a3ca7194dea9cf024442e54e5807200f427248f991f623e4013518ba3161bfaa71c54729c6426c50954e38a8e03c484d8b3aa9bf103ca6f54e18a8a151c5a154dfa51e1514a6ecb6729b703c4514528fa51e2e3aa6cc475084151ee24886cb28f5535e13e8242a3070e048c154d58db20a4c34b44f5807a13d2a69d1a12766147a91dd017029e36ba0abc3170122055c91d517b83ca45ea91dc3172475534608f9298a05f407c251902ea99f0cac85346498c920c8c3874b8b86521c5a524cb8b01e22922a66c5510e4d532e0a18d9ca993056c71e54c7a5620d9aa62c66f08b5530e3988a36a9830f5c1dc547ba8f61482a5fc6bb0e3d185697c90930a81103e29a91d68813103c30a8408a97b166c2cc860aa97747441f790a8a96f1af42a2871ea25707bc89554b583fa0bc2a57c297041a0c32a54d0f50131217642e9262a93b38ac7b081611d49526e71181611d394866299864724312dd6535866f0ab20bfc3944a3796ea03c451b501d80f2009a703c4a72039199670381791cfd133e33284ce95332a640c08ae6a92b0f6c1db545d87de505c213847f0ec5505e1f7841ea5ef2a6c0c08ae8a55f0d0441a4fdb8d0e1a0c97b461f842e3f6a109c61f04250be619a82f8a4fb1d8c03280610322143c2c752318a6214cc581519996720ecc91892af01fa0fca8c1c0911b6d44568cc8faa8f0b1e143db469b86360ccc34d50a58e0a0a3c8529114976b13a45da4bd1a82e2e42401c707051e03dc3628802970f04b417d4b2b8a5a45548c1870e8e8b1efc3a2927d05f1206e8fa812d10352b8e344868328b92b863998bd095bf2df45c585e317092b5e5958b86959f17a42f08bd4957f01a403386090dfd27c63eb9154932f27c40788abe881b27c42068ae10d56265c388440d95be2b5c567873322ba2b8a109c21308192b5e4f889970e221aac570873f15bd265e8f68ad7157e194c32a8996a3cb01fc8f2445188a2524e1ec83b8a90f01fc099547f8db213829f9c3e527e52ab617586cd0df5265e4cb90c11559511614586a9107d51062ef9154a8570f94904542789224262a10c10501fe1b2c97253bf8d561c42976c6f309861a5a944c233098949c6a0d943f256646da6b1c1511ac51b9e18e87fc895b12b4373511da23a21242ec4385879a0e12718c1431c61150635e8540a4870cfca4d51558d4a4552913c645251147060ce9352a3631a8c8e0481d84fa489a402c0630c1d1ff63229289035620722e2c5e317a506062e281810e76490a34dc85124a517160c0831b0a621a6c402927083031ff42e281810dba46c4976854d0ab20afc28484810e7e13bc293906d165a117c5ab51b1a3621712976d1d70b89490e9fb82be8ffb17148ae82bf25da1ff48d8c6d123611ff618b92430e7e06043fe8b0aa5db17148ae82bf0e7e46c4341929301e2260a8d8d0c30b8b)) (q (ReplayFast.packedGroup 6 0x1c3c31e864117a52e9ea9b860b0d161a1437c8be68ceb18ac31982690ece33ea2d3d3e712ca0bcca9b80f3065a182c5d385c50c1619d42d34ba7865a1a2c31586330c4a1a1437c881f0ece535c648826b06a24b748fc93e48ceb16642cd860519a2330c33a8b5185b229222d3cb510b8a16645ec86a70f86461430589650d2242642d34b518f8620948c2860b12ca18c434885990b361a8c84c91110b8a169c5e78ba716a11716305868b0d0a177c37c85c48b4f18cc31586250b4e0694a6b92dd26be1d9c1354c218c0a33ea4e4c4870f451ed61568c388ecf166c2cf85e583e2074a079c6850c4a27246188cd50e26552c62c8c8f187e25946518cb501e6030405b80bd18ea30845ff811d25624b7407f80e1212d03ce3058cc718b2323c61f8ca3196a07945298599148227e4345868501e61e7413b85e119de19f49f4873d2a1a338c37d8585147503ce3058cc7194632d40f28965022a228c2cc87b50ece17943a882e519de0efc36e8181297a03cc03380db01fd328e2cc8a410c160d5ca8695451499179652085e50ea1323e62c860b198e259434585990b36167c34282ad1946074c0f88cef0df2540a62cc60b12ca166c62c8ca3219a4dfa62cc60b198e25942cc859f055a30fc62c80ff00ce06e49c94c598c16331c2cc859b0b3e16740709393103e06e4677806b0b86337c1db9097077130c6349948924562fa65f48a53063627e25f4c32106262bba5f1d17d15de4ff45294be1986e313c2e18c4297af315461882ad18b12ef69b08c6c9393166ca448be3177a2f5c2cd89c90b322f3c2cf81bb231a291a5ebc59b0c16331c4ad895d12ca18ac31985990c4a167c2ce827d048209148668ca304d60ab496e8077187e009c07081b900ce425c0824bbd8b361a4c915831b132d2716663814518e125466648cfb0dc64dd41f38cf68c172714305895119de2ef41af814519092ef63058951138a33bc34286250e2618cc349859926f6326c120922b2a4925464a88bd70d2627143198353060a09cc34286250e260b542cc92d9177a2f4c5748a4d04fa0c5415189cc97af25443428625138a1c4c4b2953d0c6616642cf85c517d20bb4aa681b9149a2ba412083150f4e323a4a8c6850c4a271438992c1024e2594a9e86330b32167c5eb911705da06e4aa68951048245f433c8cb492a3548c2cf859903721a143128713222e09f41418be122fa323c33b81ab19c60f8c4a84be9a22e2fa2aa6c62b0c661a4c915833b06b209a2aa5c69324554b0630586850d161bdc2e289652582341c9b4954980d201ac17852c1a6f64b02aa3cb952a3e2e3a960c60b0d0a1a2c37b85c51a3e4b044e2c9652a7a18ac3198359138955162f08ceeaa8716642ce868523a20e5aaa0d5431a112f76aa08c7a8b8b2f5c2cc859b149217145ee52cda59a0f4c1e88d12a59b4b3468f55439a32170c655554198da170c642553f879a0f4c680553d8b36167c99b5529aa522de42988bc8aa5314ac2938b94aa3b12cc14a4c9599fa168c64a4c99894632629b3cc030946302288bc5990b36445a960ccef2582128c5114ce798d23212644d51d1979182e2cd89650b3e07f40e9862b0c66339c30589c5869a09a2305cce70c16207c2cc859b24120f944e286330c4a1a14389824126ce322465a8ce3191e19f43d3cbd30f4e2932644c5992a4a45f464b8c890cfa2fa29b3c6330d260c141aa91a899cf182c2cc859b24120f944e286f506be163a5dec59914a62bbc13e9528938b4d9c197859919ce2ef42ef86330c4a0d4c1a6833b103e28ec56a82412a6a27129b3c62b0c66166c4b2859f03fa074c1348ce7151216645de85df05aa1a4c312868506b209f451d8713060a271414586a7179245f43fe4ce78c161bd42cd859919ce0d54a15936699cf166c2cc942b19cd54ee2cc859b2411339e305881f0dea18cc34985990c4a1a149b3835b06be1c4c182824119ce549464b85751931339e673857519c5182e2cd859903fa2594305806905e154e65348b071666060455955378d0a18943885535a44e529497c5533a7b243429bac1fb2979271e2cc859b26ea271aa8bc5990b3e545aa92d17d2a4a294a8bed17d063e0c644fc55319862304c0b08c50aa5f0f9ca5e4c9199220a7c6644ba7908a2e9aa96c68b0d0a1beaa95c4190725549e2cd859d099a0ee2a90cc870b46329aa18c31f23194dd64e885e3139148463458693059a093c96d4c69a6ea31aa4b2c68512ca31a42ef9520a22f50c45ec4c69aa4e16642cf8c69222e484494881bb26bd4846a93911718d21a2c349859924220b2c87d935ea423484488b833915de54ac1a8935aaa57445c634831319dd54a6a9289d30622323a9cfc18b179131a66349117aa4e445a634d527273e1a2c34995292a560d741a78c8518d20b32a95c59f2a564a442cc81bb1936262431586331986085c607833f278a09b2a95d21114a554a69088a5329131894a445527a42225942cc86250b361a14175860517ae549c5298713252226249bd8c9b0d0a0d649aa8cc3042e303c8e89340aa4f25941758bd70b361664302952706b64d6aa93c59b0b320bac302896517ae4dec9608ceeaa4b2f640d589d2aa4716642cd9524aa43461c5eb5211aa42548c88bc68b0d26484488b5521aa421a148c35525948217845234c698b3e167409a814318d2) (ReplayFast.packedGroup 6 0x213e10d92c48edf33fc2cc859f018a02e405f8cb7184a300c45092c312da336c64982112589010615c8cff0082031405c8cb704a2309215cc3bf19150106020953d057a31040858bbd0ea21e745ea8277196d0106a9e82b919e20af46208041196e09445e7404183be4dec64940078c5618cc3b780072a7a0af415c8bd5054a2ef4620884f19e232dc136810b01ba05f40b1816f01f2341463c8c5f0956032495c93a919fe33f406280410e9a34040f393ed1a0d001e6538c591882042c5d38033109e1d345eb800719fd2f5e06280c3152e32da003cc59109e3104653878d0fb62f5c1f183d707ca340467e8d070966439c2e1800707452f5e6538c591882042c5d380330ede213c3a6868b0d26166c3428bd71a024dbc1bb8cfd191e01025ebcca718b231040858ba700661dbc427874d024e32442558bd71a0a15fc2854c9181ba042c07c8c8f856233c41a98c8f196d213e620859b0b3a0efc645884f1922341c1e38cfd076e10ec21f8d0502f63092648c1fd0dea541a427c3bf0d161a4c2cd86851a020f149b7884e991716642cd8c8b19fd316662c8cf119220d4c65b4c9198b233c46488c8f8182323a648cca703b231646788033193632443a64c9b8b32166c1df8b2b2412341a648c113191f0d5463c4c8b879e4e4468086f5279d321e1a98cf084ef031433e827698b331643158633065e09a262cc35f06b231e461fc14519b52e9e2cc859f03ae07646498cb72a324b0c5d38c0297af12ac2cd859d096212d4680949319f92f560fc859b0b3e074c12782bd04a233c46208bcf82f230925dec0330062329c15e8c40974f053c66d4a9786be31e24b2cc93053e278a172c5990b360a1a0e1c5990b364b640e182ad18820b941df8b2b050e341a172d2d903860aa46788a9718f22e9c649829f022a076c01991490f6e25941724ba7816a09546124b2b877e54fc1e38ae1aa4e33f254bd2d903860aa41ab8cf0838704540ed8c93032e0a7c0e1878b0f620b7a170c96505c1271e1ae8cda92cb259436e937507ce1b8c680496d80ee4cca4b2c6e11a0d228603b80988d470cbc351484f86ee33f23b3c1db055a070a351c72b0d3f1c740794675816a030460d460ba4ba2b845ea45c58bc6178452445a78cea05640ad8c1081e703cc197860b12ca1a7c2cc80f30b4e1714351832f0c1625942cd833113f2265c3b3935f0bc22ba2351c33115b91716079832f0c1618cc34985990b3e0c1419281bb109e17143518a40909f03cc197860b12ca1a7a2e2ca9701e6169c3198693065e0c3418283250c16259431585990b36271c155884f11422294a8185c5189e2b348cd826c909f169c07982a905562a5c3198693065e0c342cf8599060a0c940dd896505b225b44b889d1035630d4643919b159a213a4e3c59f0b3206ec305859b19163344a8181ab138d2a5e079832f0c16259434586850d3e1be24a8c037007609c23b3c62b0c66166c86692d904d11a7e31586330b32166c3b3942f04d119061588c3a8b8b33441548cb08b4f25942cc8a930b4e4a444c786450c82171413986250d0a1c4c1878327177a279452d922703fe46422d3c965154217143058ba70b4d19064b2859b152e1664549860b0d161a142ef85e30df22a7a2e2c60b01e60cbc4b2868b0c5618cc2cd86850b8a09a486687670df2326c2d38bbd154103ce4b2859901e62a4c305868b0d0a25445e786f90bbe2f5c3209291064e263c4f2953514b519060798965154225942cc80f315261a7c3208951179e2f5c187868b0d0a182c37c86fb0bbe18c4312859d153630fc53d85b71656107c5344c3f92ca3084618c73d1511308631886910afe14625ebc68b0d0a182c37c86fb07ce25942cc8a930c6618942cd8713154230843044bcf92ca03cc312868517ae2f3a610c1f70482263ca1889e497af25940798a9f0b4e2f5c5504bbd92ca16645de8a9297af25942cc80f315264a44193898f13ca17cc52d4bbda522263c0d589e492a303cc305896517ae0d3c5de8951153d2f5e3058ba712ca1a143128bcf8e262a842d3c965153e1ce454d40f38b32166c07985a7179e0d3c2e28c2092a333243708950979f169c5dec60b174f1a2c2cc859b0d0a4e8437c4acd8b36167c0f681d28f6b2ef4638463d8f6a32722d3c6330c5603cc4b285a704da09ac1a885c50ece4d6a2d3c9650c7a0cec2d39537065a03ca2d3c0f306a2169c5668ba70c66189412193e525ba293439e91f914752e9e18789650c5618cc2cc859b034a4334134833b0b8a27e4520940f294a456a566c5a72a6e294a33acc3302da30522d3c5a70256455a31ec5c50ce9169e2d386330c5645dc079860b12ca16642cd859f109e18f4033805b00c2074c0dc826926ee466c8f482ff21362b32427c60b12ca18ac319859b04d643343b386a38b8a4d7a31ec5a70c6618ac8bb953701e6182c4b286910d261a8c31e909b020a03ac4278c9105fe2b3656680f718760a7c61a484f92ca1a2c31586330d2616642cd859f0d0a433440f81b904d201ac17f8377132e2b3407b8be08d47166c07f86a300564334893807f17ad1a8e648937705fe521a31ed2dd0c5618cc2cc859b0b3e003400d80af00c6074c0dc884f04d24ddc17f832c8b4f54dc079830f0c1625942cc85a70b8a19d41a88ba7103e34749cf86a3025a494c3e3885f2a52))) (q (q (ReplayFast.packedGroup 6 0x10ec613800702222594617859f0b324b0c60b85a30d16166c3428c190b861e1c37b8bca8f0f259436f8c2e870b1b945e5418d816a19d421d8c27000e04444b28c2f0b3e16649618c170b4600a4058859b07c606346088b7b1832170c4a49165242230741568a8a831b0f8c0c68007016a19d421d8c2706da04444b28c2f0b3e16649618c170b4600a40588039024245940368c1d03da30642e184590faa0e141fe848488b3065c02380450f221e1c40981c7275a0b642fb418d816a19d421d81110b3e16649618c17005218ac318845b031a203c01486750b3e04442cc92c3016a305c21d818d0856309c0038965185e168c0238c2b172e30645e7845918392e5e003836d0b462eb49e4418d885602d461380070222259461785a30d161a442cc8c11174a0f8c23c8c2b09c212cc0c68b96974b02d4608800706da04444b28c2f0b46011c5d28c2b09660e7c5d6d40b0fb52e9605a8c11000e168c0888045016216642cd8b7b18324f242e187df12921e448b2800318392dee01d8acd22ca484221dc0b50cea1a7c21d8b7b016a044433a800712ca30bc2cf85992586305c2d183d72a4e30ac6178007094616642cd8b7d237e2b5a5bdcc2d02ca30425a2c43f0d3d19d633a8111165709f4262472b800e0dec64a85c32a4119d603b81110cea456234fc59b0b3a09ba33ac11112ca1a2c31584430cea2cac12a872b0d3e33ea595c59f02221664961842b088610fc33a815f04a2001c62a8c5318c24f240cb87df0f22439a33ac1110cea319a4b2c3e505c919d60ae825519f10446060867516f6030c65d811102ca4b742218cc0822330e44e3936b18ae057c6604007800e4f4c088480b8286301a088c007101604422f3d52d2979178e0fe914a8223001c2cc859d0c4a04443189512822304440038b450bc6030c060893b1a2a32ec03b8099029a338a2f1c00726d201942cc933d16562d14088934f0bc6051c09a8c648bc72da40898691259a4d8c34585990b36271c3b184e126e24a445eb8b6512ca14c45d28bad0bce178c14a4bd7828e2d3a5b4c1471a352d96345868516ca1bdc5b44b2b9656001a5bdc0c101762fe25a7cbbd1a1925b65b9873916ed24ee0618b7a8c83347c9d18d108b6f327c3208cc8872716642cf924d03710b4e63b8c6b04a231b40cb868b0d2218cc3498c3301d60b4c15892891eda31d4182878105424b1418b89d4822304440038393101625b21c9c00717fe16642ce85b7228624ec62183928b6f4f4c2cc859d169e16dc5eb4b4f8b0e2d3c2a592dc98b319dc9aa4b4f8c4a18c45a74965a37e345469089651a35310e318862501ae4ca2620c35125ad30fe3978a86984b15d451b46a38d4628da601c11d03252ffe405800697af30bc8df8c2b12ca30a25eac6df14912f46345862b06ae1c925e7c2bd2a792d3e2128b4e977b346c2598c4892db4f4c4b64ba7974e04ec09c8bfe974f1a2c31583510e4924ee49d8192822304448ab4b5386aa09b25a7c5990b3a0e5a5a2c5990b3a0f74a95411182220ae2570cd0f15c212bc2588c4295c3342c25a8c46952f047494c49c78072038454b4111800e0444405c3dd26d11fc6640815117e5120e2bf80d724b50446003859915c24cf4088848322864da2241c6310c56028c22a802f0b3216742c09369072e16dc02b83bf2a2a0ff454b80e1189e310c6228c47022e19dc21780b9138d0446318862b0146115434586910b32167407a9369072e16dc9e983bf22860ff4270855f2a8646fc98180f3169e04446898d15094212cc97d4111a37e00bc05c842f08d21fc440581111a3e042c33b89c6822303d408884b3090613c42988b44969f46fc6858d111a1a128436f8bd095c3001c9e98ae0965716642ce85b695c3001c4b6c96d26d1271e2cc859b169e2d4c2f3916892db0f846428c7f18fa1a2c342896c8907348462486df0966120a4b6c6f712cb1b7c33b8a48909f1a2c3488039007a13823c7c03724d91dbe06781928ecf0d3439246a38b32166c9bc42e1821e0ab43b382e30f1e1eda15cc6310d221462020c59b0b3a5302003c041000e0b8460180cf0c621a443128d0312da107c0e1c5830a31001e1708c03019e070c0038ccb0d1616642cf8685249a064c15c811d024a329c62092db1a021bec0dc82ad0dc625922e5d24d057318ac319859b0b3e074c15c833f2a210b860a88d0285731a2c3498193023a172a0e1c1c31806050c0a789c718f1070e0038ccb0b36167c06886a30386329c12781ed03a60b8467892110ede047467f82b903251a8e63c9383028a4a2466d42e18d46001c66592d919260a7c57081150b36167c01d81ed03a60a94908884f22921edc170484f81a200a4345859b0d0a0efc595884f00da341c67f91b327c11a8e019802f0d452b860038ccb03ca078465b92d919252a5e2cf859d005240723b7c0071996031405c876e8d471a8c612484f877e0f3c1e18ae11a011dbe65b8c2503861a8e1288ca6800f001c020c04118f1001e00380d706aa33c42f882b98d1618ac2c186a31a0901060a38d02800f001c3c18041194e00cc3b7884f196e076454b8c79022633fc33e82b923f52a5e427804106aa18ac319826892db04f40a88c5f075a300a427ca97109e30940b38c86909f0d7c63c884f114230fa427c041194e001c3c1937b1926300c427835919b5) (ReplayFast.packedGroup 6 0x112169c04305a618cc312835f06b64e1a169c005008e06369a080b121a218ac85e4047800a02c4003837b0c621a44312841f075a147a022c54f0b6a182c2db4043a2ae04440028043182a02dc0228c6e808704440218c7d0d2218c495c8518808b3204944815318e9010e0028111008a16642cf80b9018a305463780432586095416940438052167c2ce878e800b063405e82e5073e10ec0208005197230e405e8cbd096602f40598c1b0162001c1bd8c890272023c62b93c1085647a2002c18d016604441c18005054a2b341af8c33182a31b4158825518ed00161c1818d01660444002825106be3052002c383073e2594172843b008204440218047008a001c1c2835f18fe31b45ee8c7b06da12cc1d182db0fbe00149da4385870604441af8c3287070e7c172838302220e149088acd0d16259434286fd0876010496c936d0b32166c5478a9514fe1cac3204385a4222b3434589650d0a1bf421d80410f6a1a7c1c2951726da28dc26f82ad05560d5c65244dfa52216642cd8bdb189d0e1634586850dfa16642cd8775188e313c5f084df07091dd634586850dfa182c2da469fa4222b341ab85b68c17001c1bd8599055a32a4658952109661b945d1443b8d161a4421d84e08b6b333c1568cac8a9f001c2cc859b0b6a326421192cb0a9e347a2dac5990b3629c453989d90e564d7a211c4a3000d0e7e1728383031a02f405980bf022231f46228c2919760944655835f199a48441568ccd1a261a2c312868506ba2f4437d871301e61b8ca618a9c85cb063405e80bf02220e7c63e8cbb06be1a2c34285b507b2063405f839f017a32ec0598c2904a232ac6228599199a484415682e51a32108c37c86e10b8a2a3a2dac18d017e0e7c0888c7d017a32ec1af85b507ce0b922dac18d017a02fc65d80b318520944aa08423831a02fc05e8cbb016630a41288cab188a001c1bd86310c4a108c2cd8ccd24220ab40478a628a9f168c545439f870602c492d839e89bf001c1bd85a32a424d5c1568c34873f0f8c0c680bd01660444058800706f616642cd8c1518de00dc5a2896504a231b45ee839f22ca00ac6738946873f3214619868b0b361a1463892110df20ab43708a948707063405e80b3017e0444003837b0c6218942cd8383073e137c2c280410afe30cc60a8c6f18f63204641896504a212d42028bdd084e2c2226fc0bd017e0444345862b18fa32ec2c08d170e4603cc38e835719e50e7e003837b0c62189426f8423073d137e34586910b0a15fc60a8b4509c90e7e27d84fd000e1a2c31585990c4a1a1463e8cbb0b024dd439187111a32182c0794383831a02fc003837b0d1618c434885990c4a166c2ce86850706138426f85510a9e03cc34f83b728e2108c68c8711242a182a1c1c18d017a02cc0888007070616d43c388a10eea30cc2c18ae1073e3122450c0070b3631fc6158cbd0b0625941288ae11a364b2c2028b088f0f001c1bd87818c62189421347758abe02f405981110086011c00385990b3619d460a8c6f18f62594128836d09662f741d18b0917421f641c0880709e119d63188691038516d61c1818d017e001c1bd86310c4a108c6228d091a2612cc68980071a2a0e7e202849f15f10e0e0c680b3017e001c2cd859d008216d41de8c451852344c68c844b1a2e12c42518b64831b04445f9818d180a0e0c33a8c0701720e7c5f646758b0a19d21cfcbef031a30141c1839f000e0dec345862b0c621664312859b0b3a1a145a28423180e03145fc877507b20ee4391871109fa03cc9ba8c0f0c172c8c3054775800e0dec6068bef0d161a442cd859d1812137c25885b5181e4d9c5b2439f82222fcc0588583180e02e45f693a9073e2fc233ac04108770f5c9b74383831a30142cd859d0706303433a804108760ef233ac18d180a0e0c606936502222fcc2cd859d22860edc9b7843b8896301c05c8bec873f05bc0b68c0117da2d1460380c504aa2fe21c1c18d180a04445f980b10d161a4429a838324b6137a1c1c68b0d26166c342914306ed06365f780dd031a0e0c1cf817b17d90e7e25a800706da04445f98043008e02c48f4842b073e05f43f08c010eea097c07c8bf7055a0d545fd438382e22fc20c6c00706da2fbc0888bf300860dec606818d17da10ec60380c517f209445fb87810cea157c2c08c0b26ce30241ff84b307051e065f7800706f6048c09292d917f648449b38bf5053e4e5233ac11117e602c40c9443b981a04445f9818d17da02c42c192b908862fc492d839b0d161a442708ba70ab90636606800702222fcc1bd86310c4a02e405b8c0717f2160c4b28c0f084e302c0c685a325b22fd20c6c007094e16645b7852915f9044605d80b5031a4e3c5f6811117de10ec0ac8bf088774ae40b28c0c822302ec0c68111271e259460780b517da09445fb8b45180a170c33a8037233610ea33ac0070b32166c01589470b462fd221dc0bb031a044405a8bed17e2057412a8c00831b0444061818d127622841288ce3195610ec33a8c6304aa057467946758b3e16649618c97258a0844262443b818606342cf81110b324b0c64b893b04a232ac0cb88a1008a1e0433a8c451eda10ec1568cf306a6333233ac9c718b910ee02282b11ed9063608880b50cea06341278c230876271c0ae8c128877308c0b18c10831b02d433a818d1856)) (q (ReplayFast.packedGroup 6 0x3cda02dc143026a352a02cc29f05424012016c31703561d2c97c402b88063fb2014c2a1053e364a006c6ab2525002e006800b0e5e00a40788894801f04cc874400d801a12ec44e400da14600a4006854f11aa09044388885218219d4463400d80520164007824100560034437402b801e00a4006843b1106430433a88a8801b0e143558383001a017402f927f067e461c304907f08ee0e7a007c00f005600b410f895e805b257c0148675112a4304471402b801e016c43e400f8386016c1528385001a003c14d802b0d462202015c00b051e0ccc01483850e0a00ac01686410dfa2274354831125f2187c3e187c10f3208744a6849d0d5a16f42fc926112ad1bf6005865f06661afc37e871f0a6a453a37ec7010015190637e86408e0321943df8cf48dfb0e14351c6ab0e291906005828f066600a41c28705005600b444e86a906224be49bf87c30f821e6410e894d0d5a16f42fc895724c2123424786970d9624c20e1c05b054a0034007829b03860cb410fc029070603c444941c3861e0e1400581c3043e190498a88808c83002c19993d10f861e6410e8675113908760ff95350cf2087210fc333110e21cc0ff93d12a6a19e43e187990439070e187800b0cbe00a41c2838103861aac32088190f2a455425d886d03fe19e410f464180521a942c8828f00160ccc35f83850e0a421c24387550e3e4f44929848f0a6a04aca3d887a897703c401441c3910222749e894a52119016e014824100b303c444e402992221a8c486800b00b222b435f838500b600a4006802b0cbe1cbc48d8241262a21dc46c8091111a06ac0e193f106760d4446580ff1aba1d1c0b28d3483870244014802b03564fc46bc83270666232a02cc3850016016c02c805d00be070c44686a3121a190448d86ab12221cdc484927f067e09048c382d309ce21dc2ef8609120a489c83f839f0d7a20641cd80f50ff612ea320c64100151a8e0058383123619063978910870b0e1492e800a870b002c32083848d3f1afc85246418c821a7c33a88868d3f19d407888d88ceb194c014802d07de109a30fc029005600b47d690111b3e0d4c30f46418c82002c33a89170e66244233ac52f07060904014802d01e221b48c188928c870e040d58fb88c8325a400587330e5a257a305d151052245040e886d71095179e9a8908c850f074414345d58b2245ca10cc2191f41172e6b781391dd116d60ba816d1d0513b670581711b9d13ae79c82a11ead13a677192a91cf1002e00590c729ed133e29c9312877351dc77543478ff23dfa008c7011f2d002ea7b834700160042081c6d125a5002e006800b026500461a3801111964fdc484805b00be144c94088ad0662040c8e7890482074a0402d800d01fe22b448b84ed01ee0d0c75b40118022040c9fb8a3682070044940805b00be0afc8ec850f020606041dc915d11810ee694087391171040e02d800d020600a445388cf09d603dc6a081391ccd0046940805b00be157c289801114d60ee427481811156133c8b188b6899f14dc24784ef099d13a624784ef2502232429b8343106a234c267c4cf0e7616d21dcc3b9239e233a1dcd2810302473c4584011a50222f402d8059001a004402e805f0686430c41a86d1219225541dc8103125a13a453588fd073a3f3c76382b1208116de82d84a320e116d621d81810a9f23441c188d4887722d41c188c0868f53dc1a38349041219c402d805900ba017c41a8729219210ec13844df84e220d40e9443b80b2002c2ac80ae868f19c41a344238d4a190a1cfc36b03a21bd41644393a44e0c443cb438592be1ccc4b441c3838601b41c28393073e151c0788888862b0a34354852d0c8e0c521cfc535069651d21c9d09b07264f6c9ec81c300da0e14080839f0a6a0d2c49a83f5005600b428c86870d2a1a344b1842306ee256c21d85bd129e0e042f09053096a3b1221dc60d067e1752211c33f25350e4e0e1806d0726108c29a834b11d6151484d88dc884700a401694d8873f15141fa86730a5e0e7c211887b0e9224a43978930884714bc0148535012214746d7834502650e7e2a2853502ee05ac19a88cf1fc24a2ca6f887b111e0c3ca738930872714d41a58393073e151429f909b12450c5618a885105ed0e7e29a834b0726250c29c909b12690e160e1806d0a6a0d2c48f81c300da0e1429f890887270e4c2a3853f11e90e4e480853d12850e160e1806d0a6a0d2c1c2891f0a8e23ba1c2c5350696070c036891f0a8a509c48243838d5e4e02169c4fd24fd090619582010caa4e6a0e1c535069600dc01e81c304820b4c48142418a6a0d2c0e1824085b700ec01b86350c5a09c20e1c2db03860b962a2854711e5070e01e80390a6a070a16dc03d006e14d4169c3f52161090601e80390a6a150c49b81c38db244320c6c1f107b617443044111805e4df2023d10b24f101161a094cc80832f6c35140058082312400281111866010e312868500890016088804118660014003837b0c62189433a8c450172304420f93e4808318c43488043008e070c02040458e2213da020c005008e063402180b124b64a44169804700861a2c342843b008213dc68d8d0d177a01144b286fd1a42108c9c6404580860114312863307260902022c04705a6010c0028233047210ec02086850d161a4c2e59143249a0b3c2f383510df6) (q (ReplayFast.packedGroup 6 0x1afc8508a651776461c91285df2a6a2c7229bc537139b431c5974537a5f2121c188828d0d5618fc29b86cb23fa431c4e4d1ed164114de31f92f90f8620942438311051a1aac29b86cd230e47f486385df16222c8442285f9165114de31f92f90f821c342438311051a00348638a6916221b1429b89c9165114de29b839d21662c1a4e4c6ab0cda1b248fe8b21134317e488e420f9342083c4d7d0a3218e2aca107c5410cce14ec39b871f11ca2abc58586b10d7e083c53249a1a1462a8a4c0c00d130226824d1d0a31321260600689a30e6e1e9686389a48bcf0a34a9a92f90bbe1f0c3e086ff230a1e9416a85e68f7f1efc9f3453d8a7a14e45a3496d8a7e2d024b4cf59053e3cf2077c0ef21a5258e048897a92bf008c012829a92b739ac0b08df692af431c590495594aa0a2c4f3494f93d20a2c52b494d94b60a2c4fc42e1832e0b821cfc2c9073e07c4304494b9f560a7c7fd4947935e03c44c04943867a220a4a0c5e1244d24ee39f8a8892731c5438b8689254d24d67f0833b17891ad635a930a9263273439f89d08c170c741fe82111e764acc9f842718cda08241a281d122a2182ca12807f04e124b6034924492531cf4526492387c20dcc1ca491f83f207d411f4761a1ea1d8248dc0bd229111c633e80c508e1002e248855500162f0248bc5990d5a1a5a107c2910d56083c9854911822603043a1490da88a2192484c6c90bf21ab437c48d3863a27ca1f9c32713e50ece33194be839f0c9c853400ba51a4e940f881cf07661b5c335946b11a6136c59c80fd02420fcc005845a920b1b1c37d490180f204ca47ec3dd09091626979858891eb1a9450d48678a8a03dc43388e091df0e742a18e4691d713f4365930e91c7198c470c545217522d617782ed116a233c2c748dd8a92162a46cc55921dd235683184011b75002e005916689eb002c27a48d3801646621c6c00b07192346005940c919f002c86247d180161f42465c00b23a523260059164918f002c9e648c1801642e245ec00b263122e600592c6916f002c8ed48b58016482a107c00b041d0a1600582849163002c8dc48578016215a44cc00b113122b6005908287e7002c1f948ab801644b2454c00b2251229e00591269143002c840489d8016438a44dc00b21b1009e005802680db002c036402b913600ac7f884011fdd00ae202802a913736346c583ff1b1122562008d4291271a3c37d488f83b207947e3488d8d221a343438b988fd7002c1f187ea90bb0c8442e48898d964bb2016c1ff0059221e15f896c85c3076c1704617a4ba433a109c61704251b9e35386e68d87020c36140458da201121c9c1ff07250a8e18882a2910b117462c45cf8b3e53521fbc0cd0b9d021e1fb80868c170d1430541038aae040a441c6d1299920562ac88148d6f0d0c35b48818aae531243fc33f0502072c13344a98d4a12a2381c70323611b6e33886da90fb4da487247fd8d4e1ff243dc627292d1ade10086b68ba3002c1f381fb22e10dde2e8837690ef08bc2624873a52a486a438c31b22b504be005812f22ad21be86591dc90db1cbc4a0484b82b6377a3b6c733146d003e00786730ed91dd639e89728edb00dc01e800f07ea1152007c03b0026003c3b6877512e61aac9df87150c4618a4425834f2849212e01d80370f2f188c314826a8eeb003c4a2873d12cd1db60078971128a1cfc4b3400f8eda1dd43988735001e25ac4a587972756246444d88e7218221fa007c76d0e621cdc4b0801500261aac9df87150c4e0c9c00747fb8a460e0482b47f982ce05e473e47b59ae23e2c2008f7e8f2f006402b83ef0f0f194c95f47758eda1cc43b691ed0e6e25823b6c8f712161e1c3b694fb262a1dd44a0476d806e00e4470876d128214b449f84611c920584766476d8032015c1c888e100a6014402a876c8f1f34f42018ebe8f0f53ec02980510032015402b8787262a23841c8876da3da24e41c0852f0ed91e1e0298051007a00dc01c89410a62064c70494eb1d011dd6397893e8edb00f401b90571c8210bc828474b807a00e424892068e933b2c2178ece8e57059c0b18de08e0300f401b8f8d1c1610bc7c346fd88ea478c229933b11651b0e005820d22d9113e22784470c6d0ebe264925081ff047c9d983af01fe041426c92e48ceb002c87f91448c83002c9f942df822a0a7c16f461f83be1db22d8c1f50d2e16c430745bd81661d0a260c27d24f2099c88491f0840b2e0c0d58645051a07fc1888205244e2064110c821090e1e6c2604205840a0c440ff828d170606ac3228b950b7a498c30f82fb0f861e640a882208c3f2e542de813d24c516f618881ff051a06ac322885b10a61e6424384c1844204e417d4205a9fe177c1888b8303561914355918714f6081426086c9171217845c744c1851a1c1c353859101e61e8c37b8697091a1d5436186c517122db433684c10bad08161798b830356191456383110d1e0a2434494ff13922e3c56392f90bbe17845c4836b2829025632b8205012a090a056d3070759021e10580ad010d153e6da943f1fd9103635585df0bc21bdc364840c848b195411f8245033606e225dc00b00da45940fd86f8893b19b4a1e88490b7510ee166824f059d0e16005803923010e0e8228daf080240f2120cd3102c2348a10fc73d03871cec524405f82ce05e4739405d853e) (ReplayFast.packedGroup 6 0x163c048840d26823722169c6ab0d460d34388865306b60d6400691ad25564d12107c6a306b60d34291820f0a4e3dcc2bc9048841f157c351834d0d561c4431193fb001a47b432982eb05aa0c9c1878a55041e2a241698993129e2af4560840d0ff9083e10789fa8a471a8c1a686ab0e22188c9fd865323da0034291861514aa1cdc58046158a4e0bac17686ab0dee1b2438886230d460d641a682070abe194c313835b0c39148e17582ed0d561bdc36487110c461a8c1ac834d0ca6003410392ab0abe189c1ad86150a4618765ef84810886146230ac6a3069a1aac388862327f647b41ad82eb064e003452a898b0a5202446e185791ae116e635191ed0d561c4432983970c52188c1ac834d05da0bac01292008b4b03d48d0815902c237d22becf7b080a35b22a7c28d051e279229ac33313ad14864eb828f13cd117e065806c8817197c8874407880e371c09e8d58880f04e40a88f3285f70a3c35f87ad24a50b4e39b89b1143a29d45be821d866600b20d2c28d0c2906760ce86a3064e069410e82d3291a2b1a169c19d0d460c9c10e8ac10c7e1efa10ec40703fe08740ce86a3061e04b4169845f210a0cd43bb848705f60a348638a2285a70674205863f05a5102e203821d033a0cd431f8a19005a282a203c19d0d961a8c00686ab159a101c4d641a5833a00342058aa90d460c9c0ce821d08162a8c19781a508bf14a4096818b02ad06963518327033a1b2c355834d0df613f42058aa3034a2862205c6cb0d561a8c1a686fb09fa0674193800d139a102c4e88aba88171b2c35586a3069a1bec27e819d0816287439b8a1888171a8c197821d061e4be43e287790d0206960ff86a3061e087419792f90f861e6484881a5005a1b2c355834d0df613f490983fd033a0c9c5b785990c9a16fca318391067e257a10ec6cb0d461aac203821d262a06743518327041e0cbc5528335291a2c1a1f4c01b05350b4e8638b78843b4c544fd819da62a03c40ce821d218e282210ec21d262a03c452d819d81e2087498a82d30d961a8c00686ab0a46067484f83e90d4a0e04205855b08be0fcc52680910a42102484b85552836159c6dc45218fca1f8c3eb84871516169222fc00d05a64c5410e80f10d961aac0ce909f07d2102c2ad83810d4a148c232809108121f943eb85a511ea177c9468737148d102e291855f0902102c2328091070210242a787e50cf227c2205c55f0902284c22f87fa833b087429180f10abe4c5416986cb0d460c9c00686ab0b3219342dc849128c6067493f85cf09ce50e4996801f07f20dec439809f212e148424085350afa284c22f840a8afb1194205c0910812354c3f381350af90fa610e852301e20b4c3518327061e28f44f783e90ab61cdc52043e983fe1c1c51e864b1422102c33083e90fc6121c419861d0e6e0cbca468a408cbb00340de930105da46ea10ec6a3064e087431f80f113d918fe36586a30d56101a10ec6cb0d461aac10e840789fa1bec1ad88dc851307fc1468b86843b1a8c078931513fe14bc16987a90c7e07fc38386cb061e1aac10e8a310b221a941c0800728c60a24203800b212e28cc09594a71435101e4ff8a0f29061984203421d89221a8c07888910f524c5416986cb064e0034355864d0b72087448b8a33033a1974a4585cf147650e435d801f07f2515c45085350e8d126e01d81f100d90b4e07882d2833b257ca1c839103390b4e36586a3064e003435589770e0e29a44bf91d105a6462427e897912ea177c37d828f069a220c4c483330d7e47b44a3909f0b221a941c091552076126c40c4a69801a29a4006873713052b364d887371553431c4db4aa3a18e2b1a54ac73713d92a2e67a85df230e2782544c737143929fe8608ac094d71cdc4d64a69a18e262252dc73714052956851820493a31cdc56049cd935a1cdc4d849b988f611e4036445b8c4e188c01b803d08b5086e35286a9148108669958219042a086c6c74219843236024d7c9af1ace053c7b049af828a532a2f3c3110bcd268e2bd857920dd26864f9833313c126366d381431ecd1e9619a87a493172634199899285170a2c4c545a38b46251a151c2f3040a0ccc151494d95d227e456e899f129a103437348d391a626624c0c17d1cbd255e4ab867d0cf23cb24abcefb0cee3c024a8c6791fe5081651189b7040a2b1a3dfc73715750a8e52b8a71131a0a8c4ec47a595120cc456a47a38c52188c4a8461583fe0c44110c1ab0f460884913453b8c7e06ac3d189410d92265a145c3330f49083e10788650f7e083c43491850d561854144828b0a7652c452a91870bbe489c35ad1ed155514ee00689910a76262a30ac00d1346428c107861515521cdc4d74615955e0c9c30a868f2455185685f8b1d210e1aac18e871e843b1b24355864d0bf226e2107c981041e087485186150d921ad486b8ab28d6b003433586b50d921aac146831125f2121c38f89568c2b08744d7821d041e185446c8b288c2b08744e68981043a431c4e485378bc254d20cec19d0b7d08764c0853706224be43e187990c2a2c5410e91ed16251c7e32291fc8d6b1b244d046158e6e03c458045378d5614dc30a83270e29185639b8aae8a771aac19386b4841f083c29bc0f115f5083e1078537218e2bda29bc73715e1083e4c0820f0d5614dc30a86670a761cdc38f83b31616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431c006419d891e0fa20abcde71dba058472d400d801a03c40d240ab85060d9a006c6ab23a2088400686a3061e0c9c0ce81a50356086c38280ab073e275c4f389790a42123c35e93d10f8247b49508a0081570a6c110800d0d460c3c193819d034a06ac10d865f0a5e02ac4ed897d13d60a3c19986bf012252ac0968747141a055c84c946502ca126444689011a8502ae8f686a3001a0c9c0558977012206ac4ea81a50a5e0884187819d0436197c4f785a9041e421c47040ab801a1a8c1878327033a02ac11081a50356086c35e848f0a5e1c141698975051e47b44a385910d4a12a43ab84e7230a510437f42d3834a088400686a3061e0c9c0ce81ab05a6086a14dc221001a1a8c1878327033a06940d5821b0cbe2a5439b897f0546289210dc9f913ca153c3558989145e1b14247870723a2507c504809123da290410d85910b521d5410741ab834a0674355927f230e139c2ef81ab23a247b414d439fa3a227f20d5c6ab0e22194c110865f033a1a8c193800d08121aac006819d0156069493f86cd242606ac8f687110c4a194c1cf83990c4e461c2ef84e707e6289c4be8423070202442468db72836147a1f9c6a3034a49fc27386ab230e177c8f6800d064e088432f848f07d227bc1518946873f461c36683f30a0e0cfc1cf90ff020110264f38979054627f21f9c52f13fd0a6ea0f829a8357157c0d5429b948228bc504848f084506ae93f80ab0d9a484c0ce850b024204943559187269a014c006833f073e0d9c164864d1092092c0e682530b7e19d42d58636834b08840ce86a3064e00340d289e91446285c169897a834b088400683f30b4229540d281aa843b3edc14f900883570034535819d001a26ac35e86a3064e264c146830f0356123484c94ab134d06ae006819d13561af4351832713260a3438285d50f820cd49f341a5801a1a8c1f985a114aa088405583270d5606ac0d288cd043a49fc36691870e6e0f9c32e8abb067e47442838aa5073222dc1b392b30b0a0a6a10ec6a3064e067455c865f061e1aac52b894f11c221a484391850a75069635591d1015608841f9800d0d46168452a81a50d921b340ff81ab061e08744a08537104218543cd9090843b29cc10e8afe834b18ec35591bb0bbe06921f9c6a3064e0fcc8f68abc87e700341f991ed128d0fce11086a3064e00341f991ed04090fce0ce82d323da2d8a169c65f05471af42a2874684431a8c187800d0d560a8c16983f314ea28744d886cd230e177c11091ed16f908860ff828d0c8a08821f9c2a3033a1aac07889e1145249fc8c3848f09ce177c48983e923a2280a1f4c52f08450b4e35586a3064e2b041f9800d133247b456c90c123a22aba151c6a3064e0a8c56080f107e50a8e351832724ae02ac0ce830f001a1c1c1518a1d149a260c51481ff27a2123c3e082d3148624249438a3d0b221a7a169c48f24c21a9448942a3801a1a8c187819d01560c9c92b80f10d5626c45c793d10f8e121c43582a3170a1b24484871f16f90a8e4718b668517123c362926484273b8c0a18d50841f0e0440c87950fc6455420482130cf65072055c2d30d460d3435587110c464fec8f6865305d60c9c0558615081a03c429a8a0881570a8c16991ed0d561c4432980ab04b21a3424686a3069a188c9fd82ed001a06f431c835b05d60674193830f07d216e4291828b041e262a291c52301e227ba2dcc205133e27e43218adc87d30a8c8f686ab0e22194c05582590d460d3431193fb05da00340de835b06b20c9c1f482050b720e047f78fb91efe1e9c33e814320ae4d046db45b981e229021f4c2a305a647b435587110ca602ac12c868d091a1a8c1a6862327f618e41ad82eb06660fa429180f113bd148e1c08f7f0e3a04d482f85151e410fa61998707033a1a8c193830f001a1aac145898b14da27642c886bd0d4e0a343aa91fc85470b4c055868d091a1a8c1a686ab0e22188c9fd863923da0bac16a819d064e0c3c00683e90a5e2954145898b041e0ccc15189d887d31a8c35587110ca60b4c1a6862327f647b417583270c2a0fa4206c0f113cd0fa619a80f1283d0a2e3518327001a29548b58abc841f1c142c8894f13d22ae48fe86a70d7a1d520d0cf73026a3c6a055c6a3069a1aac388862305da18a4312835905d60bbc0ce820f0dda1bd434b828b0d461aac388832705d6189410786ed0d2e257c17686f5069a188c314835905de067428280ab03410ed600e83e88157188c2ec85d7113a0ed40559344853702446bf8d7d07fe35ea145c50b07b2175c0d0c2690342074a107c6a3064e0bac1a68359041e1bac35587110c4a1a5c31486270c4609a40d0829b074a147a107c6a3069a1aac388862327f6194c8f682eb05aa0c9c187800d0dee1b242dc820f05a6103430e828b0bc2153c5048b29165e148c590461d93ce265c55789551556148c4c845e185d60b54199828b14c629944eb8a610bc20a3437346158d460c9c0068a55154a0ccc52e440d85a61aac37b86c90d460d34388862327f647b41ad835905d60b54193830f001a103452a861513d20ccc4ec461593160a8c4cb894f157a2b04291c5e10ff90a8e1518333051a29d453886790ff910368f6852f081a03c4291838114820ccc4ef45239fde418433c89a1251d103629786ab0e22194c8f6894d01e226844f6897713de) (ReplayFast.packedGroup 6 0x25e24d3c14702a251324c5c4331c91235646a89a71dcd23564d388d48a23144433c898a9483100c1ff8d68947b38b40b08eaa9467066c31b4a318cee19f47f34a2f8d0a4d3437c448389060d9a50dca1b06c5289e33e88a6944b0a5c0134a1ba5120d9a3fec079060204ca02ec05d0cfa1ff250bc153028e04f4770486d906a4a044364a138686121a1f6c4210ca647b421283ed0729016e02d8eda942342ac210947d092e0f7c91e45a78b4e54c2505cc6f028e32fa31dc0c10c7503ae01b92e100ee03aa4ffc15102a6353a4fec139027a04ec6d245bd829e356a236c46d0b7927ee4ed8e651be205e478b49db93f6276c6ed49fb82e605b475a49eb95a627a639f8aea93cf386477b816d1d29174e33085d3150d264e7558e2d02da3c32376ce1f1d3205b477e41559ada05547b145a5a36e19f425dc9930b49034606884ba8bab1bb433c85d493cb431c28445d38e7e174a26fd2810ce2137a223c447049925ae863854d0a111fe63fc867912d5278633e802a9097279c4f24641997e19f468a415782ae27a442589e10c81264e4f5899293e308cca1f49e78cfa279a4f7c59b0b32543c44249eb828e16924f4c67d02ad279e33b8ff693cb3fc433c907490cf219c7dd49e182b6056433e8dda909719f4425415782ae27840ad81591ba127866fd816d1ce5212e73e8e0502da3b9a1dcc8390771169679481351f1508d611a85a5109646824efc957026a1a7a4edc16f1c6d27662ff806c910b4d5444286791975275e6de81391e511a7e7c7869e93ab058c0b38dd4939b3a040bc8e0892d725ac78f81591d79262e4e68f4b029e358231cc6391316378a4e8c42107be0fc24e6c143028a361204ec079013926b69e9841e87e3108400f83f11fa9268e719842f204d238e0a381431b9105360a6814b1b41229e45381471345144628888e293573c5409c8da8934f04d40a18d529347050c6c6441f8c4a18c420f494f929e3da20a4cf8b205605246de40eb8d261a4407549a182763baa4c9c13d1dcd16ae1ef85aa9317059472a497d80ca018428742358b4a39a2112c23504491f8e3f18f8a824f049c17848319062465c09d942c8a2305140a18da880d701ac288445f83f6117a4bcc1431a8525c66b681511f1525ae0ae81631cd90e7e9b2839e92d3050c0a38dba914f229c7a8495f8232440211bc01d0371089e11382370c6d255627c809a929b25340a28147206d253e7a5867b1ec525367b481531f2d250631392549227188ca5048f59282244c47a4941828a051ca27491382a638c46b848f59c623592471cf69029e35d2470c5ef0bd22c6a46ac1391ad9233632b84249153050c0a38d2c914f05446b0489182a235d2439c65f16a921b6338820690d719ec81b423b9d3a3fec1588fc4838308ec0e048338c4e51a2290c521146d1f9e41987e7053e3eba433c29f2019017602e8f4890670a743f3405980b23ed2410c969235e05fc8c78df890332b3ca238bcc8ffb3d6c14f8f3e8fcf3e9c1508ffc817702ec3f347fb82c6058471b47f98ff205740ac8e968ff33be40b18e5a8177030405d47e78176031405e8d6c8fcb383474281791eed12a615582b11f91121e25484868dcf1b9c70240eb81d6229a3f1cf510cf63e5a3aec1691b9913a66ed87f91d6911b6060846c890f13a42438de502f2395a2dec5bd08d9192e0ef81e51e7116f6062864a815316f43ae80a88faf1e0c0d8479580621e523e1c03b03da01b23d6c7ad1d0e0a8474e47bf853e39ba275c4eb053a0a7c79d47ad853a0a7c74447a7805e377a3cdc79b1df205e472d479b82e605b474b47998ad2268a3cac02f1b9d1de62ad854e8eef1cdc43646a58d4a28da3abc1150226042c73a475587920e1a22fc03708bd12a624384a902ce058c6e64747822e042c6a0471f816602fc70e46ed9b2219dc6c540bb8dda02ec0618d8a8ddb358405f8f4e8ceb19d46fd80b31ac11aee35d8e048dcf39f40bd8f8c8d771fe47b746ab82c2059471046a7806e031c036446da59e11b470e46a58bd22ee234fcf4f0cee3d52052c3dd01491a066fd8e7302f63d4a33ac0bb016a349a32ec65d12d61ccc4b946618e721cf451b40a581a6029232ed25d0e7225c2326c66d28d5185608986148c9702dc70246458cfa40b2321c03d07aa01b2320cdf102c2399231fc217128d18ee05b80bd1a4918e60b481611db118760b08d448c2b045c0858e7e8bc3058c6f145d982c2059c75e40a5a7b202922ebc4d7020d175633e8dc08ba728dc10f8a9c8a9f2f9c2a7876c8b7f194435690ac8b7315c42b38dc68b6b16d47eb81df1f5116d60f081e51f3d16a614e82a11f491346268888c8a9f157c39b8be68a7707842e945378e6e28da29ac6bd10cd148ea7d8b728a432924232846315e513b66ff8ee102da39da254ce611dc605846f64487890e05cc0ae816f1b9d121e274815b02b2375a0d2c45d034a05640af8de088bb11740d284ec88bb379472b817b1dd9115622e845511aa414222ac40307fe36ca211d24d06d11036338872488130ca485343f38246035c32043e9840216643288636845308a40cdc19b03690e7e318862b08a9020e03f808304d90b4e06493af0896508a14dc3c928ce11a2110c19904a600ec1f085b321da088c45493d484374b9498d420f824a142a0d5cb5123b906960ad85b4801b)) (q (ReplayFast.packedGroup 6 0x1ccc291499581c229823fcc7f9139a5202471c8e306360c844f647a58f4a296456a497f8d9a3daa24ed33d093a435218fca3914761cbc51a43198632270c18f8994863328e44f6831912fd270e4e1831115a52bee2508e0695e72de42418b7295c308bc8e34245a17e0912567ce171d1e05847a14acd8ca651f2469d3e311a5291e5238a4895732ad455c4ac78a56149c5c64abd81a60eb2402c0651009263e4c78331133d2ae692f91dc956b0cdc8ee4aab866a2672554c1d105912a960b181671bb92a7617586fe952b3e4476881611c9929ce17482e700d915e61918976848f4e5c03c82468ae73a047c284b31f2115b62b68bde8ac315842bc85650ad23e422b6c5710ae615b47c445618ac229ca2bcd0790af23e52539c56d0ae63e4a4f0c9e102f222a2536ce0b02f23a0a523d2f7171d289e16e8181171d284678e81391b61281e5df876302a927864bc8e80915322a4704495b9e3604e46d7493f800e10141ff8c069277033424448859daa51b4799480b82e605e473447f98ff2058c0b08e3a8ff33ae40b38dde8feb00dc01e84528ef339440ad8f328dab4a145c744bfa18e12fa2adc01d1569131e51a80f116e512fe25f84c700ba4a1402e84bf098e03c493a44c780ba003485a44bf80ba4a3a1f6c93f12ce1cc44b0405da1361b5426390c300b9095e0f9922280bb1de436a855b00ba0d74195800d04ae4a2425f943e84af0fb44b885210e66095a3c0d1370e211db65d79434849b020412646d58ef201741a7800d262e118e240876c84af1b54508846315ed093e12b824f0bb91de684d805d06ba1de48e7805d13e2156c4b587e508c225c23bcc05d0f02473c2a78501006e1de42a7478180ba0d3ca4687810a02153a3c0c05d069e0d742ad87f50992131c3c08725090e18b4311928908491fd602e834f0fe91e063c0805c8feb4c5c3c047e58fca1cf439b8b5e8fcb2d343978b4a8f3738a45548ed502c239422adc05d07c64d1c5d5855b0aaa12e22adc05d07c64d1c2ad87818a9e1dd43bcc503116d1d760ba8e008ddb24ec54f46d588ca2842320cf17027236aa2e7c79b15290db61b683c10745117622e8e031cf605b4772445d88ba37bc0b08e6288bb056c0ac8dd8834b069422e895b02ca1d72120c1350481120639f87372a09025609c895680bb173c2cd8599000e54dc1bd8095110a27bc20f951b07ce48240fb864122ae473c1d684f7000e0dec20f8a271016017204ac5cf2a6e0f8c04a8779000e0dec53b87810901173e2e786ed07ce4e7493b806723da18342a786d521851bb62e793d724b61bb452346f5910e28da376c5cf2136542a34fc49121550fb61f684208b9f1bb426484c300721a7c377850301c650842e788d08ddb29b434f86f506ce1bbc00680950a061b2c28084f70326033c06486ed092252343fa87e50ff225ae53987370e7a2cd23fcc38313c23b34379c1791c911bb6376867d12d51a7e04a884b14da003436584f706ce1a7c24882eb0de62a9434b87f906020e948ff405d80ba15f4503872f141129b61a880950d96124453686ef0b4a2a74550ca2712e129b61a88095148d17ee2fd8ea2945f1a2c51741a58256069229dc1150a7514f629f853c85bf078416f400383ae000a214c10b08511ff607387fc873f0e7c53641af83ae06ba545d4d30a3928465a6846116311fd650883f10fe9025628080952136120453b8a8a812b426c04a4a959c3637440b78de689071cdc3978b76876b0bfc1b340958a02120453b8491152a0fbc85583b50129109e2138737187d0ed6a1482ff29f2120a04ac6cb092242ac1f7800d0fa62aac87883a50266025417583b4812b124485586cb074a04cc3e9800d07de1be404a832c884f30c455040958cae02543ac842695571ab41968baf2809017e7a6805f1ba2058c6fd4aa982ca05a46ef4aa58de6140c44482b728412a8e0af81691be92a7634b83a50ff91fd61d287f502651f968758f990fea1f4a2f0c7e50bb2178225fc4bf21551db63b694fc952b426ca77848095174f4c3c04a899e4604e46dd4a8781ae122253ec683291d29ce58b872f163129c630192fe94db18c4315845694d70f641db4a6982a234ca531c1511a49295e15582a91d252906a3280810a391ba61f386e90a1d1dde164849b230d1dd63bb8775128925467fc895120ed2386470884a87db47b41ef83ed073123860a885d48f6b29048398dc70802417a325c64b1e6e07847a4441591c2295a132c37b000e099412e841488a316742cd86310c5611422bec57d0f6929065208db907fe36fa520c403080a416250bc6230c5209a22beca410af926865318a17028a2682531ca171eca04d4788415582aa051c09e8eec82ab3ccc09a8f94829b42bc91b830c829305240a6815494c3240447a43b9877220e409e81511a8d25c6530897094bb229c38f867b14ba29860a181471b792976453871f0cf61f8c0a88d6c94b734b409c8df493ff04f44ff419f803a067c4234309a15e48dc1844a57964a2c7a340c3e30d01262e4c5906294ab035c2c29508948f1a7c0a3884a93b73f74099496b93b63ca2471ca7d15a52246425813d12ad1c7e47188911f2d18e64b591d68c0f19d433c86390c0d1aae05e871e8d03033424242418286090233ac6ab0d0118ee31d86748d571aaca258e9a934f2efc4d38e2902ca) (ReplayFast.packedGroup 6 0xcce22685590aae108ca2b8333106a2fbc92691430be20d6c2928a870c1a08c49fa86d30e4a244c4598317072213dc80f8a391b4a40ac435840116012fbe211844d0ab2155c4538a5712e219f452485090ada49ca52bd281087911362118333089a17c41ad80c917d64d1438b46b794ae405a226c42306660d948d688a718460cb48f68a9f05ce113433e867912e2458438f444d953e2924a0c90a10c0a1c7c5f7844c86670d54199442397f6108c5fc8bff0d6e500c959807d06860d84606c32d138342a48e846b788462fe4338c55925ba1ada211cbf90ab22fec8a18a870aae14949268bff084620d43068095149230147838139181e365a211c42317f215645fd9143150e155c292924d17fe0d4433890bf0c1e30345944671862e2ee2211cbf90ab22fec2ab8bff068619c48a18423150e149439286d31381304e36f86e3201527064f589c097732ca45de8c1317713016524929d24e521ae4358fe297ff2fe45ff8bf90ab22fec4158c0497f72fec5fc49ab9492234c5de86e5135527064e08c1498474eac5f54c1d88822a1a60dc24517d530667158ea502da3c2a4e0c9c11826190260bc16d1a55305678c81391b59304e3718c24982327fc5eb4b65a7ae496a4b4cb6512d205446b547878ec60cb4a0d806523da1e1a5d3c1e503be3e8a5ccc59b07ea4ab2232c73f086a1f9c2328575174d2b9618b89eb167110f621e8b1d05e101ae035812693d72b942e98661066227aa572d1dd06622b945734a9f95721e9439f873717320cc454f4c0f8dc21b8c79881391b89303604a8a4911a61b844d54c0b8b9e19f44fd4c09863a0c4c4cd44238656108c1224c0781fe121a602d24d06a221b2600c0cf0be12ffe1a1836097f70d0c1b34bf98902148a5fbc32b17d52fbe2e2873517a521ae435902a96532fbc5944bf584ba113a5f6c1ab23ba2c5619889f2946328c481686791fbd1956948865523e243d2199c34d11e90bee19982fa946b15b429144818902292439a928e8fef1fdc23849c19b2a04e4782497b9e1604f480b4775840648da305c60b0a6f1ccc29b460b94921cd494f8a351382182c58a45218a421f9a11dcbed04763a941568fca87db1dd41f64579a68a15e22e5c97b0b952a665248a4724ba2a62270c6cb1f8213825f8cfb71fd2085c6d74bef829e04ec6a645bd827616f25f6c23b05560aa47484a5782a23672254c4a914ae3a825f3cd9302a240025f2c14f1b8d2f860f780468ec3034c3b0429b88620a6a2d1d0391f66408410c85a2964b18c4592497792ee357a5efc22b047a18da45cc4dd007a22e25ebcda502723c425e8d06d0946415a5e6d07b094641825e5cf09027a05446a64579840215e41214bc587820f1482e499d827a3b8a4c5c3cf0786419a4c2c985131526460a381451d5d261621684311c891b0637286c092f7050c09a8d5492ef050c09a8d488af349e48848266862f0c5c4ce857888cb1f9c18e831308ca26424bac97712f626140c089749783442488d49d98bfa27625decf0f0272368a0a0c1411cbd2ed65da92829777015402982f097733c3409c8da0833f06640cf4bb5a3824ffa5d6c1f703692eae0f7910a95332a645c64ba7853e3ec2519d03109663ac2327d30103ee193c5194ba582a235ba5d1d06309663b324dfcf910286370a4dec9bd0e6a26fa5d0cba10e621cd4527485d812221722bcc31b0af12e86529873b14a12e662af8beb21462ba439f8aec972f149c2948b06862f267418b89f6933b0c74189832113392e2639b87311761261e3988a4a8647261c1918321131112be25784b51d5924a64948a528bd717ac8274b2d9b3605448074af995f23d740a18d9895f3051c6b14a5f87720bfc8d649d3965a1ccc598498794a60c744e9466d8cda09b22a0d35d0a81206640c8be4862f0c4c18b8986875719ac1d585fd28dd1eae57c818114bd0ad614792530f560ad25c3c8570ded2e0e812902309623aa25adcb570e662d6a3f9c7f30bed2d765ac873916b91c0e25884af1d911b1636287028bdf17bc9134b7b8dbe1b848034b6f8d921ab497e4b6592d23e125b1c0b9286d2d5662e8c7495a31cbc568498d9906050c6064213842604e409a8d66841b26340a781451ae5068e1068297034502a601780a896a3363c0a88ff4969b40e437090029697411c33e8fea968f0c9c5f54b458d0e1a3437c4b418c7e3f6259ccf0b02723672594cd9302723c0a226ca370d4a113204ac0950ba92c96313862d07de510a591c8bd0a3d1a667ae829f1e8113be34c84ef17691a6634c8b90963f07d40da4b1d80d24baa014c0291aed202e4058e3b1d7205b478d480b901637d40b78dde962f2c7c58b8eb702da38e258bc16f02e637723ccc79916452bf658e8b1702de37821f4c3e9040245d23ccc79915f92c8e3cc8f930ace3e2231fd1151f5618fc6ce4b21a05204ec7934afb95f637f2447c1df03ca223c4248fa6963f37cc78c81791ccd2c760b98b16882322742084b1980ee07340134b179c7a3c740b68eba96271b3437d8689059d2a961f0849a8ccb2a9433248af915e03dc4834b0996120574a644b099e3a059c6fb4aff8de21bac34b4afd8aea15947c64afb9dbe05cc7ac4a6182b605646ea461d9ae618746974a599c7a3aec0b08f7494732bec81749cd92da2e7c2a18b4c93870034291ca3729fa))) (q (q (ReplayFast.packedGroup 6 0x18ac98141e7a4622cc42978b9081a303cc002925d0b36166430280070c2e206406841a9a4ba20620c3d25d13a504d600285990b362b5c00285990b362b7a086c4a7000d03ae27e84be81a3128c68f4005857200140928187227618ac00282b9030e1a2c2cc859b0d0a493492d950f01921be48c38355040d001615c80eb01a219c400283e3030e426c53b40eb81a219c400281e728660ae41f181870d161a140d494e32732259437c40d18572061c00283e3097e538c517850a800b001c1bd80d127220ae40c386dd0d161a4431986250b3616740758135097e1404281867103ce271c00284e5076e0e7c06393c50d4e09ec10881d51f064f742e181f5021a271413a863d220504d607582b9030e18ac2288135131a25b48ef80f2826b03ac15c81870c56477c09a80f281d70ae40c3800706f603ac25f867103ce107c123852281d71834345868501a21be415c8187000e0dec31880eb00f21fa44aa40eb83ce0d64075839f077903ae315863301d62f3c9648268877b1a2c31587670ab9034615c862b0b4e477c079818701a219c44c684bf08a225b2068c2b90c56169c8ef80f307ce061c34586910d0a04d425f94e50a06079c0688079077904d622892dd12da30b4641813518ce271c33445a78c1a0ae44d682b927ca546c1d6809b00364ee42d342b98d161a1437d82b90d260194a9d91be8d27061c34586850be21bea15cc2b922de166434586850dee166c90486fa857318348ab800706f601e431889550d161a14a8d86f6830f061c15c466982c231322e9cb6918fd170e0198031186d061e2e98187000e0dec2e1857f083e4e2409743bd903e0ef22e1c5c30cd10ef6319951b108d079e5aa8c5d027631420c3d1570ba6271c2ce859b0a92152c1de93710a4608444808015000e0dec2a6800500f2170c34586310d0a19a428385050afe034420f89551416018ca8d89ef0df24e449ad81e7272e0bac1a691a31572061c63b46698d1616642cd86850dee163ca1586fa8ba718342e1c5810d0a1a2c37d91570a9620ac1af862b0c662d4a277c0e1120104662e18926821f015c02a94bc821b0434638810f186504360868119187511ce6038366871b174c8ee430b9b8604e4797430588e60e34349863300b613bc1858523071a016c27786930c660c1419e929117d5148e003837b283650cc20f44ef871a13bc239805b22ae4f1431582ff2512446a277c32500b50e361c684ef064e016a1c6c38d0da513be02d8beb071a4a9226fc69f0ab90e36239805b09be50443b486571716016c23984df0ed20c94a088657019e1dd43b7812500a649348a180790a462fac19e93312472039c44c8637071a13dc3f686690c1e1bd410f8bdb09de41ea337c1531095148e60e82d089bf11cc02d86a509be0c9c9d5852289bf1a94239805b17d60cf450d82312a922eec3b18775064a1ffc1b2866f1192122426f46a588e6016c9708fe1067213143b1806310da016c19c84731fc213145a383648a4713148a68762826f148c15582a91a6e396409b8e708a471a941568d831e8e04dc779447388e6016c897852308e64a9402d46d3a25e016a35bc6b702de058c76f46b79cea057472e46a59cf234ec09b8e608ce34e2c5f9814f18e918369ac87f088e711cc02d85d98bb244849248bea8c17035c86d45d9867a15ee8518bea8ae33abc0bc8e2e8a4b053c6de447388e6149441585590a45149623985232386016a291cb4700b5137e2b686f488e7016c17f832717d62dd42ab847308ca47ac8f48367250208c2239d2810a19119623191ad02ce05e453487f888c722a40a38a62889b19e45ea443d88461b8c80244238dc21b7c7ff41b5a9363d5a035ce3f0bb23dda02dc05b00d649341ab835d01aa300c0da842301d610f4a1f90d1246e007426f90a717d5108e0da806b00b6035492d835d06be0d5c9269143165210f42118559106a4a048618a870c1a2b943418bb9135642fc38c87130b7a1a940de846488472ca4926914317d642fc3078463135506d602d8b2b0ab601ac02d80d518060d741af8357249a061421e81b508464a049fa89eb062e1ada211cbeb217e1c5485386830d12148c3058b97059a2a7c91d406b80d6108c4d0443d84fa016a211c05b00d6034e59588f480d7016c13e832d00d64a2404c89f100fa2702035c3b900b609f4196834f06b246b48f68af917f2155c2ac883523d64a042868bed0c0a1c7c56b86a50a4e278202dc05b0846300402d842300d6034c118843d014226841f78c0c887b10f4338805a887b01ac5fb89a085d342a438840d381a6016c2ac92dd0da60cfc21182e900d61c94316851f2766121a069c05b00d6108c17382e9087a034c19f8365065a11344ef8a4908e649ca25dc735256d11ce3e991ed097615b439a857b264615c45d7801117a511369ce8a3481a7034c9a0844d08e654ca226d3bd21d110f619f8bf706c90cce72f81611bd501ae02d84230666155c2ac9281046201ac21e87630ada4eac37a433380b6108c226833304622fdc3b1444d97d6429c9d5941a8667108c02d85151202005407083330a2e515c5fb87868667034c86d8abd14e60f8c239947f0ab9016e22685590aae108c199805b249a450c2f8835506b614945438231106a1b4c3068725012a244c4698c051779016e02d8a5711aa19f42848c050b95) (ReplayFast.packedGroup 6 0x14c028819305ca015c3d784831102143a3d7c05300ae4c2428744838e02014c02881930b0a120c1728013002a04cca6f87af0f03497432e89608c73220431c4701802600e401b80510136269a241c2e511ce2394399873911da23a431c94f30f010b960298051007a00dc172848303261614006845311b623a438088d689070b940098051013600dc01c81a50e9612b431c88ed0a8a0832172c01300a2026c01b8039134e004c028809b00a600f400c80370072015c0c985852262003422983910f6a0b9424187af806e00f42298973120614cc2e247ab85ca240c2a189368f0f0e7476447018a62171230ec03d00723e1c7418f930e0245fa106c015002604cc01b80390c3a08340a182ff264d1dde0b28e008d9f1cd436747678e5e24ca3b0cfc10a3d1d7e39882b28ebb00f401c90431d7612cc82547238e4623fa1a4c03d006e12cc0b08e4485b70d2416d4749806e00e454a472d917e003446144bf807a00dc47742db85b61e8c25f4723873a256222ec03d006e00e422e46a98b3652d233fc0e7144a04ca2e2c98529e1151e2a3925d16b5122e5ad8b5e87d700dc01e87f507d6122a2a9cae714960c444e545418d5219fa293c54d0a3a146c316868d2605138e9dd82b8886b10d43918a4f0e221a1c38b830f0aa627d4096872d147e1f4c2938a3722ba42645288a15066a199c2718549145652dc2a08869051e20944f193f9148a171442244e38e46293c2938a3722ba294427185530fa6287c3968a3f097228141cb92328a4f154c3e98723149e287c3968a3f0abe149c18284b9140a0e5c1c091d720be14fc528472d8e4647b452747238e464fdc89f4723843e28da2a9d0a30aa628dc182913d1741154e8518a4f086a1c8c19e8553110620d450a8a2b148a0e7488f91d7254a4a0425f907d13c61434392c0f71d911c8e8928a508e3f21dc47a4719826a127c7c08e4302c23b0a35dc17702e23a92274c6bb0ff613a237ac3d714ed021e83480868da70c148eb46cf801a0afa35cc0e12481112622492208d674f5c07587e88d63172422483ba8d4f110c49d46a581d6083a34ec1f526a61ab417843e9847e244c4a083e88d2f0f9424d4693a8ae19ac9f5469188325042345c1fd11351a163a48de08ce30c1483c46618322063c036452d8a5a499a318c23505fe50ea310d01f080240aa2f4c2eb007200ec5894559894213c2241c4fd0c710afe51b82bf056510f68d9856e820f10f408342b389060acc579448385662de40068a370e662dca159c2b31576431c3108b770cc22dca159ca190566120c5b942b396e6431c1598631066229ba159ca37051a1c1c86191cf23ae4a0435886cf16c229bc5b885930bd20acc4228559166d120e5bc89c3090518c651b82d9110d12b65858631162212b4587800d0e662c32318c4ad161e00343108b0d154e4a043d544ad8ce22c4431884ac8ce31cbc58544ada18e2c3216cc00d060a0d2a159c825109a209c3d788230d3a0b6415984ad107d17ce19a85f28cd74ce4229866b292505363b1814c8cd307bc990464fa9c22d642a18bb28c7b1a2416546378e5e2cfa159c6b9056518ce07f86fa848f2cd41238b2e82bf057c52444af970612bc51946318e722c2a12bd45704ad18ae0f2917905c5189607091b5241a47ba306c2cf0252126a2e9c0cd23d10ed61da8368800b001486f45c3800a2fd22d8c0050ec1169e002864e8b3f0014a42459d800a2f7a2cdc00515fd089e00282268b330014359456f800a4fba112c0050449111e0028446838300140e0421b800a086a110c005044103fe00280fe889f00142274223800a088a295c0050b61148e00294a88a0700144444501800a43ca042c005010912fe002914688e7001486e4451800a517a1d2c005074910f600292e488470014970441f800a1d7a071c00501c50ef600292e685a30014168439f800a43fa16ec0050c6d0ae6002869680830104400884485170cc4a5c427b85d609f41b34257803e00941fc88a0849b001423942478e722cca016c335005908b66098b7b2099081e211843d2065079e53282dd155d06de849887083530014065824c82bf29d45138ac0826b04d47af816902ca377209aced31f2504be0f2827482330464097817702d605fc6f2412f82322c2477681731c15046608c812f0eba3b8a097c15f02d237b208ccb091ee9043e3448892821b00dc58c40f382562bf2068cb2310a9016e116825680870bac3bb40418a860a2a003c3251269001600280070086016a002c0d11a42001ca9b80050b32166c02040d1800e04bc09a400781e6016c003837b0d1618ac3128685083e16142c187110e460342079d537021e016c002868b0c5618c434881e722ae4c0c28c941101e6160c086893f0e5a2c12087c13500b61a2c31585810e4654dc0d480f280b70014003837b0b32166c2cf820700b6015401d803d021e04646408bdd190a24f44a48c69036e4a4429589588233016c0298057040e00142898119021a174c2b7890a825f001492c824680b7081c00286310d221464097805a848f0014a974119909e0014087803d007600e42cd8d21195e34345a78118840f54dc1238c21040d091e103800706f6107c002863122ae44444be83ad0c1904d6002859b0b3218140038d1b1a42128c09a41a9800a166c2cc860503523482103c0d10d16)) (q (ReplayFast.packedGroup 6 0xa447e0891701562a948a88253039a1d8c2108659002a167a055c2eb067202aa143c82d05d60ce41b3897f0d9a01a409091b30dfe1ab414343eb824208321cec33b04fa130421183e8800f001c33f4349800e198212bc00704ad0d1600383f285cb001c4ec42db800e2e1a068c00701a10b5e00389b8850b001c2f14241800e22d211ac0070d85083600387ea82af001c2f64149800e174209fc00710f504d600388d081e7001c4674099800e232a036c0071191015e00393c280ab001c4634053800e0b5a028c007118100f600388bc8077001c8a54039800e22da01bc0070509009e00388b08033001c42b4017800e22b200ac0071155004e0038026801f01b4003c01305b6004c00b800700a6014402a8057002a4e24a9987750cae003c00c8488801f005c007401580a6014400b81930291004e00b8039002600341f64013802a004c099803700a6014400b819301e500e600b8305000d006622085b0802f00f401d800700a2004c00c8057027e005c28b854b23da00e42bf839512aa0faa01cd1ed00a2006402b858f072a1214329839c802f04fc01e8017095600ec0288013006e00e422e8099256a434409a413f807a005c255803b00a2005400981330132163c17284750136052204cc05300ae143c1dc9315271100f601d8007002a004c01b8039007a15fc1068241026608d409f89a10132055a120c20d00a2015c02980552a6600ec935420d8076052600a801307720fac09941358b96090425991c4807b04d41a285e90dba005c01e813f041a25cc396891d0cbe123c2508534807b005c01d803d002a004c01b8039029204cc3fc87490ae60bfc1a48990829300ec01b80390469005e0a48135000e152400b43eb806e00e41dc88f505fe11920a4c3eb029200ec029805100aa015c1dc89a1065654ca0a4c03b000e014400a8013006e00e409985490a9623cc49584090136237c23084e905fe0522204c0150026073c09943eb800e014400a80130032015c8f6854b090a0b943298133072a0e76204945c85cb014402b94bb090904d62a6800681e700e4509403b800e160c2c081850a9a15242a5803b01e6014401e80130032015c1a286dd0bd204d409f820d123a1cb429788e905ca0fbc914839509f10b964b98873027a432a106c5310e5e248209fc9150a62258209ac3450dba014401e8013003200e402b820d026a2c944aa839524520b9409f88fb1176254c07b8786827f04fc33b872f12ba248402088c485cb00f401c87230e4a1cb209ac01900ae04d4210923d28f904d600c8057072204d447288ed0e5e23a209ac20d026a118409f420d807a00e45d1906c827f240c39788fe826b00f401b8039122a23ec45d8bd101ee53a422a40f380a2004c00c805500ae00348f693ab072a183c8688acd01e604d42978bcd17a219dc0788896826b24544908733123103ce47288ed0e66239a01dc93712561cbc499800d0e6624ba00bc92b0ece24da003c0070076014c02881930269001e01d800708b600f401b841705ca014400a80130dfa026c0798b99027e04cc10694df21321a1c00b801900ae0d147e084f30c7250e4904413fa8f2001a079c03d000e00dc40a403b800e00f401b8815007a001c22d803905ca137401d893707ea00f401c84dd12562a0c3b3403b807a001c01d86fd05ca00e42a288ed124214bc3819067096a3b4201dc007007a00e417284dd07d600ec2a28539128900ee492853f126d001e01e803905ca1374029805100ae001c0c98489007603cc3cc892481e7150c29c88f68077014402b80070912014c0c9803d00720b9426e861d0316249424188f6800f01440098037007200ec04d839d000e08340d240078076015c0288485073a12fc24188d70026026c1728015006e00e409f80f30eba12bc7358d450266024443a87a3000d12be172803d006e05e4727413f80a212fc1ce80130076026c172803d006e00e41a884af0a1604fc6a2816d1a5d142e25f839d00a20d5c00c80170026005402b803b090a120c47c833b02663cac33e8efe89070b9401e8015002600dc01c85ad0d0a12cc723816d02f23c94241875c897f0e7402b80510076121401e803905ca137400a8013006e237c479892b0d0a1184725816d02f23cac8d38483867604ca1cec03d00720b9426e91d70f550d1632e878112cd00ee91a868d264a005400981330076537c89c803d00720b9426e864d0cba120a09ac03d00720b9426e80370f3604d40a384a10e0100ee00a8013264a04cc01e803905ca137498a803b068a49bc3d54345868a03c4172803d007213749378483113e1cbc4524345807a00e417284dd120e23c448784bf073a3b2c0bc88af068a410a01dc01500264c9409992350d1a0fbc01e803905ca137402980510076006401b805500ae53b42ee85db0f56188c2fc9455124654cc31c879b026a142c0a38701920e3e1c2598e828c731a5494183551f81142e172803700721c643cd42e5807a0b9428586fd0c71142e02980570a261d2c28546398c720b9498387ab0f5e1c0447880f111151c06172805700a64c1c2879315002a004c9928133007a00dc01c87010d0a25fc45780f10a62227a3d7c2e5002a004c992813300a216149358a068e0300f401b80390f3629542e24483807a259c495891529c223ec4a98961073a14c483542e58e02) (ReplayFast.packedGroup 6 0x2bc64683e10b663a9c0128394815f165c2c8829f036101ce0fd803a8097164c2c886e503d20f4c2fb4023857a33140048ce5054a006c2c98591004633b437281e907a617dc41787bb05c501262ca85912811008e15e8cc5058e0b0c15285970b22008c05a82c705861a1c03980af009632cc01181f1057a33140048ce5054a006c01a83c501863384062804919b20dcc3ac8c8d053e4382061c3e50fa231cc060804919b2514c20c8ce902962ff2039c04b1966008c0f8800919ca006c2ca85930956134c66e8035078a0e8c3ec8911268631cc67083e50fa1012e03980fd01f6014467080c309a6124c66e804b017202fc60f810d17f9030e01182bd198a0b1c16182a50b2e164405a407380460af466282c705860a942cb859100e602d615c93bb191a0a7c0d887830f660b7a039c2c705861a1c0728073009602be66e83db06ed01ce163807319c2030c10d8c7280e707c41f287d118e602d41288c1e8097002467283c5006a008c15e8cc50036165c2c8804919b20884646874d053e1f5a024c00919ca0f1401a801b0b2a164402787c92811008e15e8cc5009607840f280e5191a32cc0cc8253109204fc1114009824200240118ca1057a33140f481e103ca33b46468cb307ce126c13f8848804700240ed81d703ba008c6628c8d19da1b6426182b70a060f9c295402383b6077466293ed19d9002609082a50036165c2c98023194200cc0e3878b009231cc0578009183e02d43a183bf0a1e01cc67083c907860f4466c8cdd25ea33b2039c80f02d233aa004c0af054a165c2c980231942071c3c680330b2a4f1c62d80df001201cc06d40af854a165c2c980231942071c3c987e10b2a12ac26484cd19d633740f183a719c210ac2198c1f25ba174c9974049854a165c2c980231942071c3c987e10b2a02bc25584c9099a01246758cdd19da078c1d383e719c210ac21985851276307a057c2a50b2e164c0118ca1038e1e340198595152e316c06f81c480470a9415e82c3058e33140578c7300462a5c09386870435049e09385810a35049e00d85930b22142410786dd077a0efc1718ced0fe61eda011c0af18e60af466282c705860a942ca85930956130c26682b919ba049c66c83c107461f6c3e7802302bb129c674412789860f7c0938ced077a16bc90f41278242012409387df01621ee400782df03d63232093c4cd19ba00d400d8049078e0e2a057c121058a334c057815d2532316a057c4c902d633aa025c1db03d207846508ced191a0b0c16384e2809316542c984ab099a33741e383a2807f07640ee8cb3029233b2011c5950b220e1c1c48755077e0ff467085850f11006e00d811318e5006e00d80230d7202ba011c02318b600fc2cb8595022e037c6728049105201d43a040498036218c676804b0092164c2c885f70bea1b7409381f90efd006e00d811719c90716004807580ea01cc60f80db88462ff200dc01b015f042c61e401b854a00fc02485970b2a164c00d8c1f015e036c0708c5b00ea04540048cc50f1a0af40e38ca0815f0a9402580490b2e16542c9931b08ee12ac66e83a30fbe1e440e380ae8037012c02485950b26032400d931b08ee12ac66e83a30fbe1e4423080af99420af4011c1151989006e02580490212165c2ca85930046006c07e80af0856045466282bd058232840e287930fc20e8466e83d90d161042230c5970b26071214ac51f0c5a0fd49fd855c82af042c01883c52a3902a615f81a1001a02a427b8f1a815302a40ab82128153055c15f800d052a4ac408e8193019213dc0548489209d0a568a186dd095e03240c985f124b611840848a110d4e190425a8031027236546d6813b079e2ce41ae8d8703ca03148ce80f7052912d609c8d3a895f04e460b8d3a82af068406782bf249a450c5928c0102ae1d82244c175027234aa230c1710272108c69d445d88ba05d40b88dd688bb37b40bd8e6084f7116c13d842f81e20aca13dca3b066a0cdc4f6915113b903fe57d815d02ce37a2054c0a910620c1422d8213001a121c26480ff065a09ec3d240ff84120c3434480ff021d02a69269143057e003422e80eb06b60d7427b846109ae300c3e880cf12b6107452d8a890616275c5e5898b02e610bc0f2811b0152355a241c1e51235118615f800d09ee202a22ec2bf001a13dc40582bf001a13dc60180cf2476296c5eb8173029e355a22dd0c7057d0e7e855945509de18321b5cadd23da2bba080c36b0dae5064554914128b62b8c1cf810088ab00345764441925228ea21dc7370565105e193800d06760824945915306c20d948958a1688132f9481a43f38a52457415f4099826202621f6c1530bf50fae18284b8850f1a0c3b941a18342051c4ce4271874a24020f6c6890d0610ea0e6c0e3160e2c048638b030e721cfc582915d0565038e580872f0e662c140068b02815725fc41682eb0d9a0ce414880ab2516038c1b381ed07d61bfc7e08051122e07449a540e381ae047434b8a9d07c6161435240ab85d60ce405580e3032203541b086b305d6038c36682910dfe3f0448b82712929038e4bf80ab105a0bac366829122a2072c6018a970032210c37f86fb122e06347ed40ab86720bac1b180ab153a03ac4bf93c722a102ae14382eb06720d8c4bf80ab01d6038c08040ab85d60ce41b3882d1fc20a1c1b186cd001a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f401f4033822a079405e800f00923bc416f82170f621edc3c5879f0c3e09e477a8679006501260fb8f35007f19e4370917a806b355c0a78bd7004a0ee4084811d024639a45e5803101ba00d407c8771007e0d74241841c807f00fc1dc8125061601a41e783c51e522a2421f893a807f063c1dc403587720494185811d1cd201a425584b109663ccc1698a888067126c79a4025811200cc52d80b3004900ce044814f17ae0ee409c80c906b60d440198bcb12b6064c155811d1cd100ce04482a5077200fc18581390066053c5eb835d06b60d4420e8bcb12b602f415486e305560cdc0248ef51cd200d48d592b11512220c97886ff12dd00fe2af8089029e2f5c1dc81390b0a16044eb840706ba0d6c1a880bf083a2f2c4ad867d022a07940be8e692562133485b8f22804b0a9409c8089029e2f5c1dc8a5b007e012c1858581080e05fc012404b811204e40a78bd7054a00fc52d802f077200cc024c1170abe02240a78bd7077204e41ae835b06a206440c7841d1796256c0f286e30d820aa4a398f351dea2a948cf403f94b60ee4926914306a2256c405817f25621f44799827b0992275c2ba830a806712ac15280f7256239a2012c35112b5008e2ad81bb23da0cb200dc4430b06450c49d4009819e02b43b7400380063364004804b18e633a40248bfd0d2204f462d400980122ff4012814318e500260198023004a31cc00d8ce5000633640048c3d018e058c0b292dd19a633ac13285c3013a19441cc4023804a31cc0048023187900ce0128c730012013c61e40258006336400d8ce507be009401985ab245e147a019c00319b2006c67283df004a316c01985810d3e083a019c009187a05c4675402599d200940018cd9003633941ef8009187a33ac0bd817d183e334c415825d0ce621f40d9836f2395009600d8ce5024a16043b7815117f9006e0048c3d01ba00fc6398ce1079e002461e80310b2e165400d803318b601b460f80b90aea0094403880d0e821f74053807108d22ff41fe941080db108c5fe804982a233a200dc03f18e633840018cd9001230f425584b1096601246758cdd183e0f549108449088a05b40bc842b18b6334c674856b01720f3c0048c3d0062006c0a88bfd28221da41aa83fd0382089ca1b8ba7196501260048c3d09620124675403f99c215dc1e78009187a05840b18c1f19a609546748cb308462ff420187f7007d01260018cd9001230f425584b3274e3372001c04919ca16442ca800307960e1c24f8ce88093000c2ca8591009205741c3404980da33841f1806f18e6049406b800f03aa0f341e0804919da33743c6834527be1e0c66280af191901be036804b19c101b600185950b2205743aa404f82b2316a025c009187a05640b0816518b6307c95c8cea80071f340018c7300960f241e08ce119ba002461e80310b2e165406e874102c201bc1fb8c1e8097000c63987c9007f002461e8031003605840b18c1f19a6095465980c1009e076412f8ca08047058460f40038faa1e4402480230006128c67240038faa1e4402487cb0eb61f240048c3d0062006c0018ce1009602c406a80c9019e013c6598c1f17fa00fc0ef80931942323410888488097000c67081250faa1e4402487cd0fb2002461e85950b26012c66e846b06da0e8467584ab085616044f2855c80971f243ea8009187a00c400d85930b220f6427a81d5009e02e40628c1f1966117c3e1806d03e633b46508cc508b23232001c1250faa1e4402487cd0fb2204c0048c3d0b26164406b83e30b0a003c289820f03aa1b7425585f706da33b466e83450936000a024c009187a164c1e583c9079a0f046728ce119da337409280d70d2e0d14001d3df194233140018c8c80471f3c3f787cd0fb2002461e80310b2e16542c980dd0e8201bc03a8c5b00462ff4038808d0116307c41580c908560e8466e93a907ee33ac67084690abe158c92d8ce480471f243b58009187a16543e680310b2e03743a0842900ea316c3e788090036108c3b48c1f0046048c662829f191a08bc65981e5016e013a011c07518b650441fe8423183e0dec2ca85910ede157c0118ce50b0216146758ce101720a6a011c07518b61da43b794110abe195c0048c3d003613c42588ceb0b06505a004c02300121ae462d8033827a33a2012c01b0ab233a2011cc73028e33a2004c0231942009408f82bb19a6012466c800903aa07740ec8ced196600ec06a80cb014a31ca004c04919b2009408f8023194200cc0048ce5054a006c2cb85950b26071c3c9878b0f221f8402581f5016a32cc0618ce1079e17343a78bfd016202e43218c1f09963372061c3dd01b20e1205ac025009607d415285970b26008c65081c70f16012466c82bb19a600cc0048ce500364d0c67083dd0fa20e1463980cd014b059c60f404b854a165c2c980231942071c3c6878300923364012811f001233942c88c8d035e084402583cf07a63384676805103fa32cc052821717f9012e15285970b26008c65081c70b2200943c9882f0f22012466c811f00660024672801b0e9e02c41428ced0dbe17da024c00919ca0f2c0118ca1054a165c2c980490faa1e440e44025804632840048ce5054a165c2c98cc503b6071c3c687cf004a33641e58048804b0a9466280231942076c2cb8593038e1e340048ce50f2620bc0258ced0f06) (ReplayFast.packedGroup 6 0xe5c2be8f7f00220dfc1c0837d26e63d440ef8091011a023c4b18879034e03b4077402387fa027c0118d71283604b47754023a566032c179800d2566030c6de80c7004615242a5915d0fa616046e183cf0abe47b42ad882b152e06ec69687471afe0e5c01780b90182000c2518d8d040a19f40ef87530ea211bc3ce8667054609e2011c2f3001a4acc0618dbd018e47b46e385870732030400183c91b1a03148ae91e7229e008c1a8835b1afe36bc6cc85b50e3a045414f88a301664eda065c12d1aad031e18285b9057d030e95991ed01ae031c92685f1037a030a063d2b30b0a370c0018d8d018e11346e440c7a3da4c041a280c39afe030c6cc409f87fa47b404f80cb2566000c6c6800d0cf219f46e48dbd068a3664a2d92e30b0a160c6e194df0dc610d40788ac28187031c97185850185032e6b8934124e219f47c540c7824604946cc80c39b861b8c14f8434813f030c1fe840f018e35c4211941b0142027c030807d1515031e9598dc7257a4acc063898301e226c2063c517064e1a8c6d28a49060a0c7488885811452524450e40c3a3da26644f98a7f15b103067bf92b31b6d02fe24b8378817b297c47a4087804a296a00ac015013102160428086816b0c4414440b18b06182a056c36100060d8a04ec23f0b45013611f8b4080530c945da400386ae0d740148003009a0274940838d060a28b204ec35706be013441a80b10d5a02b40928abe809b000c01480d506be0d5c026800d017e0272053c987149902760c9811d263e024e21391dc809b000c014804d00520d745f590bf01aa0d7c1ab819324b60474a2d928b050e0b2438991cd252e43ec128892d057e0c1490280930a4210d2049c73f11a6081a026c04d150a292439a8a9a809b14dc3764003809a0d7400180290bb101361af80bf06ba48ac001c02906ae450c04e804d00061b74891883517d501361ae90bf001a4d22001c0d50052064c08e925b04fa01341ae835f06ae0304863831700063fec66b823b202a3a9405382af054e024c7d59105016a14ec0ff87b305ea1d943e080bd0851030606a80290326047413e804d0181027606a80290326047492d827d009a0d741af83570dfe08b404e90bf01830d741af8357086a0c5c04980a7047502768e3809c817b129491f40b593da27dc39889f881631b1c05e8904809b0134152835d06be0d5c05a833101823a7435c92b1225e02c2060c0f502f208ec1288e22816b013419b80b5054209f4152835d06be0cc406090bf214602c495891c70f5a0ac40bc8f9b04a2383a060c27d00520d740608beb24920c6410f89e90aa5030613e835d06be431c5f1922b017f043c344868f017b052437c40b5866e0d7401480bd016a28ec198924913d902f65269249162902d639f873d086a00348638a52809b00a41ae804d053a02d492483372146110205ac04d053a00a405a90c7086a0cc44f6873f13e502d6026829d01670cdc19889f8809b0a941ae804d0d724ac48978331016101361ae827d022a0aac1af8357047601341288dd5014e3a240f080b30ed234e408887b70a761b843718eb302923ab2059c1731cbd02c601491cf0f4a2ae4057c73d0e7e1cdc22a8aee815b00a489d40a784fa212201fc4a9007d02962b89016813b10d4049c5a91295022e341863c80e7493c5f4925d0e6610d41898aea80e336c4695817b1a75013e0128f1102e638ba014c02906ba013c13e90a7001a42fc384835f06ae4fd489087170e2a189c4699111102207b402c873325a208141b59539133e43044fc4059981210d2014c35d009e00a42c0914e80530d740c7804f04fa429c9598281217e06f400680d506be0d5c9fa91210052081c039889b0c0a28e483f82050e66057a014c4352a0a00a44a59413066a266c55890c115b5013e02c80d5031e013c039814904fa00e41ae835f04e64fdc51c8075021e48ac03840758c2e551a038c5df00e2185c30080750e5e2b045be8a1d13620cd42f3407597022b145108393136901c61028b95171e1804a8f406f80de3ac4789816f203101be35d89811e1501b60be817f1ba90166027814904fa0d741af8317245649240878058809f09f4140835d01aa013c18b922b24921a2434782db00b3491c19187330e5e10d418e89ce809f09f4140818f00720d7406a835f06ae01b427d8019041a16040278a970ed22f9c02c8b4d0dc2406c0be8eb280b3292402c843480db0d7413e8281031e00e406a835f06ae1bfc1038a49086a013c02c858323aa03cc23c88fd1472185c5c9405980da4cc402c406d8ab601669c28058809f063c13e803906ba0d7c897831718224acca01847d003a4e1402786ff040e292421a80598fce19dc02c404f8b024c92025d41108e61da2024c7a104ed00962118024807f3f342548eb9055a402201ac6cb01d61bea019c3e7093500961dc80c9004a27f41a8895b02de00cc08e8193006a0a9498492b0806b0ee401280c913fa0d7420e835b17960d444ad816f006604740c981e5007e0c2c371811b05c61edc3cf827713ae160c01a403f8772009406489fd06a2256c0b78033023a064c2c0803582ee101a019c1391a85009601a8d57029e2f5c01283b901920d741ad841d179600cc01f8f3507ce0f841f2830b233e10844eb84a30802073201fc3b91aae00940a78bd706ba10741ad8bcb022a)) (q (ReplayFast.packedGroup 6 0x24442e81cc809300741ad8423019201340c9928b00fd0076040842300060d541338081019e0074142806300a6012402b835b06aa0c24001819f00fa0bc4940807b00dd01f617585fd266d01be1ad806e80f70c5c5f082eb00e501be51c8074803b0124040806300ae0d54600800300fa007404d835b019e30041aa830901f208a402788490846130442082eb057a01d406d806f13f6173c2c08a39162e0f5422689a2809f099c99d82688093018c1ad90bf01990076001808100c60d541ad8c0100fa01ec0678309012a03e407d8a3107fa015c1df855f00922c9428f93250d0e25ec00e8581220e01d4096804f0a622b9a024cf0d1dde3bdc0ef804908e103ee1aa809b884621b203dc081019e0d541ad800325664f9404d91f100f609b207cd24f0276255a03ec0cf01e6160c04d807d0a39033604080cf06b6429c04a823701350206031808106b601da031c2e701f2018c0fa80cd012b0d6c0018095214e4acc32a809a81f30d6c0fa8063000603e43b4820127b903e61ad82e700990336176806306b60d5407c8309019903e6178835b06aa247c6089449062d0256040835b00060034aa482f1046207bc0fe891f214e304407c8095225e234a07cd0bf090a24e438a80fd0d064f2a040c35b182203e41ad830706aa000c1f49345010103e61ad830705d60b9c1aa80030192064c07c83e9062e42fc85380fb2932082c90180fd862e061446986050b7a004420a40fb85ae234c0808605012903e61ad8c10819b0d6c1aa800303ea07bc1338a17103a03f4040c717062d01de00e804d86aa000c026820900ee0bc404080f904cd01de0318668809b515c2ad800306aa0fa458f804d0be2450c92692e3019208c403b886d04ce00340e9910b062e1b242cc83a5012e1ab4378839509ee18fc4258ab8809b0d5402680c78a9a4752026c00306aa0fa40c2804d062e234c00690a7002201643999538809b0d540c880cd0006013406381ef229e099c2a591e8819b156c001834500fe099c0f781d32216227417883d728dd01fe415807f213203a409940c7809a0bb404eca9900ea03c4066404d8322156c001835507d22c7c178807701020d2413381d322160b9484585bb0b3251bc844804d012e2ae433c8644810301dc001835507d20bc4863800d0192064c007850501020074990882b00fe08240cd82d702660c5c07380e9012e0ea42a5921d0d521274974863f013a2ae438e86790cfa16dc1024081819201dc131825b08a2020416e407786aa000c1788a17268a03e4064800f003a156c41583ab03a50076178801d040209f44d08355098203240c9800f0a0a01dc11f8913018e09a203bc07725ba4cec42383ab295900764d082f1001a44bc18b800306aa03ec6089403278a00740e9826681f7000c1aa80fb0cda03f69e28c1081f7082ca018c1081f3000c1aa933103a60824897866d105603241d5800e81eb0cec05640ed81da48aa077ced51fa60ab480740ed852e0a6434a813481cb02448de40df967618dc59e40dd829e175206dc48b24ba2d7206ac1ab149a497452540cd886a1ccc9f440cb97662ec43988b9a818f43ec0cc869d219a4cd491440c3853e085c4c140c1830e091a00fd1d10d0e073c32991ed215651743e9808d003e0e52018c0310f4d0106298852f14ce2bd40208b2681731c1435f890d2175027e7b88eb6812314cc29881cc805b2cd45ca8bb7033a2f6200fc65300ca11f4868801f005a41a2046d45707de5152016d1ed0eda00b2041c02323da073498a86530e2e1c4434384b907de42ac182808328aa0c9ca2b40838046073432987110d0e42ac04193ab2865020e01181cd0ca61c4434390ab00f2020c98a84b9060a152438b91ed005a505c4be8baf21a20ca4a2b40838046073498a84b90ca61c4434390ab01662b349d5876880474eac011402d8b1e0afc182856080470ff40088185004623d4a0d89a080470c9c008818b030a0ff48f6800d057e1f4c1cb80230b1e162c46e93410a96061441c92b908c6058401692f3253100b60a38978804706141fe80231072020c01693c7011a152c2bf91e912e2118c0b0897907fe1e3a046c58d134e022621c807f13b500b60c2911121361524040802d177d020e0c2897d0a9216345df80cd005b05a42314023a8360284984897c8023428c008800d07e614bc8f6820500462b0c4d98435005a2dfa011c733143a26c45be85f315810046011801101060244044800d011a027c8f380b38b060c1204fc9b1000600348f6884b28b620140c9915d13661ccc4db408f9dfa19f4794408da3da251c1fe8381233e0dc412c851e810700440418003082d020e8f683fd28ae0e5c00680110046022400180830e2a1c5c34386270a320c142c1802b0c42234c33e85248107004400191ed0ab60ff4a2b8397001a008c048808906a2023404787110c46189c04f85190932020c099409f8a9620ac9a2408fa2ba0d441ad800323da06ec34390991056023c2c1854900560e0c54b828712ea263c433867d1569023e28c86350c5a09b2046c35123da0ff4a2b83970ab600341829143057e2d9404686830d0e1c9c28c813507f6038445c87bd137a14e4338408d87fa1c4431187890e521ed429f89308023008c0088089064e23d2008c02301120ee400691ed004602444a3808907fa515c2ad81bb1e82) (ReplayFast.packedGroup 6 0x3d20d9c78f080a0ffc69f40bb81764ae431d40a7814e06ca0f1c3ad00f213e20f0c0ad00220d92076c3250b0203b20e3c55706962f0c916862482ef071c41b417589da2984199401d803a3ae2093c9f1024e1ab48f0827d00060d3c3cc82b315922efc38e91ac824f000c2c540a7814e1cf439b8126810b02146fa81771c7502160bf81751e3501264428085009107760ee8eeb1c1205d47ca41dd95461de20edc3ef0fa61b341758aad153a163c7e0810f0d5a0f9423f839e83b30bac19f81390159075e17580ac83ab3cf474581611c2506860d094330179074e1b381cf8dfe1bec1f291948393153489e41c7a7ee1b1c36941c59d9a225476041c18b02475a0dec17b0eed06ee6a281791a5d06e68e38698833f00bc5b140cb833e2d22006c00d0195030600680c081cb00340724041801a0102016c00d0059037e00680de814f00340534075801a01d2049c00d012501ce00680728367003418f40db801a036a0d8c00d17d106be0068316835700345c441a7801a2b1a0cfc00d0fc90676006896a833700342134187801a238a0c0c00d2a0105b6006952882cb00349274163801a44120aec00d1495056e0068b9482b30034569414b801a2e720a4c00d176d050e0068b56827f003459a413d801a2b9a09cc00d0659049e0068a528247003432c4121801a29e2068c00d171901f60068b6a802f3fa403e8e988027005ca5780d1061a0fe41fd82990025047e4d0827111e9046e0928032813b003404e41178c621fe2088c82b004904361758aad067e0a1a084c14717490406863801e81ff003407f8bc90a722eda07fc00d0a7e15145ce40fd801a13da07dd03501f338bc0bd8eae81bb14f44e640238242008a032d1a700ca38dc219903e816b1f1407b8539025a062c9774045851a0cd417b400d801a0112046c01f1491008e92886cd0add0036046800d004603c40e6400d811a008c006801f140502360e793ab0ca60fbc1749307262a47b4046943324f902ce059834709423df203ec17d02de05e40b18ff51dfa387c7a8844f1055007e00f807d01ba475c2a680b481e711d4983946523f2152c03f86fd0d26161a06ec01f00fa10d4078807481ab0c9407640cd8a1a119200fc733003e033439c9500819b4fdc39f82be816b1b4c2a740b3894e0d1a052d309014a152405980dc814b4c242a480a529be250c27e80b5260e0334a088011081e035459640cd8a924c1c2c68abd081e2efa052c4fb0a92124412b80cd0da247249168bc3076e444c53e80a4819b4c1c27e80b523ba291c5248a2703ce49740118ae6816b4c1c05a909b01ba033452a84ff261220ac888862d0c6a5044001819111c200cc13540dd8a92501c84d84911f3a13741378586819b4c2405a8549260e162c0668abd21361a044d340cd8a92163205ac549260e426c98486b9222616248da40b38d72444c2c5400f87ca035c00740a58aa2140204dcafb01fe3c140ad8e24812b1adc7828e9f1eb102160b881751bbd020e1688abc810300642c5406f802202b2022c07d0d9e007e01190a3003e020404a86b5039a47b403e818101060cac3838a01128e01bc14680b505b24abc02287c116361504256408380fa42fc0e68181296601ba040c0811392007e8518083010a007c5594085a2ba003436940838106021404ad15d001a0faa042d15d00fa003415f82d90109020e03e801f165e282409680832756269200fc5a1299e428c1f78653001a12e400f82e8810b07340c0873f14c9020e14685ef03fe0c44a53407d80fa02060e7800d0ca6429c25c91d106561a1c35790ab003f0c140468769003d01f6011800d039a03c421a407b8ce60212037ca8d00de2a4c03d8a910e72431c547407b80de2a4c0068a8f0e7e4574540407789fa162a037c72f0e662a440068a8e80132a5c08e80088023048c008406d8ad612841594065886210b471a40638526527a02cc9a915ed014e22e817d02fe05dc6e6404d82fe05f46ef40499bea05ec7344029881205446d3401da09e05ec71d401186aa0d6c00e80110ed25044024804d0cae000c0318057071e00a42ad81b91039013632b941680930074008876f2822018c079401186b6018c0378063009200741ad835500060614178804d01660c142c083e925160c14a2b854d0a2e1524a688053217e429c0088397010628e446980590e664b445594053862e02949a28425018214bc03a404d86b60d5400183e90092018c026805300ee0bc41a5801d06b60d5400180650ab6453c58f806c80ef0b5c229406d862e036c03b806d1c5644d4219901280db0c5c13382bd00ea01b410c80f1131101de2a3925d04322aac89a406580c60bc41ad928a80a7018c178834b06b6000c2f892e3183615ec03e808114910136024835b0006013403280d700ee014c489894108ae44cc28c405380ee013406b819100c60d6c001807b00a601bc03ec2310696025403e8316812b2fac51890bf1009014e03b804d03220d6c029823114920d2c040cbeb217e4c3425d82be80f70d6c03b8355249601340c8806300f615ea03ed0bf100a037203dc35b00dd01de026819100a60c12037c2eb00ed014e175835b00c601da026c063003a04ac1ad83550006003c27a864311360f5c470804d0106448412288d3147101361ad8355030a108447083e9248e28e45c68a1d1362))) (q (q (ReplayFast.packedGroup 6 0x2943d44105a3b21ea207fcfe1064a0e7207dc341013503d692e813e81db1cc409f40d9827e087c22d40cf8676004a060c337213a432c3bd861b05f900e617781f900a2000c141908f0072009c00c86890d1e0f9437b409d8876056a045c0c101150146028834306760cfc04e405180a20d3c00189a080a3033c1a1834f06a6000c12a805101da036407a405181b2014407ac33f0a190146001835300a2141c282803880a31bfc09480510b1d03660678343069e0d4c00186cb01ea03ec12a80ed09fa163ca3086ff01b20b940e740ed814e1c7c07640fb84aa05d207ac34f000626841a7800301ea0ce44ca40f581c20d4c3658343069e000c31280f501f601dc2eb824e81f7029c275818b085d03d61a9862512120d3c0018ae111e903b627581b5053e1eb40b08e10819f09f406740eba1324bcc32b81da819f0cec0d740afa67a2dbc87e40a98152052c39b814881531cbc39e8b9e812b0254056409b8d8e1032049d0c7014e015c043873d085d021e05380f1018d015e8638056810b4c44a63403581d60d6c8a1924d231600d202bc057014e03c40ad40578e362fe419a83370e36024c05580c0804b03f4012811d0326032402b8085209e39440b98f3280af00948a1924d0fa2021c02b809901360afc2b385651641026e04c83551f82146a02bc0252286493408e8057010e03f42044099a1f2014a012c0fd0049021e07e808703260474012c0250091021e067835101fa021c203817f12b502560058366811b1434446909480b71a241b3810f006a014a005c00b00b5022e56a80af15d10036366808b059200d421e400b811a00340058359069e000c18280ab013609440498423013218a404a91eb0152155428640a982da00fa04ac30d0d121a3c01a8107026e025204dc325011a00340058359069e000c05580a7012602a404d8487075e043c18686290c5e092c29189770552084a054c0a902da1fe2054c3012512134428684d9017a118c48b816d02ce06e2046c08d001a002c1a78003060a03040558093066e03b40549289017903b6006800b060a023406080ab01260cdc1a780030e6e062c0d38f72818303b439b87310279026622381a8811b0bcc02dc27d02710036005800d0dba0c12006d0c70119002e8eb800b06b20d3c001800d00b62fe406093c701324a62060c6cd023210f4128808a80b7002c00680ef000622342869251020a1e6484a8b1c801b03bc0058359069e000c5fc800d05924c7c02d80a704a2374c410829f0ad22b3a006c0930182062c74184cf01fe1cf400640ef856603c405340ed95a2056204cc3590dfe0d3c55686ad15c64d2a005cbf909220d6436580eb006a136c37f86ad07b607ec304818d001617241d89347024e0fbc87c82250b4e04e40d1809881b7014c01180eb16c903463d28ab901260cc405740c7971e1d7c06840c583660712060c09301ee00340d5873d0291014e01192ba8087061c0d8873702c900b60018e9b1c42363c0a78fe502f20d447f54023806606442c08003005a0304029801901da04440fb80230086031c8ef80fb06a247c446940438b02161432787d301b65192011c0c100a600b408886ef0046064400c81f7023603d407685050dba16042c28011024a41cc8078fbd01de031408a91dd0c56010c10a83512069044607a80ed00a600b401980c10b0216140088b450dba059407d814320e6403c81a80c5022a0d4409c904f04222ae4152862a81f7031c1a5930506a24ac408880fa81eb03b40298033018200b42c0800300223fd407a8b4502860d2c36392b10265050e84c864e8267000c37c81651fc60d44063828715723fa207ac003005a03042c08ff500223f5c076819100a6049408d86e90dde3f0c10d8e99055a47741a582cf2802193a076c19100a6006436e802d006603042c0858500060044092884b02361ba437781f70436038c7fa8e9902e205ec77e807f1c3d038e33e8ecd1f763f44170900c81b701fc33540538066000c01680c1024a143c1f3858510961f4c1ef933f032216040718a9700fe014c33585c5075a2bc406d8143156e1ed4063831b06a203e2071c52728f200942e280da8183476427e802d0066027484d84fb0692044443f4053a46a03a4099890113a100b601985810182000c2c2805300fe1a4c3e9866b152e156c095819100220494273818501da070407a801f12a2141400c85df02361ba42ff86030dde2ebc1d281350266240434a83f10f6a0b3c048802d01c6010425640f581ea04fe06880f102b903d62988b6715822e3c59d83350cce019419f886e81db475c327801f0a0a039491a80e9026624041f840e581220394061c13f0a5e056a029c1910a36147452086870d1a2c9410d840700a60d444ff40c189fa4c1c8e780c10a5e01d2019c033014a00cc27d834900220ce414886d903960b2a019c0f506a203b40c881e5052205340f280ab01ea0d44008800301da06442c08585024a004c54b82c90066212447081eb14922d4459686e11f7e030c6e541e581ea0d442c085850006004495881e503da17ac59681e912a247741558ed502a235120f4c58101ea0d44009940703d200520f6c125000616140c880f506a20794009830303d60f9c24d932083d7238420741e9832204941f3849b0692079e0fb81a283cb03d41a880ed03221d8c00940f58022) (ReplayFast.packedGroup 6 0x1ff4108833f009211b42c78f8f04ea0ef47bc86db25be0e92024c549001e13bc03c812b0afe119c059804900e6288c5b680f70f7e39d2039c72f219601f2024c1210e5e29ea01ac675006a1b9c33e800c806b47dc0414031801e13bc018816902c200d40a38ed4806b00c40b0802f031200941a6800f120203a409c823d251208e411587fd09de01e40028721028e3a8474c8e8d0b6a0a7c00680a70cfa19e400f85491d9a3b5c36e83bd0d62119c4af8bc51d9100c60a38189004a0d34007890101d204e411e9289047208ac21187fd09de01e4a2b879b000a16d470f8e2700623854390829f001a19f433c801f014e392472986dd077a152424a846712be2f147224025801e108c2778025028e1fe2012c00f084613bc944836700be2404074813904721ff4108855b006a02dc01287950002075473c81df0216468c33c801f0b363dda012d28906ce08f411587fd004900d69448367047a08ac3fe8e01004b00845368005001a013c00f85c117550086019816b02fe373a007c00f016a003c0128021027208ac119823d0092108c01a857f0b6218b428f8687049a0d347e08062809300841828025027208f411580350092026c39085b080930034021c0a7014603c404e4035801a008409c80250466003c2d24025801e0ee2010c9a1001f003c01280210192003c5204021801e026400794790a3643e428e93250d0e1a3401286270c6a18b4981821b0b0e16c402480e5080d003e01a800f06a200340c880030b061604008802118164ec405f4021806a003c09c800d0322000c2a485830b024ac498d8811112200843138635164a090c00f92d51559003e01a800f0a92160c2c0801100060644056833f2562018c0068fc100864ec428f4035860a0044039813906a2036c7e080350192300c03d844b09c20a5203dc03501924ec486390e8806b08041a890c70006210433680350ab901ce1829143249a000c008800f001a01ec058919301ae2a1c3e884430116210460c8073028205e40b78dea8117431c19f84e10116066c054812d01ee397a03dc00d060a431c001800f011604b477b867d1e1901ce0019345218e0284a01807b09bd010e4f3867d1325003e00680b9001e0404021400fa7ee01cc008830f00461bfc047818f0322000c0d78587001e1a5c0fb91f1047e108c88c408f8006160c09d8153011d02fe28f8fc1003d02e618789a0816b02e428d90f9017e069408c888d068251e405a40b9817202fe21183b8804f009c00f40b9a64a0554293930928ca03940ee40b5a1f203740aa40a3812a1cf4006409588b603ba03bc077003d023604880c2810f02ac052406b8bc201aa03ac53b0f0a06b2031c01f0019011608489be806705f40de401987f202fa006c03300320a94006804500c64fdc0af4063801a011401981c900e90116019813f001a087c1594033801a018c41d80c700c6033c09f800d00c600640228b67143a0c8441d8b8f066e0a94095850d006602f42118117012247e459d8667028e21ba019c00d10762e3c0c280330322063c008886f0dfe0b940794063a18e018c0228019054a003409f809501ee021c2a58ac1171e02342a28c4b0146162c84c8ed509ce1234385880281470a3c0c2812d0181021e00c800d027e2b045c780871675025602294dc810f06dc9344063811600641528ab9008a04fc0318bb3178e02d4438406380320a3c1528ab9008a04fc35f80ed173603dc2a2831b10e204b4a5582fb056a1f1406080cb05aa06fc3be81850ce602540c1805101460da488c8138808b006402282a5014a021a022c2a5014a03d406c40198032477400680451582522c0558062808b003450e813f017201141a58b8e808b04b41908731008a0acc3e3930710be486458040b9801a04fc2a485570da9006600691dd01720064a2c807480c7003403a401981560bac3668019067e018c011819100062a7437d810d1f82076496a8a970a3e2c9441940b9898e003405c80c681e7198c5c2400d81e604fc0068731251d03ce07990c7149103d604d833d11b21b1c0e384910aae040c91684e504ae29aa079c00d0e7604fa05cc13f01f6070a006c0f529b60414947813f24ba003405591dd01ee04149478337001a082435e848f027e497420787a901fe03c40b191f510b2214c84383b3296e290c20584510e1a12f41cd84b7107a048a02dc54b0b1500360b280f3027e03d429886a1017200343248999020a4a3c3d4852d155e497413e83ef00320bac19f81e100b6204498f400d820a4a3c3d4813f10b6209419f925d03ae006417581d9001a008c92181bf153a265c2ef85c681e70414947813f0d420cd40798531063604b43a28865296e186c308885105f1006617581110d9a0cfc1b3800d05020a0c0e880270032074a079c0f5020a4a3c19a80b90f5204fc35085310636206c09689bb0e8a490c4328ba90766193c0798a29062a12b205cc105251e03d43d4813f0d42477435f853101720a3c18d828b025a52ac5a1869b01e6041a05cd1dd020a03d409f8531251e1a842078acb091e02e409f816513e61c3c36288530c32218205cc0f51596123c082840f251e184430980b913e5041e32384ac820b4fdc3d440f5820a4a3c08387a901ea045419f81d6822b13f455686ad05d6043c54e854911d6162c0c68c4082230da402880ac820f)) (q (ReplayFast.packedGroup 6 0xff43fc84e900be19b45e08147006e13540ea80011c0246940ef819e8043004c00c801d002a1d8c8d6401f85020a0c00f401983c202b401c8062802f005421180bc802b003400c801505060a0419780170026007e001800d003e001c013401f800602040314017801a024c00f401580c6024c00480250a9200a400e832f06ce021400b8231002a004c8f4876308c9005e19783670a92003401e8013060204c42cd8021002d00a6012832f0012003e00e8015002620ac0074025865e0782010c42306ea297200dc0ab00c50066055801e801f004c0038191001e1d8c45980032235001e00c8583000e018a00cc5492572160c00c811129a2006c0a987f88033152495c8583003a50cc03180310199005ea68859b00be19e4035400780a2001c17f8004800f4ae42bf800d000e253437f8679086e00a2003c8f52866009455e841308360b742a480790a2a119c3588379000e166c088400f801e001400494110a922a5c00a882b025600342c08583030a153400f8003031e064400886ff0bbe0b941dd802d003208d4439801f12fe0cec9a280210cfa00ac00b84ad00820732010c021039a0314017808d012201cc090402f8de60e0a016ca71007500865e884a1094e4152007c00500260d448974009801a008400a855f005e007c36e8043218e063c0c880530062001406a80110ec61bfc7e0800f05ca48d41dd804300a62a5c415833b00060024016817f02fa0112016c003005a06ec33e888f0d5641bc83281571d9d002603280711696037c07880090a8a0162017c01f010e0012010c02100ee0032010c021008600542e9858c804300cc01081a5005e269c40b8499246a0074951402f805e00ce02193c70b150056031854b008600cc00a804b00aa42641768b44802b012c28285070a9600140198049280e0052019c03322bd012e019805a809311ec16b849b03cd00ce01984fd00a500ce0088fc12131008e019811700da13a2010c0210045011e06d806e808b376c33e8dd08087010c42a800480870cec00240378226042c73c403181560012010c021006100ce332809e806300cc6eb81691cf1008e0118a58805300a4a28402f87da1e6a014c15329e90096101800480471cac536401d864a001200dd49d13aa00ba004ca0d014a283a002c00d000a025400483430e6e1cf40c0400f8b060f9491a8484800b00140118009001e00442ad807f00060d440c8833f0d72006c0d78201001a0074a088901164a4f7432b80e90a32160ca0b8ea70cdd007693d823f29461e5a00dc00300fe00740128583003600a2012c249001a19f481581511b4100760c8800328ae1da44808b250096003407491f1003e146437f85830eb2078a00dc0f9003605ec90b401b82a234a2004c005001203f400280250272000c00780110ab601fc00e801b24f218b428c8fdd0d2a1a3448082cd0af10076007800500fe0094008855b00c6152454b8191031e036c00180308013001401280db00060044007855b0012063c0c8807f003a15240318a970063043c37f82e50b821794133401d803600740268e5102f23b52004c009060a0afc8ea848080372a5c070849102690026002802501b604e40018011001e156c7e0810f0012146409a83ef07ea0384a08882b0b8215e2004c005004a036c008810f2286493409c8003001e156c004801b0fa2170402382668013003c28b8005004a036c008810f0dba493409c80030ab600c4004822b047208f42ce85c1002e442c071800c8063009404d800f0146145c00280db0022043c8a181390006515c2ad88cd072200dc2e08579006200341c1819c806f1bfc04d811d21ee18cc96a8057006b0874053402580de0016002800f01a600940028364805f4c7473b4025800a23d4012800f1202108c277807900a200142ad811100864d4c01b800d003e00d423385be804b003c017851700a20014088804323e20094002800f084613bc480800d006a107c55e4043801e108c277890100a20014a198043006a0032021c005006f0444012c02500c500d64a6803502a605143f14035812e253c33d8a3c805f01440078005022210dc00680050222007c012860708461442012c6f10dd6047a002c025012a003401a802f004a0014007856100ba4f1c4d34035805e0094005800d000a003ca4380e90a3210e45504031801e521c07391e501361704068402f801a009418290c7008500960068005027208440079457004a00c401a92b90a9215fc23184952532011401789690c2a11941e2834d00a22be405d812f114d00d604489a700ee4a62018c00d00ce01840188081003d00c60348025001a04e400785150a92152c2bf92f3003e090407591f2804b00342c780250a0e007a012c139000a00344b8801f0cfa46a401b88a6800b003409c82390062003c94480491e6e00941a68f4909de108c115823d120203a401a80050422007c36e8075032e09847a24049827208ac11e8451001a003ca2b813909de108c1159289047a24040748025069a00c401a80050e42012403d8549092a4fac2c7407b860a157437a805d0ada0acc05780b280930034007813909de108c1159289047a24040748025069a00c401a80050e420124182855d00ba1382024c00d001e515c09c84ef084608ac944823d120203a4012834d0eae00c411c864b006a0014390865b0f2a) (q (ReplayFast.packedGroup 2 0x2600880ad003a011c37f801502ee2eb407e8034800f00241b2801d0012004c00d800700260c3c0068001002a005c05e81a100461d8c02e87e8801300040058013002a09f426289ae800f483c1da400180120064007801b0026006400f80090a921434003801d0412157c00a8021017a00f49518423009e) (ReplayFast.packedGroup 1 0x50676006c00a817700260004031800700061ae400880ad003a1da400481950016066400680fd007e066a005c6dd01fa3edc5f880752011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30731 : (runProg 6 (evenMask 217) (s30731,get4 s30731 0) p30731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h10 h14 h15 h64 h78 h79 h87 h90 h96 h106 h109 h110 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u10 Z440 10)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s30731 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3721,(R Z7693 u110 110),(R u1 Z13 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5357 u90 90),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1937,Z5994,Z1937,Z1937⟩,⟨Z2706,Z6937,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z214 65),Z4182,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5488,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R Z2077 u120 120),(R Z6334 u110 110),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2929 57),(R Z7198 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4550,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1479,(R (R Z5668 u106 106) u120 120),Z1479,Z1479⟩,⟨Z2276,Z6610,Z2276,Z2276⟩,⟨(R Z3104 u128 128),Z7341,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5082 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1729,(R Z5777 u106 106),Z1729,Z1729⟩,⟨Z2487,Z6803,Z2487,Z2487⟩,⟨Z3488,Z7465,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z7745,(R u65 Z31 65)⟩,⟨Z1101,(R (R Z5380 u90 90) u106 106),Z1101,Z1101⟩,⟨(R Z1972 u110 110),Z6062,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2736 53),Z6979,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4310 u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u10 Z1305 10),Z5508,(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨(R u10 Z2149 10),Z6409,(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨(R u57 Z2952 57),(R Z7244 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4588 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1519 14),Z5697,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6694 u110 110),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3257,(R Z7373 u110 110),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z851 65),Z5131,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5802,Z1788,Z1788⟩,⟨Z2560,Z6842,Z2560,Z2560⟩,⟨Z3550,Z7509,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3837,Z7777,(R u4 Z147 4)⟩,⟨Z1124,(R Z5407 u90 90),Z1124,Z1124⟩,⟨Z2011,Z6202,Z2011,Z2011⟩,⟨(R u53 Z2758 53),(R Z7012 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4362,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1377,(R (R Z5547 u106 106) u120 120),Z1377,Z1377⟩,⟨Z2217,Z6482,Z2217,Z2217⟩,⟨(R u57 Z3013 57),(R Z7268 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z661 14),Z4668,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 Z1586 96),Z5718,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2418,Z6759,Z2418,Z2418⟩,⟨Z3317,(R Z7407 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z926,(R Z5174 u120 120),Z926,Z926⟩,⟨(R u4 Z1822 4),Z5845,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z6872,Z2613,Z2613⟩,⟨Z3593,Z7568,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3880,(R Z7813 u110 110),(R u68 Z168 68)⟩,⟨(R u87 Z1173 87),Z5448,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2033,Z6266,Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z7179,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4488,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1418,Z5578,Z1418,Z1418⟩,⟨Z2239,Z6545,Z2239,Z2239⟩,⟨(R u64 Z3070 64),Z7297,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4716 u120 120),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5754 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u64 Z2457 64),Z6781,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3385,Z7444,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5323 u90 90) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z5867,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2667,Z6914,Z2667,Z2667⟩,⟨Z3651,Z7647,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3726,(R Z7701 u110 110),(R (R u1 Z18 1) u2 2)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5362 u90 90),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1946,Z6010,Z1946,Z1946⟩,⟨(R Z2715 u120 120),(R Z6942 u110 110),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z228,(R Z4270 u90 90),Z228,Z228⟩,⟨Z1235,Z5493,Z1235,Z1235⟩,⟨(R Z2081 u120 120),Z6354,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2934 121),Z7205,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,(R Z4562 u106 106),Z546,Z546⟩,⟨(R Z1497 u125 125),Z5675,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2289 u106 106),Z6630,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3158,(R Z7349 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5087 u90 90),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R Z1737 u2 2),(R Z5782 u106 106),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R Z2502 u110 110),Z6821,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3496,Z7474,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3793,Z7754,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R (R Z5386 u90 90) u120 120),Z1108,Z1108⟩,⟨(R Z1976 u110 110),Z6078,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2741 117),Z6989,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z304 u23 23),Z4322,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1346,Z5525,Z1346,Z1346⟩,⟨Z2157,Z6422,Z2157,Z2157⟩,⟨(R u57 Z2956 57),Z7250,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z595 u74 74),(R Z4606 u120 120),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1535,Z5701,Z1535,Z1535⟩,⟨(R u14 Z2363 14),Z6721,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7384 u110 110),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z879,Z5147,Z879,Z879⟩,⟨Z1796,(R Z5807 u120 120),Z1796,Z1796⟩,⟨Z2585,Z6846,Z2585,Z2585⟩,⟨Z3570,(R Z7518 u110 110),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3854,(R Z7787 u110 110),(R u4 Z155 4)⟩,⟨Z1128,(R (R Z5412 u90 90) u120 120),Z1128,Z1128⟩,⟨Z2020,(R Z6218 u110 110),Z2020,Z2020⟩,⟨(R u53 Z2762 53),(R Z7023 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4378,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1388,Z5552,Z1388,Z1388⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,⟨(R u121 Z3027 121),(R Z7274 u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z666 14),Z4676,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u87 Z1594 87),(R Z5734 u120 120),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u109 Z2428 109),Z6766,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3337,Z7423,Z3337,Z3337⟩⟩,⟨⟨(R Z943 u23 23),Z5186,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u4 Z1831 4),Z5852,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2645,(R Z6879 u110 110),Z2645,Z2645⟩,⟨Z3613,(R Z7584 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3884,Z7824,(R u68 Z172 68)⟩,⟨(R u87 Z1177 87),Z5453,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2052,Z6286,Z2052,Z2052⟩,⟨(R u117 Z2843 117),(R Z7184 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4508,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1426 96),(R Z5583 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2243,(R Z6553 u110 110),Z2243,Z2243⟩,⟨Z3086,Z7302,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z714 15),Z4722,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5758 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2464 64),Z6785,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3417,Z7451,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5330 u90 90) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R Z5871 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2671,Z6921,Z2671,Z2671⟩,⟨Z3677,(R Z7656 u110 110),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z7733,(R u65 Z23 65)⟩,⟨Z1076,(R Z5367 u90 90),Z1076,Z1076⟩,⟨Z1951,Z6034,Z1951,Z1951⟩,⟨(R u53 Z2721 53),Z6949,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4288 u90 90),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1274 121),Z5497,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6366,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2942 121),Z7217,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4574 u106 106) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1505,Z5679,Z1505,Z1505⟩,⟨Z2293,Z6646,Z2293,Z2293⟩,⟨(R (R (R Z3205 u110 110) u125 125) u128 128),(R Z7358 u110 110),(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z5103,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1760 u106 106),(R Z5786 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6827,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,(R Z7479 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3800,Z7760,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,(R Z5397 u90 90),Z1115,Z1115⟩,⟨Z1986,Z6170,Z1986,Z1986⟩,⟨(R u117 Z2747 117),Z6998,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,Z4334,Z334,Z334⟩,⟨Z1358,Z5529,Z1358,Z1358⟩,⟨Z2196,Z6442,Z2196,Z2196⟩,⟨Z2999,Z7254,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z645 109),Z4614,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u15 Z1565 15),Z5705,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u14 Z2367 14),Z6748,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u64 Z3267 64),Z7390,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z888 u2 2),(R (R Z5153 u106 106) u120 120),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1805,(R Z5812 u120 120),Z1805,Z1805⟩,⟨Z2601,Z6853,Z2601,Z2601⟩,⟨Z3581,Z7526,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3868,(R Z7799 u110 110),(R u68 Z160 68)⟩,⟨(R u87 Z1161 87),(R Z5416 u90 90),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2024,Z6234,Z2024,Z2024⟩,⟨(R u117 Z2786 117),(R Z7031 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4398,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1392,(R Z5568 u120 120),Z1392,Z1392⟩,⟨Z2228,Z6526,Z2228,Z2228⟩,⟨(R u121 Z3037 121),(R Z7283 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 (R u10 Z670 10) 14),Z4692,(R u14 (R u10 Z670 10) 14),(R u14 (R u10 Z670 10) 14)⟩,⟨(R u96 Z1635 96),Z5742,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2433,Z6770,Z2433,Z2433⟩,⟨Z3353,(R Z7430 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u87 Z961 87),Z5191,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1837 4),(R Z5858 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,Z6905,Z2649,Z2649⟩,⟨Z3635,(R Z7619 u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4134,Z7835,(R u1 Z176 1)⟩,⟨(R u87 Z1181 87),(R Z5467 u106 106),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2056,Z6306,Z2056,Z2056⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7189,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u14 (R u10 Z459 10) 14),(R Z4516 u106 106),(R u14 (R u10 Z459 10) 14),(R u14 (R u10 Z459 10) 14)⟩,⟨(R Z1444 u90 90),(R Z5659 u120 120),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2264,Z6570,Z2264,Z2264⟩,⟨Z3093,(R Z7316 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z718 15),Z4728,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1692 65),(R Z5769 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2468 64),(R Z6789 u110 110),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3427,Z7456,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5335 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5966,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2680,Z6926,Z2680,Z2680⟩,⟨Z3691,(R Z7674 u110 110),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,Z7738,(R u65 Z27 65)⟩,⟨Z1090,(R (R Z5375 u90 90) u106 106),Z1090,Z1090⟩,⟨Z1963,Z6050,Z1963,Z1963⟩,⟨(R u53 Z2726 53),Z6972,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4302 u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5504 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6382,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2948 57),(R Z7234 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4580 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1509,Z5692,Z1509,Z1509⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6666,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R (R Z3209 u110 110) u125 125),Z7365,(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5111 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),Z5797,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6835 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,Z7486,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,Z7766,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,(R Z5401 u90 90),Z1119,Z1119⟩,⟨Z2007,Z6186,Z2007,Z2007⟩,⟨Z2753,Z7004,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),(R Z4354 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1372,(R Z5542 u106 106),Z1372,Z1372⟩,⟨Z2212,Z6466,Z2212,Z2212⟩,⟨(R u57 Z3003 57),(R Z7261 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 (R u10 Z657 10) 14),Z4650,(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,⟨(R u96 Z1580 96),(R Z5711 u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u15 Z2408 15),Z6754,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 Z3275 64),Z7400,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z914 u90 90),Z5158,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1815,Z5838,Z1815,Z1815⟩,⟨Z2607,Z6860,Z2607,Z2607⟩,⟨Z3586,(R Z7542 u110 110),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3876,Z7805,(R u68 Z164 68)⟩,⟨(R u87 Z1165 87),Z5424,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2028,Z6250,Z2028,Z2028⟩,⟨(R Z2805 u120 120),Z7175,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4474 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1398,(R Z5573 u120 120),Z1398,Z1398⟩,⟨Z2234,Z6537,Z2234,Z2234⟩,⟨(R u121 Z3041 121),Z7290,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4704,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1643 96),(R Z5749 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u109 Z2441 109),Z6776,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3373,Z7435,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5317 u90 90) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z5862,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,Z6910,Z2661,Z2661⟩,⟨Z3642,Z7643,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4151 u106 106),(R Z7843 u110 110),(R u65 Z206 65)⟩,⟨(R Z1208 u32 32),(R Z5471 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2061,Z6318,Z2061,Z2061⟩,⟨(R u64 Z2877 64),Z7193,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z517,(R Z4538 u120 120),Z517,Z517⟩,⟨Z1471,(R Z5663 u106 106),Z1471,Z1471⟩,⟨Z2268,Z6590,Z2268,Z2268⟩,⟨(R Z3100 u128 128),Z7334,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z5076 u90 90),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1706,(R Z5773 u106 106),Z1706,Z1706⟩,⟨(R u64 Z2473 64),Z6797,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3456,Z7461,Z3456,Z3456⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5339 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5982,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2694,Z6932,Z2694,Z2694⟩,⟨Z3713,Z7685,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3722,Z7694,(R u1 Z14 1)⟩,⟨(R u117 Z1058 117),(R (R Z5359 u90 90) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1939,Z5998,Z1939,Z1939⟩,⟨Z2707,Z6939,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z218 65),(R Z4254 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5489,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2078,Z6338,Z2078,Z2078⟩,⟨(R u121 Z2930 121),Z7199,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z543,Z4552,Z543,Z543⟩,⟨Z1481,(R Z5669 u106 106),Z1481,Z1481⟩,⟨Z2278,(R Z6614 u110 110),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7343,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5084 u90 90) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1734 u2 2),(R Z5778 u106 106),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2489,Z6809,Z2489,Z2489⟩,⟨Z3489,Z7468,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,Z7749,(R u65 Z32 65)⟩,⟨Z1103,(R (R Z5381 u90 90) u106 106),Z1103,Z1103⟩,⟨Z1973,Z6066,Z1973,Z1973⟩,⟨(R u117 Z2737 117),Z6982,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,(R Z4311 u90 90),Z281,Z281⟩,⟨Z1310,Z5521,Z1310,Z1310⟩,⟨(R u10 Z2151 10),Z6410,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u57 Z2953 57),Z7245,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4594,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u14 Z1520 14),(R Z5698 u120 120),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2359,Z6715,Z2359,Z2359⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7379 u110 110),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z859,(R Z5134 u120 120),Z859,Z859⟩,⟨Z1789,Z5804,Z1789,Z1789⟩,⟨Z2576,Z6843,Z2576,Z2576⟩,⟨Z3563,Z7512,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3839,Z7779,(R u4 Z152 4)⟩,⟨Z1125,(R (R Z5408 u90 90) u120 120),Z1125,Z1125⟩,⟨Z2012,Z6206,Z2012,Z2012⟩,⟨(R u53 Z2759 53),Z7013,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4364,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1381,(R Z5548 u106 106),Z1381,Z1381⟩,⟨Z2219,Z6486,Z2219,Z2219⟩,⟨(R u57 Z3014 57),Z7269,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 (R u10 Z663 10) 14),Z4670,(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5721 u120 120),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u15 Z2419 15),(R Z6760 u110 110),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3319,Z7408,Z3319,Z3319⟩⟩,⟨⟨(R Z938 u23 23),Z5176,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1825 4),(R Z5847 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,(R Z6874 u110 110),Z2623,Z2623⟩,⟨Z3594,(R Z7574 u110 110),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3881,(R Z7819 u110 110),(R u68 Z169 68)⟩,⟨(R u87 Z1174 87),Z5449,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2038,Z6270,Z2038,Z2038⟩,⟨(R u53 Z2817 53),Z7181,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4498 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1419 u32 32),Z5580,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2240,Z6546,Z2240,Z2240⟩,⟨(R u64 Z3071 64),Z7298,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4718 u120 120),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5755 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2459,Z6782,Z2459,Z2459⟩,⟨Z3412,Z7447,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z986 4),(R Z5324 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z5868,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,Z6915,Z2668,Z2668⟩,⟨Z3671,(R Z7648 u110 110),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,Z7703,(R u65 Z20 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5363 u90 90) u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1948,(R Z6014 u110 110),Z1948,Z1948⟩,⟨Z2716,Z6943,Z2716,Z2716⟩⟩,⟨⟨(R u14 Z230 14),(R Z4272 u90 90),(R u14 Z230 14),(R u14 Z230 14)⟩,⟨(R u57 Z1239 57),Z5494,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u120 120),Z6358,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2936 121),Z7206,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),(R Z4564 u106 106),(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨(R Z1498 u125 125),(R Z5676 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2290 u106 106),Z6634,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3170 64),Z7353,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5090,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R Z1738 u2 2),(R (R Z5783 u106 106) u120 120),(R Z1738 u2 2),(R Z1738 u2 2)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6823,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3498,(R Z7475 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3794,(R Z7755 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1110,(R Z5387 u90 90),Z1110,Z1110⟩,⟨Z1977,Z6082,Z1977,Z1977⟩,⟨(R u117 Z2742 117),Z6992,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u87 Z317 87),Z4326,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1347,Z5526,Z1347,Z1347⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨(R u121 Z2973 121),Z7251,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z599,(R Z4608 u120 120),Z599,Z599⟩,⟨(R u96 Z1541 96),(R Z5702 u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u14 Z2364 14),Z6722,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3263 u125 125),Z7385,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z882,(R Z5148 u106 106),Z882,Z882⟩,⟨Z1797,Z5808,Z1797,Z1797⟩,⟨Z2598,Z6850,Z2598,Z2598⟩,⟨Z3574,Z7522,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3861,Z7788,(R u4 Z156 4)⟩,⟨(R u87 Z1156 87),(R (R Z5413 u90 90) u120 120),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2021,Z6221,Z2021,Z2021⟩,⟨(R u53 Z2763 53),Z7024,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4382 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1389,(R Z5555 u120 120),Z1389,Z1389⟩,⟨Z2223,Z6502,Z2223,Z2223⟩,⟨(R u121 Z3028 121),Z7275,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z667 14),Z4684,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u87 Z1597 87),Z5736,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u109 Z2429 109),Z6767,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3341,Z7424,Z3341,Z3341⟩⟩,⟨⟨(R u87 Z948 87),(R Z5188 u120 120),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1833 4),Z5854,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2646,Z6881,Z2646,Z2646⟩,⟨Z3620,Z7588,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3886,(R Z7827 u110 110),(R u68 Z173 68)⟩,⟨(R u87 Z1178 87),Z5457,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2053,Z6294,Z2053,Z2053⟩,⟨(R u117 Z2844 117),Z7185,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z436 u74 74),Z4510,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 Z1427 96),Z5584,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2245,Z6557,Z2245,Z2245⟩,⟨Z3087,(R Z7303 u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z715 15),Z4724,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1659,(R Z5759 u106 106),Z1659,Z1659⟩,⟨Z2465,Z6786,Z2465,Z2465⟩,⟨Z3420,Z7453,Z3420,Z3420⟩⟩,⟨⟨(R u68 Z999 68),(R Z5331 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),Z5872,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2673,Z6922,Z2673,Z2673⟩,⟨Z3686,Z7657,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7734,(R u65 Z24 65)⟩,⟨Z1082,(R (R Z5369 u90 90) u120 120),Z1082,Z1082⟩,⟨Z1954,Z6038,Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z6950,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z251 u2 2),(R Z4290 u90 90),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u121 Z1276 121),Z5498,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z7223 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R (R Z4575 u106 106) u120 120),(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨(R u14 Z1506 14),Z5687,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2294 u106 106),Z6654,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7359,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5105 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1761,(R Z5787 u106 106),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6829,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3506,Z7480,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,Z7761,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,(R Z5398 u90 90),Z1116,Z1116⟩,⟨Z1995,Z6174,Z1995,Z1995⟩,⟨(R u117 Z2748 117),Z6999,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4344,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1364,Z5531,Z1364,Z1364⟩,⟨Z2198,Z6453,Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z7255,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4616,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1566,Z5706,Z1566,Z1566⟩,⟨(R u14 Z2368 14),Z6749,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u64 Z3269 64),(R Z7392 u110 110),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z890 u2 2),(R Z5154 u106 106),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨Z1808,(R Z5813 u120 120),Z1808,Z1808⟩,⟨Z2602,Z6856,Z2602,Z2602⟩,⟨Z3582,Z7528,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3873,Z7801,(R u68 Z161 68)⟩,⟨(R u87 Z1162 87),(R Z5417 u90 90),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2025,Z6238,Z2025,Z2025⟩,⟨(R u117 Z2787 117),(R Z7032 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4402,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1393,Z5570,Z1393,Z1393⟩,⟨Z2230,Z6533,Z2230,Z2230⟩,⟨(R u121 Z3038 121),Z7284,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u14 (R u10 Z671 10) 14),(R Z4696 u120 120),(R u14 (R u10 Z671 10) 14),(R u14 (R u10 Z671 10) 14)⟩,⟨(R u96 Z1637 96),(R Z5743 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2435,Z6773,Z2435,Z2435⟩,⟨Z3355,Z7431,Z3355,Z3355⟩⟩,⟨⟨Z967,Z5192,Z967,Z967⟩,⟨(R u4 Z1838 4),(R Z5859 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,Z6906,Z2658,Z2658⟩,⟨Z3637,(R Z7627 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4142,(R Z7837 u110 110),(R u1 Z180 1)⟩,⟨Z1182,(R Z5468 u106 106),Z1182,Z1182⟩,⟨Z2057,Z6309,Z2057,Z2057⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7190,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u10 (R Z464 u2 2) 10),Z4520,(R u10 (R Z464 u2 2) 10),(R u10 (R Z464 u2 2) 10)⟩,⟨Z1447,Z5660,Z1447,Z1447⟩,⟨Z2265,Z6578,Z2265,Z2265⟩,⟨Z3094,Z7323,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z719 15),Z4732,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1694 65),(R (R Z5770 u106 106) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2470 64),Z6790,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3428,(R Z7457 u110 110),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5336 u90 90) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z5970,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2681,Z6927,Z2681,Z2681⟩,⟨Z3692,Z7675,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3778,Z7739,(R u65 Z28 65)⟩,⟨Z1093,(R (R Z5376 u90 90) u106 106),Z1093,Z1093⟩,⟨Z1966,Z6054,Z1966,Z1966⟩,⟨(R u53 Z2729 53),Z6973,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4304 u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1282 u90 90),(R Z5505 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u10 Z2140 10),Z6394,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R u57 Z2949 57),Z7235,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4582 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u14 Z1510 14),Z5693,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6674 u110 110),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3211,(R Z7366 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),Z5112,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5798 u120 120),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6836,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,Z7490,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,Z7771,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,(R Z5402 u90 90),Z1121,Z1121⟩,⟨Z2008,Z6190,Z2008,Z2008⟩,⟨(R u53 Z2754 53),(R Z7005 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4356 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1373,(R Z5544 u106 106),Z1373,Z1373⟩,⟨Z2214,Z6470,Z2214,Z2214⟩,⟨(R u57 Z3010 57),Z7262,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 (R u10 Z658 10) 14),Z4652,(R u14 (R u10 Z658 10) 14),(R u14 (R u10 Z658 10) 14)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R (R Z5713 u106 106) u120 120),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2409,Z6755,Z2409,Z2409⟩,⟨(R u64 Z3276 64),Z7401,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z915 u90 90),(R Z5161 u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1816,(R Z5839 u120 120),Z1816,Z1816⟩,⟨Z2608,(R Z6865 u110 110),Z2608,Z2608⟩,⟨Z3587,(R Z7553 u110 110),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3877,Z7806,(R u68 Z165 68)⟩,⟨(R u87 Z1167 87),Z5430,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2029,Z6253,Z2029,Z2029⟩,⟨Z2806,Z7176,Z2806,Z2806⟩⟩,⟨⟨Z387,(R Z4476 u106 106),Z387,Z387⟩,⟨Z1409,Z5574,Z1409,Z1409⟩,⟨Z2236,Z6538,Z2236,Z2236⟩,⟨Z3050,Z7294,Z3050,Z3050⟩⟩,⟨⟨(R u15 Z707 15),Z4706,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1644 96),Z5750,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2444,Z6777,Z2444,Z2444⟩,⟨Z3375,Z7438,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z978 4),(R Z5318 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z5864 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2663,Z6911,Z2663,Z2663⟩,⟨Z3644,Z7644,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4154,(R Z7844 u110 110),(R u65 Z207 65)⟩,⟨(R u87 Z1209 87),(R Z5472 u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2065,Z6322,Z2065,Z2065⟩,⟨Z2878,Z7195,Z2878,Z2878⟩⟩,⟨⟨Z529,(R Z4540 u120 120),Z529,Z529⟩,⟨Z1472,(R Z5665 u106 106),Z1472,Z1472⟩,⟨Z2273,Z6594,Z2273,Z2273⟩,⟨(R Z3101 u128 128),Z7337,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5078 u90 90) u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1712,(R Z5774 u106 106),Z1712,Z1712⟩,⟨(R u64 Z2474 64),Z6798,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3462,Z7462,Z3462,Z3462⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5353 u90 90) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5986,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2696,Z6934,Z2696,Z2696⟩,⟨Z3716,Z7688,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3724,Z7695,(R u1 Z15 1)⟩,⟨(R u117 Z1059 117),(R Z5360 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1942,Z6002,Z1942,Z1942⟩,⟨(R Z2713 u120 120),Z6940,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4258 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),(R Z5490 u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2079 u120 120),Z6342,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2932 121),Z7200,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4554 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1495 u125 125),(R Z5670 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2285,Z6618,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7344,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z758,(R Z5085 u90 90),Z758,Z758⟩,⟨(R Z1735 u2 2),(R (R Z5779 u106 106) u120 120),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2498,Z6819,Z2498,Z2498⟩,⟨Z3493,(R Z7470 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7751,(R u65 Z33 65)⟩,⟨Z1104,(R Z5383 u90 90),Z1104,Z1104⟩,⟨(R Z1974 u110 110),Z6070,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2738 117),Z6983,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4312 u90 90),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1341,(R Z5522 u106 106),Z1341,Z1341⟩,⟨(R u10 Z2152 10),Z6414,(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R u57 Z2954 57),Z7248,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4596,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1528 96),Z5699,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2360,Z6716,Z2360,Z2360⟩,⟨(R (R Z3259 u125 125) u128 128),Z7380,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z864,Z5137,Z864,Z864⟩,⟨Z1790,Z5805,Z1790,Z1790⟩,⟨Z2581,(R Z6844 u110 110),Z2581,Z2581⟩,⟨Z3566,Z7513,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3840,(R Z7783 u110 110),(R u4 Z153 4)⟩,⟨Z1126,(R Z5409 u90 90),Z1126,Z1126⟩,⟨Z2014,Z6210,Z2014,Z2014⟩,⟨(R u53 Z2760 53),(R Z7018 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4368,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1384,(R Z5549 u106 106),Z1384,Z1384⟩,⟨Z2220,Z6493,Z2220,Z2220⟩,⟨(R u57 Z3015 57),Z7270,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 (R u10 Z664 10) 14),Z4672,(R u14 (R u10 Z664 10) 14),(R u14 (R u10 Z664 10) 14)⟩,⟨(R u87 Z1590 87),Z5723,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u15 Z2420 15),Z6761,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3331,Z7411,Z3331,Z3331⟩⟩,⟨⟨(R Z940 u23 23),Z5177,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1827 4),(R Z5848 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,Z6876,Z2634,Z2634⟩,⟨Z3595,Z7578,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3882,Z7820,(R u68 Z170 68)⟩,⟨(R u87 Z1175 87),(R Z5450 u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2044,(R Z6278 u110 110),Z2044,Z2044⟩,⟨(R u53 Z2818 53),Z7182,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4500 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1420 u32 32),(R Z5581 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2241,Z6549,Z2241,Z2241⟩,⟨Z3072,Z7300,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z712 15),(R Z4719 u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5756 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6783,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3413,(R Z7449 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z987 4),(R Z5326 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),(R Z5869 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2669,Z6917,Z2669,Z2669⟩,⟨Z3674,Z7649,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R Z7719 u110 110),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R Z5364 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,Z6018,Z1949,Z1949⟩,⟨(R Z2717 u120 120),Z6944,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u14 Z237 14),(R (R Z4274 u90 90) u106 106),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u57 Z1242 57),(R Z5495 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6361,Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z7211 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4566 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1499 u125 125),Z5677,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2291 u106 106),(R Z6638 u110 110),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3174 64),Z7356,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u14 Z773 14),(R Z5092 u106 106),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1744,(R (R Z5784 u106 106) u120 120),Z1744,Z1744⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6825 u110 110),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3500,Z7476,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3797,Z7757,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,(R Z5388 u90 90),Z1113,Z1113⟩,⟨Z1982,Z6090,Z1982,Z1982⟩,⟨(R u117 Z2744 117),Z6995,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u87 Z323 87),(R Z4330 u106 106),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1349,Z5527,Z1349,Z1349⟩,⟨Z2193,Z6430,Z2193,Z2193⟩,⟨(R u121 Z2974 121),Z7252,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4610,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5703 u120 120),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2365,(R Z6727 u110 110),Z2365,Z2365⟩,⟨(R u64 Z3265 64),Z7386,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z885 u2 2),(R Z5150 u106 106),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1802,Z5809,Z1802,Z1802⟩,⟨Z2599,Z6851,Z2599,Z2599⟩,⟨Z3575,Z7523,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3862,Z7789,(R u4 Z157 4)⟩,⟨(R u87 Z1158 87),(R (R Z5414 u90 90) u120 120),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2022,Z6222,Z2022,Z2022⟩,⟨(R u117 Z2784 117),(R Z7027 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4384 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1390,Z5558,Z1390,Z1390⟩,⟨Z2224,Z6510,Z2224,Z2224⟩,⟨(R u121 Z3029 121),(R Z7279 u110 110),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u14 Z668 14),Z4686,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u96 Z1633 96),Z5737,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u109 Z2430 109),Z6768,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3351,Z7425,Z3351,Z3351⟩⟩,⟨⟨(R u87 Z954 87),(R Z5189 u120 120),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1834 4),Z5855,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2647,Z6901,Z2647,Z2647⟩,⟨Z3632,(R Z7601 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4126 u90 90),(R Z7833 u110 110),(R u68 Z174 68)⟩,⟨(R u87 Z1179 87),(R Z5464 u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2054,Z6298,Z2054,Z2054⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7186,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u14 (R u10 Z446 10) 14),Z4512,(R u14 (R u10 Z446 10) 14),(R u14 (R u10 Z446 10) 14)⟩,⟨(R u96 Z1438 96),Z5585,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2248,Z6561,Z2248,Z2248⟩,⟨Z3088,Z7304,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z716 15),Z4726,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u1 Z1663 1),(R Z5760 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2466 64),Z6787,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3422,Z7454,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5333 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z5954,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2675,Z6923,Z2675,Z2675⟩,⟨Z3689,Z7661,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,Z7736,(R u65 Z25 65)⟩,⟨Z1087,(R Z5370 u90 90),Z1087,Z1087⟩,⟨Z1957,Z6042,Z1957,Z1957⟩,⟨(R u53 Z2724 53),(R Z6955 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z264,(R (R Z4298 u90 90) u120 120),Z264,Z264⟩,⟨(R u121 Z1277 121),Z5500,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6374,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z7228,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),(R (R Z4576 u106 106) u120 120),(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨Z1507,(R Z5689 u120 120),Z1507,Z1507⟩,⟨(R u109 Z2334 109),(R Z6658 u110 110),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R (R (R Z3207 u110 110) u125 125) u128 128),Z7360,(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩⟩,⟨⟨Z811,Z5108,Z811,Z811⟩,⟨(R Z1762 u106 106),(R Z5788 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6830,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3527,(R Z7483 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,(R Z7763 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1117,(R (R Z5399 u90 90) u120 120),Z1117,Z1117⟩,⟨Z1998,Z6178,Z1998,Z1998⟩,⟨(R u117 Z2751 117),Z7002,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4346,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1367,Z5535,Z1367,Z1367⟩,⟨Z2207,Z6454,Z2207,Z2207⟩,⟨(R u57 Z3001 57),Z7259,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4618,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,⟨(R u15 Z1569 15),Z5707,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2401,Z6750,Z2401,Z2401⟩,⟨(R u64 Z3270 64),(R Z7393 u110 110),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z911 u90 90),(R Z5155 u106 106),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1813,Z5814,Z1813,Z1813⟩,⟨Z2604,Z6857,Z2604,Z2604⟩,⟨Z3583,Z7529,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3874,Z7803,(R u68 Z162 68)⟩,⟨(R u87 Z1163 87),Z5419,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2026,Z6242,Z2026,Z2026⟩,⟨(R u117 Z2788 117),Z7034,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4414,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,Z5571,Z1394,Z1394⟩,⟨Z2232,Z6534,Z2232,Z2232⟩,⟨(R u121 Z3039 121),(R Z7287 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4698,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u96 Z1638 96),Z5746,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u109 Z2438 109),Z6774,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3357,Z7432,Z3357,Z3357⟩⟩,⟨⟨Z970,(R Z5313 u90 90),Z970,Z970⟩,⟨(R u68 Z1848 68),Z5860,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2659,Z6907,Z2659,Z2659⟩,⟨Z3639,Z7633,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4148,(R Z7838 u110 110),(R u1 Z186 1)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5469 u106 106) u120 120),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2058,Z6310,Z2058,Z2058⟩,⟨(R u64 Z2874 64),Z7191,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z493,Z4526,Z493,Z493⟩,⟨Z1469,Z5661,Z1469,Z1469⟩,⟨Z2266,Z6581,Z2266,Z2266⟩,⟨Z3098,(R Z7328 u110 110),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z720 15),(R Z5073 u90 90),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1698 65),(R Z5771 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2471 64),Z6791,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3430,Z7458,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5337 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5974,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2689,(R Z6928 u110 110),Z2689,Z2689⟩,⟨Z3694,(R Z7682 u110 110),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3780,Z7743,(R u65 Z29 65)⟩,⟨Z1098,(R (R (R Z5378 u90 90) u106 106) u120 120),Z1098,Z1098⟩,⟨Z1969,Z6058,Z1969,Z1969⟩,⟨(R u53 Z2732 53),Z6976,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,(R Z4306 u90 90),Z277,Z277⟩,⟨(R u10 Z1300 10),Z5506,(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R u10 Z2145 10),Z6402,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u57 Z2950 57),Z7238,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4584 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u14 Z1517 14),(R Z5694 u120 120),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6678,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R u64 Z3221 64),Z7367,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z845 65),Z5113,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z5800,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6839,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,Z7502,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R Z7772 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1122,(R (R Z5404 u90 90) u120 120),Z1122,Z1122⟩,⟨Z2009,Z6193,Z2009,Z2009⟩,⟨(R u53 Z2755 53),Z7006,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4358,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1375,(R Z5545 u106 106),Z1375,Z1375⟩,⟨Z2215,Z6474,Z2215,Z2215⟩,⟨(R u57 Z3011 57),Z7263,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 (R u10 Z659 10) 14),Z4656,(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,⟨(R u96 Z1583 96),(R Z5715 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2410 15),Z6756,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 Z3278 64),Z7402,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z916 u90 90),Z5162,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1817,Z5842,Z1817,Z1817⟩,⟨Z2610,(R Z6870 u110 110),Z2610,Z2610⟩,⟨Z3589,(R Z7561 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3878,(R Z7808 u110 110),(R u68 Z166 68)⟩,⟨(R u87 Z1169 87),(R Z5444 u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2030,Z6254,Z2030,Z2030⟩,⟨(R u53 Z2807 53),Z7177,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4478,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨Z1410,Z5576,Z1410,Z1410⟩,⟨Z2237,Z6541,Z2237,Z2237⟩,⟨Z3052,Z7295,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z708 15),Z4708,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1646 96),Z5751,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2452 u79 79),Z6779,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3382,(R Z7440 u110 110),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z980 4),(R Z5320 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R Z5865 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,Z6912,Z2665,Z2665⟩,⟨Z3647,Z7645,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4174 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5474,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2067,Z6326,Z2067,Z2067⟩,⟨(R u64 Z2879 64),Z7196,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z535,Z4542,Z535,Z535⟩,⟨Z1473,(R Z5666 u106 106),Z1473,Z1473⟩,⟨Z2274,Z6602,Z2274,Z2274⟩,⟨Z3102,(R Z7339 u110 110),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z724 15),(R Z5079 u90 90),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1718,(R (R Z5775 u106 106) u120 120),Z1718,Z1718⟩,⟨Z2476,Z6800,Z2476,Z2476⟩,⟨Z3465,Z7463,Z3465,Z3465⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5354 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z5989,Z1924,Z1924⟩,⟨Z2700,Z6935,Z2700,Z2700⟩,⟨Z3718,Z7691,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3725,Z7700,(R u1 Z17 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5361 u90 90),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1945,Z6006,Z1945,Z1945⟩,⟨(R Z2714 u120 120),Z6941,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z225,(R Z4266 u90 90),Z225,Z225⟩,⟨(R u96 Z1222 96),Z5492,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2080 u120 120),Z6350,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2933 121),Z7204,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4556 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1496 u125 125),(R Z5671 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2287,Z6622,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7348,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5086 u90 90),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R Z1736 u2 2),(R Z5780 u106 106),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6820,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3495,Z7471,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,Z7752,(R u65 Z34 65)⟩,⟨Z1105,(R Z5384 u90 90),Z1105,Z1105⟩,⟨(R Z1975 u110 110),Z6074,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2740 117),(R Z6988 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z296 15),Z4314,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1344,Z5523,Z1344,Z1344⟩,⟨(R u10 Z2154 10),Z6418,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u57 Z2955 57),Z7249,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4604,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1530 96),Z5700,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u14 Z2361 14),Z6719,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7383,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z873,(R Z5138 u106 106),Z873,Z873⟩,⟨Z1791,Z5806,Z1791,Z1791⟩,⟨Z2582,Z6845,Z2582,Z2582⟩,⟨Z3568,Z7516,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3841,Z7784,(R u4 Z154 4)⟩,⟨Z1127,(R Z5411 u90 90),Z1127,Z1127⟩,⟨Z2018,Z6214,Z2018,Z2018⟩,⟨(R u53 Z2761 53),Z7019,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4374,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1387,(R Z5550 u106 106),Z1387,Z1387⟩,⟨Z2221,Z6494,Z2221,Z2221⟩,⟨(R u121 Z3026 121),Z7273,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 (R u10 Z665 10) 14),Z4674,(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,⟨Z1592,Z5724,Z1592,Z1592⟩,⟨(R u15 Z2421 15),Z6764,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3333,Z7414,Z3333,Z3333⟩⟩,⟨⟨Z941,Z5182,Z941,Z941⟩,⟨(R u4 Z1828 4),(R Z5849 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,(R Z6878 u110 110),Z2635,Z2635⟩,⟨Z3596,Z7582,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3883,(R Z7823 u110 110),(R u68 Z171 68)⟩,⟨(R u87 Z1176 87),Z5452,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2051,Z6282,Z2051,Z2051⟩,⟨(R u53 Z2820 53),Z7183,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4504,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1425 96),(R Z5582 u120 120),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2242,Z6550,Z2242,Z2242⟩,⟨Z3076,Z7301,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z713 15),(R Z4720 u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5757 u106 106) u120 120),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2462 64),Z6784,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3415,Z7450,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z989 4),(R Z5328 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z5870 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2670,Z6920,Z2670,Z2670⟩,⟨Z3675,Z7650,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R Z7727 u110 110),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),(R Z5366 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1950,Z6022,Z1950,Z1950⟩,⟨(R Z2718 u120 120),Z6948,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4278 u90 90),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u57 Z1248 57),Z5496,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6362,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2938 121),Z7212,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4572 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1500,Z5678,Z1500,Z1500⟩,⟨(R Z2292 u106 106),Z6642,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3183,Z7357,Z3183,Z3183⟩⟩,⟨⟨(R u96 Z803 96),Z5101,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1750,(R (R Z5785 u106 106) u120 120),Z1750,Z1750⟩,⟨(R (R Z2506 u110 110) u128 128),Z6826,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3503,Z7477,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,(R Z7759 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,(R Z5389 u90 90),Z1114,Z1114⟩,⟨Z1984,Z6094,Z1984,Z1984⟩,⟨(R u117 Z2745 117),(R Z6997 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4332 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1351,(R Z5528 u120 120),Z1351,Z1351⟩,⟨Z2194,(R Z6434 u110 110),Z2194,Z2194⟩,⟨(R u121 Z2977 121),(R Z7253 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4612,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1553,(R Z5704 u120 120),Z1553,Z1553⟩,⟨(R u14 Z2366 14),Z6728,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u64 Z3266 64),(R Z7388 u110 110),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z887 u2 2),(R Z5151 u106 106),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1803,(R Z5811 u120 120),Z1803,Z1803⟩,⟨Z2600,(R Z6852 u110 110),Z2600,Z2600⟩,⟨Z3579,Z7525,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3866,(R Z7791 u110 110),(R u4 (R Z158 u2 2) 4)⟩,⟨(R u87 Z1160 87),(R Z5415 u90 90),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2023,Z6226,Z2023,Z2023⟩,⟨(R u117 Z2785 117),Z7028,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4386,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1391,Z5567,Z1391,Z1391⟩,⟨Z2226,Z6514,Z2226,Z2226⟩,⟨(R u121 Z3036 121),Z7280,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 (R u10 Z669 10) 14),Z4690,(R u14 (R u10 Z669 10) 14),(R u14 (R u10 Z669 10) 14)⟩,⟨(R u96 Z1634 96),(R Z5739 u120 120),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2432,Z6769,Z2432,Z2432⟩,⟨Z3352,Z7428,Z3352,Z3352⟩⟩,⟨⟨Z958,Z5190,Z958,Z958⟩,⟨(R u4 Z1836 4),Z5856,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2648,Z6902,Z2648,Z2648⟩,⟨Z3633,Z7613,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,Z4130,Z7834,Z175⟩,⟨(R u87 Z1180 87),(R Z5466 u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2055,Z6302,Z2055,Z2055⟩,⟨(R u117 Z2846 117),Z7188,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 (R u10 Z452 10) 14),(R Z4514 u106 106),(R u14 (R u10 Z452 10) 14),(R u14 (R u10 Z452 10) 14)⟩,⟨(R u96 Z1439 96),Z5586,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2254,Z6562,Z2254,Z2254⟩,⟨Z3092,Z7310,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z717 15),Z4727,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1689 65),(R Z5768 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,Z6788,Z2467,Z2467⟩,⟨Z3424,Z7455,Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5334 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5962,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2677,Z6925,Z2677,Z2677⟩,⟨Z3690,(R Z7663 u110 110),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7737 u110 110),(R u65 Z26 65)⟩,⟨Z1088,(R (R Z5373 u90 90) u106 106),Z1088,Z1088⟩,⟨Z1962,Z6046,Z1962,Z1962⟩,⟨(R u53 Z2725 53),Z6956,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z270,(R (R Z4300 u90 90) u120 120),Z270,Z270⟩,⟨(R u121 Z1279 121),Z5502,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6378,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7229,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),(R Z4578 u106 106),(R u10 (R u4 Z561 4) 10),(R u10 (R u4 Z561 4) 10)⟩,⟨(R u14 Z1508 14),Z5691,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u109 Z2336 109),Z6662,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R (R Z3208 u110 110) u125 125) u128 128),Z7364,(R (R (R Z3208 u110 110) u125 125) u128 128),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z5110,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),Z5796,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6834,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3530,(R Z7484 u110 110),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3808,(R Z7764 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,(R Z5400 u90 90),Z1118,Z1118⟩,⟨Z2004,Z6182,Z2004,Z2004⟩,⟨(R (R u117 Z2752 117) u125 125),Z7003,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z340 4),Z4350,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1370,(R Z5538 u120 120),Z1370,Z1370⟩,⟨Z2210,Z6462,Z2210,Z2210⟩,⟨(R u57 Z3002 57),Z7260,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4620,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u15 Z1572 15),(R Z5710 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2406,Z6751,Z2406,Z2406⟩,⟨(R u64 Z3272 64),Z7399,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z913,(R Z5156 u106 106),Z913,Z913⟩,⟨Z1814,Z5816,Z1814,Z1814⟩,⟨Z2606,(R Z6859 u110 110),Z2606,Z2606⟩,⟨Z3585,(R Z7535 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,(R Z7804 u110 110),(R u68 Z163 68)⟩,⟨(R u87 Z1164 87),(R Z5421 u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2027,Z6246,Z2027,Z2027⟩,⟨(R u117 Z2789 117),Z7173,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4472,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1396,Z5572,Z1396,Z1396⟩,⟨Z2233,Z6535,Z2233,Z2233⟩,⟨(R u121 Z3040 121),(R Z7288 u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4702,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u96 Z1640 96),(R Z5748 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u109 Z2439 109),(R Z6775 u110 110),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3359,Z7434,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z973 4),(R Z5315 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z5861,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,Z6908,Z2660,Z2660⟩,⟨Z3641,(R Z7639 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4150 u106 106),Z7840,(R u65 Z202 65)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5470 u106 106),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2060,Z6314,Z2060,Z2060⟩,⟨(R u64 Z2876 64),Z7192,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z512 15),Z4528,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1470,Z5662,Z1470,Z1470⟩,⟨Z2267,Z6582,Z2267,Z2267⟩,⟨(R Z3099 u128 128),Z7333,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5074 u90 90),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1700 65),(R Z5772 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6796,Z2472,Z2472⟩,⟨Z3451,Z7459,Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5338 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),Z5978,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2690,Z6929,Z2690,Z2690⟩,⟨Z3696,(R Z7683 u110 110),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3782,(R Z7744 u110 110),(R u65 Z30 65)⟩,⟨Z1100,(R (R Z5379 u90 90) u106 106),Z1100,Z1100⟩,⟨(R Z1971 u110 110),Z6061,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2735 53),(R Z6978 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4308 u90 90),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u10 Z1302 10),Z5507,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2147,Z6406,Z2147,Z2147⟩,⟨(R u57 Z2951 57),Z7239,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4586 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1518,Z5695,Z1518,Z1518⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6682,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3237,Z7368,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z849 65),Z5114,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5801,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6840,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3548,(R Z7508 u110 110),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3835,Z7776,(R u4 Z145 4)⟩,⟨Z1123,(R Z5405 u90 90),Z1123,Z1123⟩,⟨Z2010,Z6194,Z2010,Z2010⟩,⟨(R u53 Z2757 53),Z7007,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4360,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1376,(R Z5546 u106 106),Z1376,Z1376⟩,⟨Z2216,(R Z6478 u110 110),Z2216,Z2216⟩,⟨(R u57 Z3012 57),Z7266,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4660 u120 120),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z5716 u106 106),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u15 Z2411 15),Z6758,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 Z3281 64),Z7405,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z917,Z5164,Z917,Z917⟩,⟨Z1818,(R Z5843 u120 120),Z1818,Z1818⟩,⟨Z2611,Z6871,Z2611,Z2611⟩,⟨Z3591,Z7564,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3879,(R Z7812 u110 110),(R u68 Z167 68)⟩,⟨(R u87 Z1172 87),Z5445,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2032,Z6262,Z2032,Z2032⟩,⟨(R u53 Z2808 53),Z7178,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4480,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R Z1415 u32 32),(R Z5577 u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2238,Z6542,Z2238,Z2238⟩,⟨(R u64 Z3069 64),Z7296,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4714 u120 120),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1649 96),Z5752,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,Z6780,Z2454,Z2454⟩,⟨Z3384,Z7441,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z982 4),(R Z5321 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z5866,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,(R Z6913 u110 110),Z2666,Z2666⟩,⟨Z3649,Z7646,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4180,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1211 87),Z5478,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2071,Z6330,Z2071,Z2071⟩,⟨(R u57 Z2927 57),Z7197,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4548,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1476,(R Z5667 u106 106),Z1476,Z1476⟩,⟨Z2275,Z6606,Z2275,Z2275⟩,⟨(R Z3103 u128 128),Z7340,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),(R Z5081 u90 90),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1724,(R Z5776 u106 106),Z1724,Z1724⟩,⟨Z2485,(R Z6802 u110 110),Z2485,Z2485⟩,⟨Z3467,(R Z7464 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5356 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1935,Z5990,Z1935,Z1935⟩,⟨Z2701,Z6936,Z2701,Z2701⟩,⟨Z3719,Z7692,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30731 ok30731)
