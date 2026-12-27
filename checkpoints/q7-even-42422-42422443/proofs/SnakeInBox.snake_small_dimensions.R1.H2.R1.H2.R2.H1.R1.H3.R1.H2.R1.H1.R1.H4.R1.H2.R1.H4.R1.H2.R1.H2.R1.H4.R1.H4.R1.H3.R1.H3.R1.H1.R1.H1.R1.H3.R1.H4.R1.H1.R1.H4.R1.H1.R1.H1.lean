import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s34784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244321) (lf 120956346138646) (lf 90117)) (node (lf 2214830097) (lf 1035944471454072916) (lf 2214830097) (lf 2214830097)) (node (lf 13624729795) (lf 9297996778346138517550) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1022431475763118118) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646745) (lf 3227993) (lf 855775199671664676) (lf 1646745)) (node (lf 3154485291) (lf 1134993975837704220) (lf 3154485291) (lf 3154485291)) (node (lf 14832771269) (lf 9371981919621785370682) (lf 14832771269) (lf 14832771269)) (node (lf 15906676909) (lf 1044959922616074328) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638256168252850316) (lf 94560953008133) (lf 127555697705016) (lf 7674638256168252850316)) (node (lf 8781505959783715651750) (lf 131948912263196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 9298240003512342544486) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 12751831052) (lf 2056419) (lf 2056419))) (node (node (lf 32437673631771) (lf 1035922479140667397) (lf 32437673631771) (lf 32437673631771)) (node (lf 7986421799) (lf 1026907583170691102) (lf 7986421799) (lf 7986421799)) (node (lf 52233044189211) (lf 1022418280549646358) (lf 52233044189211) (lf 52233044189211)) (node (lf 1139548161054703804) (lf 6789122476433113088020) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335431) (lf 3408175) (lf 104466222366746) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 138552827412487) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 1144009971320176686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145191) (lf 11811971120) (lf 16175145191) (lf 16175145191))) (node (node (lf 7453250302387237781643) (lf 3342687) (lf 792724800190939174) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 117659421491228) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139599) (lf 1035941170838716494) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114734831) (lf 639588119208902668) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 14361526279) (lf 13289111622) (lf 1220629)) (node (lf 97318524526737) (lf 963864888860835870) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311307530437) (lf 1022431474018287628) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007253) (lf 846759202847375374) (lf 2007253) (lf 2007253))) (node (node (lf 102264984453258) (lf 1080959577006932014) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 783720899202629676) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 124807187480602) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 96766955749396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1351813) (lf 3473723) (lf 10335535130) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 1035953267681312868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 1135024765922148404) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 124809335242844) (lf 909355) (lf 909355))) (node (node (lf 96217938927759) (lf 3457387) (lf 114360350015526) (lf 96217938927759)) (node (lf 130304812916909) (lf 927843783054671900) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074416656526) (lf 9371981933915436531796) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312604388730732592) (lf 7305604284502109274124) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2080563219) (lf 139646432673799) (lf 972886377472131142) (lf 2080563219)) (node (lf 417827) (lf 7822230222052832739358) (lf 417827) (lf 417827)) (node (lf 119311441748167) (lf 138001461133326) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 855780695753490446) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302559) (lf 1135006070465789957) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 954857685043019820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14497218720) (lf 1022418281220735008) (lf 14497218720) (lf 14497218720)) (node (lf 3326221) (lf 936830092662407188) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598041) (lf 3162439) (lf 990895282852692000) (lf 598041)) (node (lf 7046766629) (lf 1135039056419192944) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 9371900854828492554298) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 16845930564) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 3375485) (lf 108863462883376) (lf 2214731789)) (node (lf 11142328842871013457934) (lf 1144027563506122780) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14027448465) (lf 1135039061855010928) (lf 14027448465) (lf 14027448465)) (node (lf 974947) (lf 747674510265991180) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 1134993975837704197) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740181) (lf 963883580558786590) (lf 101716973740181) (lf 101716973740181)) (node (lf 189121973354520) (lf 124807321649172) (lf 189121973354520) (lf 189121973354520)) (node (lf 1024123) (lf 127552879132686) (lf 1024123) (lf 1024123))) (node (node (lf 105014166282391) (lf 1026933971449659397) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551768223) (lf 9371972904725949218860) (lf 140200551768223) (lf 140200551768223)) (node (lf 134705812644005) (lf 1022413883442593828) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 87970996813846) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 6125039693076896153626) (lf 155659)) (node (lf 88521290481808) (lf 1135023663256404052) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 9298086850338686091310) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 16845684774) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1006739467) (lf 3391835) (lf 8117360116132747804708) (lf 1006739467)) (node (lf 3154468875) (lf 927836086473162780) (lf 3154468875) (lf 3154468875)) (node (lf 14832771213) (lf 963886882314944590) (lf 14832771213) (lf 14832771213)) (node (lf 1957999) (lf 1044959922884509788) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 98959536390149) (lf 990899682778251332) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 1135032458745249820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 1022395190134030348) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859763) (lf 118756651761676) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707979) (lf 1135001673023848492) (lf 50031738707979) (lf 50031738707979)) (node (lf 1396180759429300246) (lf 8486529181489698734110) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 104576584825608357357895706) (lf 1022425977131155478) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 720657310548230164) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3375413) (lf 990896381961666586) (lf 1597579)) (node (lf 125906229436579) (lf 139652339056647) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486189767) (lf 9371981913024715604014) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145189) (lf 124807321944120) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887580933094851559428) (lf 3424613) (lf 8560118003799113007142) (lf 9887580933094851559428)) (node (lf 11068532859376786292748) (lf 1080959575597105180) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232104534087) (lf 9298239990318203011150) (lf 52232104534087) (lf 52232104534087)) (node (lf 16040911055) (lf 846758103201513484) (lf 16040911055) (lf 16040911055))) (node (node (lf 83417800140907063963435012) (lf 125351036682245) (lf 14765506652) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 8855211861385427648542) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510599237781) (lf 1044959917515800588) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980549813) (lf 5903651735997144842254) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521691) (lf 1144009971924451374) (lf 51129505521691) (lf 51129505521691)) (node (lf 1414197357163397146) (lf 8412526040109193527340) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 69825364353055) (lf 1022425977399590938) (lf 69825364353055) (lf 69825364353055)) (node (lf 3383707) (lf 972880883537870868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3375425) (lf 90170691190816) (lf 319495)) (node (lf 783718705347707014) (lf 1135032459349426276) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286981) (lf 1144013269855060020) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1859772) (lf 1958125) (lf 1958125))) (node (node (lf 113810124955787) (lf 3441009) (lf 8560118009296671146032) (lf 113810124955787)) (node (lf 6936768500368374268044) (lf 1026922976333217820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434569) (lf 125358687682650) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 6051252709085342334988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118208171532435) (lf 783713205641134110) (lf 972891875030270032) (lf 118208171532435)) (node (lf 12550824099) (lf 9297969747952281223198) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 1022438071222370318) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577667257) (lf 103363623239694) (lf 16577667257) (lf 16577667257))) (node (node (lf 18144022421519) (lf 954865384510095418) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 117659287633964) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 138001461280800) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 120956211920916) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187975) (lf 3342663) (lf 104464342827040) (lf 1187975)) (node (lf 11342766245) (lf 1144052852273938439) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1135024766324801594) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 124807858077766) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 3473789) (lf 120958090969136) (lf 5436088337)) (node (lf 105015240155307) (lf 1035944469373550620) (lf 105015240155307) (lf 105015240155307)) (node (lf 1974481) (lf 1080989262411497562) (lf 1974481) (lf 1974481)) (node (lf 811059) (lf 8117360102938608271372) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1144001175697211422) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447573) (lf 9371873817837565493278) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384981) (lf 1022435872601735188) (lf 14564384981) (lf 14564384981)) (node (lf 2072827) (lf 8117243013746342936596) (lf 2072827) (lf 2072827))) (node (node (lf 105014032031887) (lf 1080977169192976462) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196232862) (lf 9372026947921477763116) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8707908163813707907236) (lf 1022425978070679588) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195163) (lf 8117360108436166410262) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 720660609083113498) (lf 548899)) (node (lf 11476983971) (lf 125358687952996) (lf 11476983971) (lf 11476983971)) (node (lf 11953940565910847266820) (lf 117659421851694) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 62129454243913) (lf 124807321878576) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403029131) (lf 3539291) (lf 101166076067876) (lf 10403029131)) (node (lf 12550774955) (lf 1026915279751708700) (lf 12550774955) (lf 12550774955)) (node (lf 15906611341) (lf 9371900865823608832078) (lf 15906611341) (lf 15906611341)) (node (lf 7584210991) (lf 1859678) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 113258623778844) (lf 13960183888) (lf 12013707411)) (node (lf 7583703087) (lf 1144040757645852700) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076869) (lf 1022405085738827788) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566565) (lf 127552744914956) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957989897477251082) (lf 927837189676056622) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 8855473070163815612446) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605909) (lf 1044959918186889238) (lf 68725718605909) (lf 68725718605909)) (node (lf 1720444884832075870) (lf 7674584206371291693076) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 108861986488346) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 126452763508826) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 9371783757939645825076) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145129) (lf 1130524465097834552) (lf 16175145129) (lf 16175145129))) (node (node (lf 11611021453) (lf 3408231) (lf 12617826342) (lf 11611021453)) (node (lf 103915728511147) (lf 927840484519739420) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 1080981572541087828) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 81373255860236) (lf 16040714415) (lf 16040714415))) (node (node (lf 117110136283283) (lf 126450682527751) (lf 891820484667686980) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 6862972508620426952734) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510330671253) (lf 1022401787338113038) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 6493974567954688507918) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 954862085975212084) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559979) (lf 8412553061706957799468) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832836817) (lf 1130524463084568602) (lf 14832836817) (lf 14832836817)) (node (lf 3260681) (lf 990896381559013396) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3506497) (lf 846773497706709024) (lf 1368199)) (node (lf 1035923583015338118) (lf 1080990361923141637) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 9372080995515052818484) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 124809335259228) (lf 1941675) (lf 1941675))) (node (node (lf 7600842263877932630150) (lf 3359091) (lf 103365904941104) (lf 7600842263877932630150)) (node (lf 8707709974640019669132) (lf 1144016568389681180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271052884099088) (lf 139652339056730) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8892402629997261095088) (lf 855771899526119436) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963857191877664902) (lf 927828393717252126) (lf 120960775323736) (lf 963857191877664902)) (node (lf 29140480991253) (lf 963872585442344990) (lf 29140480991253) (lf 29140480991253)) (node (lf 972895731106496662) (lf 16845488142) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 15638143161) (lf 7305793436785970806798) (lf 15638143161) (lf 15638143161))) (node (node (lf 52228882915351) (lf 1035930177937129530) (lf 52228882915351) (lf 52228882915351)) (node (lf 1135011022429913260) (lf 1144031964640034860) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 1022438072430329888) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 6493947550754970746902) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187973) (lf 3244369) (lf 8117504229121800667168) (lf 1187973)) (node (lf 11879653541) (lf 810734797835190300) (lf 11879653541) (lf 11879653541)) (node (lf 1663115) (lf 1080966172667232314) (lf 1663115) (lf 1663115)) (node (lf 7315693613) (lf 1022435876628267088) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456911) (lf 3383707) (lf 990895284463304760) (lf 11879456911)) (node (lf 131403519221927) (lf 14362034204) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948497) (lf 1135033558256894042) (lf 16174948497) (lf 16174948497)) (node (lf 2056437) (lf 828739303558807564) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 810742499852582956) (lf 14563877015) (lf 14563877015)) (node (lf 6936804533563976614036) (lf 8486457123895660675102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384969) (lf 1044959918052671508) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347548) (lf 6789095454835348815892) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 855771900802187406) (lf 117661971939333) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 21475295280) (lf 9297969756748374245422) (lf 21475295280) (lf 21475295280)) (node (lf 57731273252903) (lf 15235055652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391773) (lf 101165136543766) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 855780696558796826) (lf 1335429)) (node (lf 55528894308389) (lf 131955757719664) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369674949) (lf 1144031964774252590) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960214593576) (lf 1022438073504071728) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11476787339) (lf 3162463) (lf 120957285662756) (lf 11476787339)) (node (lf 11745452171) (lf 810743593928343580) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472298791052) (lf 1080981572138434638) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 8523735119) (lf 5534662810227242549260) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 116557158711324) (lf 1540190) (lf 14161207443)) (node (lf 7583703081) (lf 6420241643651337650206) (lf 7583703081) (lf 7583703081)) (node (lf 102762089264516544363790356) (lf 1022418279878557708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564533) (lf 5903633721598635327502) (lf 7852564533) (lf 7852564533))) (node (node (lf 837756402512576650) (lf 95666572050478) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3825639449) (lf 9372026940224896368670) (lf 3825639449) (lf 3825639449)) (node (lf 1567303803656110108) (lf 1022407285701640218) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 140204511772862) (lf 91269397528596) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 303109) (lf 3522871) (lf 972862188216320026) (lf 303109)) (node (lf 8412526040113556504708) (lf 139646903238746) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489772093574) (lf 9371900851529957670964) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 16845832248) (lf 893003) (lf 893003))) (node (node (lf 43433863667727) (lf 3211625) (lf 8117450189224807006246) (lf 43433863667727)) (node (lf 103915728511141) (lf 1026919677798285340) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532684431) (lf 1035944469373599828) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 6051225687487578062860) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7822230218758660702340) (lf 138546786828293) (lf 8560226106682844512324) (lf 7822230218758660702340)) (node (lf 1466419) (lf 783713202621235230) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1022413881966198798) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089207) (lf 720654012013346830) (lf 2089207) (lf 2089207))) (node (node (lf 10477894764999764770828) (lf 1026919680013271092) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911276699) (lf 963883581498310700) (lf 105015911276699) (lf 105015911276699)) (node (lf 14765719760) (lf 16845586458) (lf 14765719760) (lf 14765719760)) (node (lf 3195149) (lf 882786897133862932) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598021) (lf 3227973) (lf 7674674284960909033504) (lf 598021)) (node (lf 3825541159) (lf 1144040757645852677) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 9371873833230728282170) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 2056382) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 3252619) (lf 104465416568880) (lf 1140973581)) (node (lf 26941189316623) (lf 1026933971449659420) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948559) (lf 1144039664040001636) (lf 16174948559) (lf 16174948559)) (node (lf 974965) (lf 846766899294666764) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 1026907585385365534) (lf 15570108510) (lf 2214797335)) (node (lf 93091568007182266614972436) (lf 8855274911780210950174) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108003719927611542) (lf 1022408384810631188) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1108019664322756792) (lf 114358739402766) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 88521357615255) (lf 1144016568860000314) (lf 88521357615255) (lf 88521357615255)) (node (lf 138551150149804) (lf 1144008871808548908) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076773038304280612) (lf 10738229280) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 6789122477532624715798) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253521) (lf 3424597) (lf 120957017227296) (lf 1253521)) (node (lf 15637815465) (lf 86867458637852) (lf 15637815465) (lf 15637815465)) (node (lf 14027415693) (lf 8855464078357723643962) (lf 14027415693) (lf 14027415693)) (node (lf 1974509) (lf 15235416144) (lf 1974509) (lf 1974509))) (node (node (lf 14026940557) (lf 3506559) (lf 107764488110136) (lf 14026940557)) (node (lf 105015105904783) (lf 138552827412508) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586579) (lf 1144052852273938522) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 103363489021964) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 954857687928700972) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 117658348109854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368585) (lf 1022405086409916438) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050675347548) (lf 84672327663636) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214846493) (lf 1026937269984591877) (lf 2214846493) (lf 2214846493)) (node (lf 175925618933792) (lf 963872586516086830) (lf 175925618933792) (lf 175925618933792)) (node (lf 131407277777095) (lf 124807187578918) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522845) (lf 104463671738390) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 10067099670) (lf 155653)) (node (lf 10625473221738958618640) (lf 1080980466318344197) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 9371783754641110941742) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 1022435873809694758) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646761) (lf 3277145) (lf 8117315080136474017828) (lf 1646761)) (node (lf 3959791659) (lf 1144001175226662940) (lf 3959791659) (lf 3959791659)) (node (lf 15906513093) (lf 9298239979323086733370) (lf 15906513093) (lf 15906513093)) (node (lf 2072813) (lf 15235481688) (lf 2072813) (lf 2072813))) (node (node (lf 1204243) (lf 94566925828124) (lf 120959031279708) (lf 1204243)) (node (lf 8781442908838841073806) (lf 138546787336220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 9372026979807314968678) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 8117450174931155845132) (lf 2056403) (lf 2056403))) (node (node (lf 50029859676187) (lf 1035922481221517356) (lf 50029859676187) (lf 50029859676187)) (node (lf 1396146674166186006) (lf 1080950779504443422) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 52232909840411) (lf 124807187447830) (lf 52232909840411) (lf 52232909840411)) (node (lf 1139548161054572732) (lf 846764700808249364) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597575) (lf 3440943) (lf 990895282450038810) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 138552827502716) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027736542807803314182) (lf 9371972905825460846638) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404873) (lf 15235153968) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3514795) (lf 8560081975002093977638) (lf 1155085)) (node (lf 11068262641749675245580) (lf 95663551791132) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232238784583) (lf 1080977167783510094) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194319) (lf 6051198665889813790732) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004497941) (lf 14362402844) (lf 114361960742992) (lf 29139004497941)) (node (lf 132503030849709) (lf 774706003366477854) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 1022435872064864268) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007221) (lf 7305586271203111387150) (lf 2007221) (lf 2007221))) (node (node (lf 837756402512576650) (lf 1135002771930857477) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 32439015923739) (lf 8412499018511429255212) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 138001327013914) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 7674674278363839266836) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3506491) (lf 127553684439066) (lf 1613957)) (node (lf 127004935774371) (lf 1080989262411497477) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973286983) (lf 1144031965176905780) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 138003474776156) (lf 811051) (lf 811051))) (node (node (lf 113810124972175) (lf 3285391) (lf 120957419880486) (lf 113810124972175)) (node (lf 130304007577741) (lf 954865381221548060) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416623758) (lf 9298239993616737894484) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192074417) (lf 8117261023746805940236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256524826167014998022) (lf 774706006252159006) (lf 120959567364166) (lf 10256524826167014998022)) (node (lf 12550840499) (lf 963869286907412510) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 1022425976594284558) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 7674638246268285353998) (lf 16577781975) (lf 16577781975))) (node (node (lf 18144022454295) (lf 1135006071070359604) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224218816401005428890) (lf 8412670155297269645356) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 120960776274080) (lf 124807187529760) (lf 120960776274080) (lf 120960776274080)) (node (lf 3162383) (lf 114359142055956) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598057) (lf 3211591) (lf 103364831199264) (lf 598057)) (node (lf 3825606697) (lf 1144046255673950320) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 117660227158074) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 1022431477910601798) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 3391869) (lf 8117504237917893689392) (lf 3288473613)) (node (lf 11142328842871013425166) (lf 117661971939356) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 132505178595473) (lf 1144046261109768304) (lf 132505178595473) (lf 132505178595473)) (node (lf 974931) (lf 91268860657676) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 1134993976442454046) (lf 5972893717) (lf 5972893717)) (node (lf 103915996995749) (lf 927828390697353246) (lf 103915996995749) (lf 103915996995749)) (node (lf 189121973256216) (lf 1022424877485293588) (lf 189121973256216) (lf 189121973256216)) (node (lf 1040507) (lf 5682272796012252938260) (lf 1040507) (lf 1040507))) (node (node (lf 105014166282383) (lf 1026933973664432206) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015844126878) (lf 9298194935630231552044) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108474179749) (lf 1022418281489170468) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 7305658333195195957270) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 6493974574551758274586) (lf 286731)) (node (lf 2617548835) (lf 1144030862511161428) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 954858784554647598) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 1022418282294476848) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3440987) (lf 96768029491236) (lf 1812045835)) (node (lf 3959775267) (lf 954857684640038940) (lf 3959775267) (lf 3959775267)) (node (lf 15906513037) (lf 954876376740692046) (lf 15906513037) (lf 15906513037)) (node (lf 7584211047) (lf 15235514460) (lf 7584211047) (lf 7584211047))) (node (node (lf 5570224147) (lf 98964972404764) (lf 13154877508) (lf 5570224147)) (node (lf 1450033) (lf 1144039658134208540) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 1022398488668962828) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 990868890144440332) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 1144008872278605868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1396180759026647062) (lf 8855464062964560855070) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 104576584816600607743361050) (lf 1022435872735952918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529118) (lf 87970862596116) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335443) (lf 3424565) (lf 12751945754) (lf 1335443)) (node (lf 99517413531813) (lf 139652339130494) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151171) (lf 9298239972726016966702) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241481) (lf 1022425979412856888) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652990688889487364) (lf 3457381) (lf 101166210285606) (lf 9887652990688889487364)) (node (lf 11068532857727317475340) (lf 1135002771930857500) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232104501263) (lf 9372026966613175435342) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 855765302456254476) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 125353251864604) (lf 1556574) (lf 83418980732527781374738436)) (node (lf 132503030833297) (lf 9297933719155262193694) (lf 132503030833297) (lf 132503030833297)) (node (lf 134704738771141) (lf 15234859020) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 6493947546356924235790) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944730714125) (lf 837768495663366196) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104749883086422042) (lf 9297969755648862617644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576312102422429726) (lf 1022431474957811738) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178761) (lf 990895282047385620) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3408193) (lf 6494001599448057430048) (lf 581639)) (node (lf 8486285992611741450374) (lf 1144039658134208517) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 9371972909123995729972) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 2056380) (lf 1941731) (lf 1941731))) (node (node (lf 113811198828687) (lf 3457393) (lf 101166881374256) (lf 113811198828687)) (node (lf 8707709976289488486564) (lf 1035930175722176540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513271052884099144) (lf 126458199326810) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 132506789224625) (lf 6125039685380314759180) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 711652314142883974) (lf 810734803271188510) (lf 120960238452816) (lf 711652314142883974)) (node (lf 12550824083) (lf 9371756724247253647390) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 124804099981326) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443580633) (lf 12617629710) (lf 16443580633) (lf 16443580633))) (node (node (lf 52229017165847) (lf 102263507599418) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100906021037) (lf 1026938374328188972) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 1022425977802244128) (lf 1892579) (lf 1892579)) (node (lf 3293455) (lf 9932881940) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253511) (lf 3457359) (lf 12751994912) (lf 1253511)) (node (lf 11879653543) (lf 1144052852877934716) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1144031965579558970) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 1044959921408114758) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 3506557) (lf 11811930160) (lf 5436219409)) (node (lf 97318524510351) (lf 1080980466318344220) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712273) (lf 1135032458745249882) (lf 1712273) (lf 1712273)) (node (lf 679987) (lf 96766418878476) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 1144001175831429150) (lf 10268893333) (lf 10268893333)) (node (lf 101716973625493) (lf 963886879093719070) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 1022438071625023508) (lf 14564384969) (lf 14564384969)) (node (lf 2089211) (lf 82473304375316) (lf 2089211) (lf 2089211))) (node (node (lf 105014031999119) (lf 1135020364117164037) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650795946142) (lf 9372080991117006307372) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003056068993060733092) (lf 1022438072698765348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244315) (lf 96767089967126) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 87971265249306) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 125358687969380) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 1035945573717164078) (lf 14295802051) (lf 14295802051)) (node (lf 62129454243881) (lf 104465416806448) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476770955) (lf 3178845) (lf 104466222448676) (lf 11476770955)) (node (lf 11611234443) (lf 1080958476085461020) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472298791108) (lf 117661569335374) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 8523735143) (lf 2056286) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 113254932381703) (lf 118759873036376) (lf 14161191059)) (node (lf 3288703017) (lf 1135039055815114780) (lf 3288703017) (lf 3288703017)) (node (lf 51133264076821) (lf 1022407284762116108) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566549) (lf 5682263785514463297550) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957989897410068490) (lf 954858787440328750) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 466985) (lf 9298194927933650157598) (lf 466985) (lf 466985)) (node (lf 51133398294557) (lf 15234940950) (lf 51133398294557) (lf 51133398294557)) (node (lf 14093884496544902529118) (lf 8117306064141126238228) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3408183) (lf 8117504225823265783834) (lf 1089541)) (node (lf 6641602578041397330052) (lf 131950321729626) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 963883582035181620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855486620552901755048) (lf 124806918553656) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774698310208405636) (lf 3424615) (lf 882809991709884454) (lf 774698310208405636)) (node (lf 97318390292621) (lf 954862082686615580) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967751) (lf 1135024768069632084) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762097385646) (lf 7305586270103599759372) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117110136316053) (lf 126452897726492) (lf 8560181070686570725444) (lf 117110136316053)) (node (lf 1080961229026328720) (lf 7600842271570151194654) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 134705007206549) (lf 1022405085873045518) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800679) (lf 6789122473134578204686) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129505521685) (lf 117659824193541) (lf 51129505521685) (lf 51129505521685)) (node (lf 105016045559963) (lf 8486340038001930223660) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832836769) (lf 124804905287706) (lf 14832836769) (lf 14832836769)) (node (lf 3293449) (lf 104463537520660) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3522881) (lf 7674638256163890004000) (lf 1630343)) (node (lf 1384489) (lf 1135033558256893957) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 963883582437834810) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 16845881438) (lf 1958115) (lf 1958115))) (node (node (lf 7600842271574581174406) (lf 3391859) (lf 12617908272) (lf 7600842271574581174406)) (node (lf 8707709976289488437388) (lf 954876376337989660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716465226540187664) (lf 1035953272982913124) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1085498367919390896) (lf 7674566187574735667212) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963857191810515078) (lf 954849991347306526) (lf 14496284760) (lf 963857191810515078)) (node (lf 31339638464533) (lf 837756398149779486) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068054) (lf 1022401787740766228) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 135256306680024) (lf 7674728318260832927758) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 52228882915343) (lf 1080966174076698682) (lf 52228882915343) (lf 52228882915343)) (node (lf 138551150198964) (lf 1026915279752085548) (lf 138551150198964) (lf 138551150198964)) (node (lf 64328477483045) (lf 1130524463487221792) (lf 64328477483045) (lf 64328477483045)) (node (lf 3227925) (lf 846761402407534614) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253509) (lf 3260753) (lf 936836689732173856) (lf 1253509)) (node (lf 12416524453) (lf 927828389891653660) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 1135009369000984634) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 1022438075651555408) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 3408255) (lf 12617973816) (lf 14026940559)) (node (lf 105015240155279) (lf 125358687682588) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1144040757645852762) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 101164465455116) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 837764097616855084) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 8855392005370522796062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384921) (lf 15234924564) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065756268) (lf 846761402273316884) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 855771900802154638) (lf 117661972357204) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 21475295264) (lf 9371756733043346669614) (lf 21475295264) (lf 21475295264)) (node (lf 108203214782563847118798918) (lf 16845668388) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440925) (lf 104466222333974) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 8117360110635189665818) (lf 1597573)) (node (lf 55528894341157) (lf 131955757736048) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 1026916379263713326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404901) (lf 1130524464560963632) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624270987) (lf 3244383) (lf 11006623780) (lf 13624270987)) (node (lf 12550758563) (lf 837765192095219740) (lf 12550758563) (lf 12550758563)) (node (lf 1062970471896088716) (lf 1135024767666978894) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8523735087) (lf 5682236762817187397644) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 116553869918215) (lf 15570796648) (lf 12013756563)) (node (lf 7583703057) (lf 6862963501421172195358) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 124807187365900) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 6124994650483552600078) (lf 7852433461) (lf 7852433461))) (node (node (lf 86871821664394) (lf 1026916381478387758) (lf 86871821664394) (lf 86871821664394)) (node (lf 12416622761) (lf 9372080983420424912926) (lf 12416622761) (lf 12416622761)) (node (lf 1810645) (lf 1022408385213284378) (lf 1810645) (lf 1810645)) (node (lf 140204511707326) (lf 846773496901402644) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 565253) (lf 3359035) (lf 118757591285786) (lf 565253)) (node (lf 1368103) (lf 139647037456474) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 117659824504884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 15235268796) (lf 892971) (lf 892971))) (node (node (lf 81604190059559036492267526) (lf 3309929) (lf 107763280150566) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 1080962874132037660) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656582) (lf 1080980466318393428) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510992432) (lf 6493947545257412608012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 954862087049461892) (lf 138547391594524) (lf 13154107460) (lf 954862087049461892)) (node (lf 434227) (lf 9297942726354516951070) (lf 434227) (lf 434227)) (node (lf 9002984002601856041108) (lf 1022418280012775438) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023655) (lf 87970459942926) (lf 2023655) (lf 2023655))) (node (node (lf 10478164982626875818004) (lf 1035926877187244037) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105015911211163) (lf 927836087278747692) (lf 105015911211163) (lf 105015911211163)) (node (lf 120960776274080) (lf 1022407286104293408) (lf 120960776274080) (lf 120960776274080)) (node (lf 3244301) (lf 107762072190996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204817) (lf 3260741) (lf 8117396142730743578656) (lf 204817)) (node (lf 7046766631) (lf 1144040758115811430) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 954865381624414266) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 1022425980218163268) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3449251) (lf 12752126000) (lf 2214731791)) (node (lf 61026184060967) (lf 1035941170838618140) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027448465) (lf 1080990368768327782) (lf 14027448465) (lf 14027448465)) (node (lf 958563) (lf 7674584201973245181964) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 1035914782559158277) (lf 3825410071) (lf 3825410071)) (node (lf 11363716796102272647188) (lf 9297996769550045495326) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 1022413882368851988) (lf 1777753) (lf 1777753)) (node (lf 135255501242552) (lf 972855591146553358) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 88521357615247) (lf 954876379626373198) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911243935) (lf 8486529189186280128556) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598382910851810972958756) (lf 15235022880) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162391) (lf 846764700942467094) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384593) (lf 3490133) (lf 10738188320) (lf 1384593)) (node (lf 15637881001) (lf 1026907583170199580) (lf 15637881001) (lf 15637881001)) (node (lf 14832722117) (lf 9298185936127558189114) (lf 14832722117) (lf 14832722117)) (node (lf 16175177901) (lf 16846028880) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 3539327) (lf 114361557975096) (lf 11879587985)) (node (lf 105015105872015) (lf 139652339056668) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 9371981942711529554020) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 12617613324) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 117659287986220) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424645268) (lf 1080981568917209118) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368537) (lf 1022407285433204758) (lf 14564368537) (lf 14564368537)) (node (lf 1711436585663037532) (lf 6051252713483388846100) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2214846489) (lf 1026937272199315540) (lf 2214846489) (lf 2214846489)) (node (lf 4765294659) (lf 837765194242801710) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 124807321796646) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522847) (lf 12751912982) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3326241) (lf 127553416003606) (lf 90119)) (node (lf 10805829785) (lf 1080980467727859796) (lf 10805829785) (lf 10805829785)) (node (lf 14161633475) (lf 963883581632528430) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 1044959919260631078) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 3342681) (lf 91270471270436) (lf 7379454317793767374980)) (node (lf 3154468899) (lf 810742494416699420) (lf 3154468899) (lf 3154468899)) (node (lf 14027366541) (lf 9372026955618059157562) (lf 14027366541) (lf 14027366541)) (node (lf 16980484269) (lf 16846094424) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 95666437472284) (lf 12752224350) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 139646433181724) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 963886882651390098) (lf 9372081023002843512934) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056371) (lf 936825694615896076) (lf 2056371) (lf 2056371))) (node (node (lf 50031738724379) (lf 1080958477495304236) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396180759429398566) (lf 1134993975838195742) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 104576584825608357357961290) (lf 124807321665558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548160517701820) (lf 855771900062990356) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1204363) (lf 3457327) (lf 103364428546074) (lf 1204363)) (node (lf 99517413499043) (lf 139652339056645) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736546106405347334) (lf 8855473078959908634670) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638257865) (lf 16845766704) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957921293) (lf 3375461) (lf 96768163708966) (lf 24740957921293)) (node (lf 11068532859376786292772) (lf 1026916379263352860) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523106831) (lf 1135020364117262414) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 6493920523659648335884) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801155093) (lf 6040027141) (lf 13960200272) (lf 46732801155093)) (node (lf 132503030849705) (lf 8412490003615593103390) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330785989) (lf 1022438071088152588) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549861) (lf 675618015739559950) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236565) (lf 1135002772535476270) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414197357163462698) (lf 9297942734051098345516) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 52232909873183) (lf 124807321698330) (lf 52232909873183) (lf 52232909873183)) (node (lf 3514795) (lf 101165002326036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 3522875) (lf 7674584212968361459744) (lf 122887)) (node (lf 127005338443943) (lf 1080989263820882020) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028807) (lf 1026919677798596660) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 15235252318) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 3375473) (lf 11140841510) (lf 113811198713999)) (node (lf 103915460010125) (lf 117660226895900) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071970524325265550) (lf 9372026969911710318676) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507191877809) (lf 693631314737446924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118207768879251) (lf 774706006386376734) (lf 13288325190) (lf 118207768879251)) (node (lf 12148170915) (lf 8412526032412612132894) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 1022431474152505358) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798361) (lf 96766553096206) (lf 16577798361) (lf 16577798361))) (node (node (lf 18144022454287) (lf 1144013270325116980) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227823600260169882) (lf 8855392013067104190508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 138001327063072) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 972858889681436692) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014184452) (lf 3227975) (lf 12617777184) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 1144052852273938437) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1035945574522470458) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 1022435875957178438) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 3416479) (lf 114361021104176) (lf 5435957261)) (node (lf 11142328842320922066958) (lf 116554273030172) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1712329) (lf 1144052858179534972) (lf 1712329) (lf 1712329)) (node (lf 974899) (lf 846773496364531724) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 1134993975837704199) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995733) (lf 8855364983772758523934) (lf 103915996995733) (lf 103915996995733)) (node (lf 1549287205720621080) (lf 1022425976996937748) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1007707) (lf 5903633724897170210836) (lf 1007707) (lf 1007707))) (node (node (lf 87421577519247) (lf 1026933973798649934) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650796044462) (lf 9371981911925203976236) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229124) (lf 124807187562532) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 8117315072439892623382) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 846764701210902554) (lf 548875)) (node (lf 11208532131) (lf 14362034181) (lf 11208532131) (lf 11208532131)) (node (lf 11953868501719538221060) (lf 8855392014166615818286) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129454243941) (lf 124807187660848) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 3473755) (lf 7231952429390097743908) (lf 1812062219)) (node (lf 11745468587) (lf 117659287257116) (lf 11745468587) (lf 11745468587)) (node (lf 14832672909) (lf 8855392031758801862734) (lf 14832672909) (lf 14832672909)) (node (lf 8523751535) (lf 16846127196) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 98965106622492) (lf 13289095238) (lf 10134659219)) (node (lf 3288719405) (lf 1080990361923141660) (lf 3288719405) (lf 3288719405)) (node (lf 51132995624981) (lf 1022399588180606988) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056518695862450) (lf 120955675049996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590831888008332066826) (lf 810743599364210734) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 9298185920734395400222) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 1022438071759241238) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1720444884832141422) (lf 6789140490831622602772) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597587) (lf 3473717) (lf 8117450182627737239578) (lf 1597587)) (node (lf 125905692598437) (lf 125351037190149) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486173379) (lf 9372026949020989390894) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241449) (lf 1022431476971077688) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887652997286160605188) (lf 3506533) (lf 104466222465062) (lf 9887652997286160605188)) (node (lf 11068532859376786243596) (lf 1144009971319816220) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100949364644900102929465358) (lf 9372081009808703979598) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 8117234002149041668108) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 126450682527749) (lf 15570813032) (lf 83418980840614172431630340)) (node (lf 797232803100295312) (lf 9371720695450234617886) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307415701) (lf 16845471756) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547829) (lf 693632414249074702) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237069845) (lf 927840488210939956) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104749883086422042) (lf 9371756731943835041836) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576329145188302878) (lf 1022435873004388378) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 3211529) (lf 103364025892884) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171591) (lf 3440961) (lf 8117315077937450762272) (lf 1171591)) (node (lf 1035920284480454790) (lf 1144039658604183652) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 9371981916323250487348) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 124807858864198) (lf 2056429) (lf 2056429))) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 104466222546992) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 1080966172666970140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513254010252492816) (lf 131955757547610) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1085498367919587536) (lf 6493974566855176880140) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7895918115861830975622) (lf 810734803405406238) (lf 13959413840) (lf 7895918115861830975622)) (node (lf 837768498751226002) (lf 7600896314765679738910) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 1044959917650018318) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443580601) (lf 104463134867470) (lf 16443580601) (lf 16443580601))) (node (node (lf 52229017165839) (lf 1026922978548154426) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905971885) (lf 1080981569856733228) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859779) (lf 1022431475360464928) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 127553281785876) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384583) (lf 3178833) (lf 8117450185926272122912) (lf 1384583)) (node (lf 12416524455) (lf 774706000279355420) (lf 12416524455) (lf 12416524455)) (node (lf 1695947) (lf 1026922976333479994) (lf 1695947) (lf 1695947)) (node (lf 7584194605) (lf 15235334214) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3539325) (lf 127555160834096) (lf 9731956877)) (node (lf 105015240155303) (lf 1135023662652096540) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948497) (lf 1144039658134208602) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395718072385586) (lf 7231952416195958210572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 783720902088310828) (lf 10805780631) (lf 10805780631)) (node (lf 134702591025301) (lf 954849988461625374) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777879) (lf 1130524462681915412) (lf 1777879) (lf 1777879)) (node (lf 2056379) (lf 5903651739295679725588) (lf 2056379) (lf 2056379))) (node (node (lf 720663361889681550) (lf 1135020364721520718) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 3825606689) (lf 963869287981154350) (lf 3825606689) (lf 3825606689)) (node (lf 9003074083391570215076) (lf 124805576376356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277083) (lf 8117396137233185439766) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 8117315074638915878938) (lf 1138821)) (node (lf 8338730055520019054755) (lf 126458199326725) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 1080981569990950958) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227529) (lf 1022425978875985968) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624254603) (lf 3244381) (lf 12617809956) (lf 13624254603)) (node (lf 11745452195) (lf 1135001672419213340) (lf 11745452195) (lf 11745452195)) (node (lf 990906280788394124) (lf 1026938376609890382) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7449927759) (lf 15571116136) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 113258757996572) (lf 14497054808) (lf 10403111059)) (node (lf 3288702993) (lf 1144046255204073500) (lf 3288702993) (lf 3288702993)) (node (lf 48933972254741) (lf 1022408384273760268) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 666610816484802574) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008776339) (lf 117659422220334) (lf 102815008776339) (lf 102815008776339)) (node (lf 466969) (lf 9371981904228622581790) (lf 466969) (lf 466969)) (node (lf 68725718605853) (lf 16845553686) (lf 68725718605853) (lf 68725718605853)) (node (lf 140204511772910) (lf 90169885884436) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 106501) (lf 3424567) (lf 936833391197290522) (lf 106501)) (node (lf 8412490009117514285188) (lf 138546787336197) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 9371873829932193398836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 1044959920468590648) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 3457383) (lf 104464745480230) (lf 1171471)) (node (lf 103915460059301) (lf 117659824193564) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 1144031967324389460) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 675616916227932172) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 131948911755269) (lf 108864805060676) (lf 810731505810817156)) (node (lf 1080961229026295952) (lf 7822203200455068467230) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9003002018649834406084) (lf 1022407284896333838) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040503) (lf 846764700405596174) (lf 1040503) (lf 1040503))) (node (node (lf 51129505521677) (lf 98962086723589) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399648923) (lf 9297996777246626889772) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832771233) (lf 1044959918455324698) (lf 14832771233) (lf 14832771233)) (node (lf 3326217) (lf 12751896596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139271) (lf 3547567) (lf 8117360113933724549152) (lf 139271)) (node (lf 2751782949) (lf 1135033558861054054) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 8486430117691059191866) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 127558584090728) (lf 2056431) (lf 2056431))) (node (node (lf 7600842271574514024582) (lf 3424627) (lf 936853187909517360) (lf 7600842271574514024582)) (node (lf 1433647) (lf 117661569237020) (lf 1433647) (lf 1433647)) (node (lf 1513271052884049936) (lf 1080989269256700004) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1085498367650955440) (lf 720652912501719052) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 117658348478494) (lf 14764720220) (lf 1253401)) (node (lf 11363716797751741530148) (lf 8412553054010376405022) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076770979996205891734) (lf 1022405086275698708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135256306679992) (lf 882783598598979598) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 52228882882575) (lf 1135009369000722437) (lf 52228882882575) (lf 52228882882575)) (node (lf 138551150198956) (lf 1035922479141044268) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731139018789) (lf 124805307940896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 8117261029244364079126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384581) (lf 3293521) (lf 114359947362336) (lf 1384581)) (node (lf 15637749925) (lf 954849988058529820) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 1144016568389943354) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 124808529166416) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 3441023) (lf 104465953439800) (lf 10805715085)) (node (lf 131404458762415) (lf 126458199326748) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 1135039055815114842) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 104466222252044) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 927836090164428844) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 9298113863140357341214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368585) (lf 16845537300) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756252) (lf 8117261028144852451348) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 855771350710796430) (lf 116554273030149) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 21475229728) (lf 7600896323561772761134) (lf 21475229728) (lf 21475229728)) (node (lf 108203214782563847118798886) (lf 1022413883576811558) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473693) (lf 103364160110614) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 96767358402586) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 138552827412485) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1080959575597465646) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 96763667791920) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476885643) (lf 3277151) (lf 6789194543922755797030) (lf 11476885643)) (node (lf 12550758539) (lf 927837185984806940) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472298741900) (lf 1144031966921736270) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7449731119) (lf 5903597691702104670220) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 116557292929052) (lf 13154893892) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 7600833264370896437278) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726246480931749908) (lf 124807321583628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2072821) (lf 6493929531958414721038) (lf 2072821) (lf 2072821))) (node (node (lf 102265185853586) (lf 1035923578652311557) (lf 102265185853586) (lf 102265185853586)) (node (lf 12416622745) (lf 7822203208151649861676) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 1022413882771505178) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443678910) (lf 855780696156143636) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1155205) (lf 3391803) (lf 990876586725834778) (lf 1155205)) (node (lf 6912548903) (lf 1035953265466703877) (lf 6912548903) (lf 6912548903)) (node (lf 1646665) (lf 1035945574119817268) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 124807858847814) (lf 909411) (lf 909411))) (node (node (lf 81605370651179753903570950) (lf 3359083) (lf 108862791794726) (lf 81605370651179753903570950)) (node (lf 130304007577765) (lf 1135006070465789980) (lf 130304007577765) (lf 130304007577765)) (node (lf 936862535504150670) (lf 1135023662652145748) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488510795824) (lf 6789095450437302304780) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954862087250813060) (lf 139646432673797) (lf 8560226107782356140102) (lf 954862087250813060)) (node (lf 3959857203) (lf 9371729702649489375262) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 124807187382286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023639) (lf 7305658328797149446158) (lf 2023639) (lf 2023639))) (node (node (lf 10478164980977407000588) (lf 1035926879268028468) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150620029098) (lf 8412643133699505373228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14765719712) (lf 1022408385615937568) (lf 14765719712) (lf 14765719712)) (node (lf 3260685) (lf 891794096388620308) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335889) (lf 3293509) (lf 828750298675085344) (lf 335889)) (node (lf 3288670245) (lf 1144040758250029158) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 8486457139288823463994) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 1022438074846249028) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 3187075) (lf 8117450194722365145136) (lf 3288473615)) (node (lf 11142049619144025096206) (lf 1080977167783411740) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 132505178595529) (lf 1135033564296872038) (lf 132505178595529) (lf 132505178595529)) (node (lf 958547) (lf 90169349013516) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 1035914784640122910) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447603) (lf 9371783745845017919518) (lf 103916265447603) (lf 103916265447603)) (node (lf 189121973354568) (lf 1022418280415428628) (lf 189121973354568) (lf 189121973354568)) (node (lf 134155989614776) (lf 120955809267726) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 105014166282395) (lf 117661569704014) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866543) (lf 8855464070661142249516) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678058756990325784612) (lf 16845635616) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211543) (lf 8117288050842128351254) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646737) (lf 3178841) (lf 127554087092256) (lf 1646737)) (node (lf 8560118009301034123428) (lf 1035914782559158300) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13624713357) (lf 8855473085556978401338) (lf 13624713357) (lf 13624713357)) (node (lf 16980484325) (lf 1022438076188426328) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 138547525812229) (lf 120958627840056) (lf 14027071633)) (node (lf 131404458745999) (lf 125351037190172) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916739) (lf 9372026978707803340900) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 990896381022142476) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 94566926204972) (lf 14564139161) (lf 14564139161)) (node (lf 3825623079) (lf 1135024764445753374) (lf 3825623079) (lf 3825623079)) (node (lf 1777865) (lf 1022408384944848918) (lf 1777865) (lf 1777865)) (node (lf 139104127525053) (lf 6125039689778361270292) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214846481) (lf 1026937272333533268) (lf 2214846481) (lf 2214846481)) (node (lf 13356277955) (lf 8486340039101441851438) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 1022424878693253158) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178785) (lf 114359276273686) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 548871) (lf 3178789) (lf 6051252716781923729434) (lf 548871)) (node (lf 10805829777) (lf 1135023662652096517) (lf 10805829777) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 8486430111093989425198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 15235072038) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1138699) (lf 3359067) (lf 846773497975144484) (lf 1138699)) (node (lf 3959808043) (lf 837764092583575580) (lf 3959808043) (lf 3959808043)) (node (lf 15906611409) (lf 9372080998813587701818) (lf 15906611409) (lf 15906611409)) (node (lf 1941677) (lf 124809334472796) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 95666571690012) (lf 1556668) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 1080989262411497500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 9372081028500401651824) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 114358605185036) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 1135001672419213317) (lf 50031738740763) (lf 50031738740763)) (node (lf 1396180759429398550) (lf 1144001175227154462) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 104576584825608357357961242) (lf 138001461198870) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9335178535360133824700) (lf 8117288049742616723476) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3309873) (lf 12617728026) (lf 1335435)) (node (lf 125905692565667) (lf 139652339114110) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393167559) (lf 9298194936729743179822) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257833) (lf 124807187726392) (lf 15638257833) (lf 15638257833))) (node (node (lf 80999653353768227677749252) (lf 3391845) (lf 7231952430489609371686) (lf 80999653353768227677749252)) (node (lf 90673421184014633310388236) (lf 1035923578652311580) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232238784527) (lf 9371981930616901648462) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 6789068428839538032652) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801187861) (lf 8926216220) (lf 14497071192) (lf 46732801187861)) (node (lf 132503030849681) (lf 8486276979910565527582) (lf 132503030849681) (lf 132503030849681)) (node (lf 121510599237829) (lf 124803965763596) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980549845) (lf 82472901722126) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143888236557) (lf 1144009971790233646) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414197357163462682) (lf 9371729710346070769708) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 69825364451359) (lf 138001461231642) (lf 69825364451359) (lf 69825364451359)) (node (lf 3547567) (lf 104466222317588) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3350935) (lf 8117306070738196004896) (lf 188423)) (node (lf 127005338427555) (lf 1135032458745249797) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 1080962874132348980) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 127558584074344) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 96217938911371) (lf 3408241) (lf 855785096081768496) (lf 96217938911371)) (node (lf 130304812884133) (lf 102260621656092) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 9372081013107238862932) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 84671790792716) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118208171548823) (lf 783713205506916382) (lf 127556637229126) (lf 118208171548823)) (node (lf 12148170899) (lf 8855247890182446678046) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1022435872199081998) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577798329) (lf 828740403070435342) (lf 16577798329) (lf 16577798329))) (node (node (lf 52229017165851) (lf 954865381221548037) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399665325) (lf 9371900847131911159852) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 124807321747488) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 990873288190951444) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1106053) (lf 3260743) (lf 990896382364319776) (lf 1106053)) (node (lf 7046897705) (lf 1144052852743716988) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 1080981570796257338) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1022438074980466758) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 3441021) (lf 118759067680816) (lf 3288604689)) (node (lf 97318524510375) (lf 1026937269984591900) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948553) (lf 1035953265466703962) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 855780695619272716) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 1134993976576671774) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447589) (lf 9298086841542593069086) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384981) (lf 1022431474555158548) (lf 14564384981) (lf 14564384981)) (node (lf 1007675) (lf 6789077440436839301140) (lf 1007675) (lf 1007675))) (node (node (lf 105014032031895) (lf 1035941170838618117) (lf 105014032031895) (lf 105014032031895)) (node (lf 139650796044446) (lf 9298239971626505338924) (lf 139650796044446) (lf 139650796044446)) (node (lf 9003074085041039229092) (lf 124807321780260) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 846773497035620374) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 8117288053041151606810) (lf 548883)) (node (lf 12013838499) (lf 125358687682565) (lf 12013838499) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 9371900848231422787630) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498665) (lf 104465416609840) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9597722763) (lf 3490139) (lf 8117396144929766834212) (lf 9597722763)) (node (lf 11611234467) (lf 94564040146972) (lf 11611234467) (lf 11611234467)) (node (lf 15906414733) (lf 9298113889528636407886) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 127558583386206) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 113254932381701) (lf 114361826525264) (lf 10403094675)) (node (lf 62125695688749) (lf 1135033558256893980) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 1022401787203895308) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 9396011020) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897477251090) (lf 837765197128482862) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 466997) (lf 9371972897029367824414) (lf 466997) (lf 466997)) (node (lf 1810525) (lf 124804636852246) (lf 1810525) (lf 1810525)) (node (lf 1720444884832141406) (lf 7231862348601457147924) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1597603) (lf 3522869) (lf 107762474844186) (lf 1597603)) (node (lf 125906229469349) (lf 126450683035653) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 9372080992216517935150) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145161) (lf 1022438074040942648) (lf 16175145161) (lf 16175145161))) (node (node (lf 11610988683) (lf 3359079) (lf 972880884745830438) (lf 11610988683)) (node (lf 97318390292645) (lf 837768490630152220) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 117661971988564) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718383) (lf 666609716973174796) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980840616371656237060) (lf 126452763508764) (lf 7674737355146901635140) (lf 83418980840616371656237060)) (node (lf 1080961229026328744) (lf 6641611579735509680158) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 134704738771093) (lf 1022399588314824718) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443416757) (lf 84671925010446) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129237069837) (lf 954862082686615557) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559987) (lf 837764094731173932) (lf 105016045559987) (lf 105016045559987)) (node (lf 12913288357382577569822) (lf 1022438072027676698) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227913) (lf 12617678868) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3473729) (lf 91270202834976) (lf 1237127)) (node (lf 1035923583082487942) (lf 1144039658738401380) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047094345) (lf 9372026952319524274228) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 124808529952848) (lf 1941707) (lf 1941707))) (node (node (lf 7600770206283894702214) (lf 3539313) (lf 990895283926433840) (lf 7600770206283894702214)) (node (lf 8707709976289488486540) (lf 1135009369000722460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226540187664) (lf 138552827412570) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1085498367919587504) (lf 846764700271378444) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963853893275631750) (lf 837756401169678366) (lf 127557308317776) (lf 963853893275631750)) (node (lf 1482805) (lf 7822257243650597011486) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068102) (lf 15234875406) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16443449529) (lf 12751847438) (lf 16443449529) (lf 16443449529))) (node (node (lf 17044242358287) (lf 1035930177802911802) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916332548268) (lf 1135024765385277484) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859747) (lf 1022435873407041568) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 5903651740395191353366) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 3211601) (lf 7674737335355692335136) (lf 1646727)) (node (lf 15637749927) (lf 783713199668314140) (lf 15637749927) (lf 15637749927)) (node (lf 1663171) (lf 1035930175722438714) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 16845946950) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 3359103) (lf 104466222612536) (lf 10805715087)) (node (lf 97318524477583) (lf 1144030862041055260) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948553) (lf 1080990361923141722) (lf 16174948553) (lf 16174948553)) (node (lf 2023669) (lf 7674674273965792755724) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 783720902222528556) (lf 12416393367) (lf 12416393367)) (node (lf 103915996881045) (lf 8412670147600688250910) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384921) (lf 124804502634516) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 6493947549655459119124) (lf 2072701) (lf 2072701))) (node (node (lf 855771900802187414) (lf 1144027563976278094) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175925618933792) (lf 810743596478529582) (lf 175925618933792) (lf 175925618933792)) (node (lf 1892455) (lf 1044959919126413348) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 828744801116946454) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 91269800181786) (lf 1204357)) (node (lf 1351717) (lf 126458199326727) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 1135024765519495214) (lf 14295834821) (lf 14295834821)) (node (lf 13282128667113555558440) (lf 1022431476434206768) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403045515) (lf 3342685) (lf 12752027684) (lf 10403045515)) (node (lf 12550791339) (lf 1144008871808172060) (lf 12550791339) (lf 12550791339)) (node (lf 1062963874826322060) (lf 1035945575864647758) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449927727) (lf 16846225512) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 116553869918213) (lf 14765490268) (lf 12013723795)) (node (lf 7583703085) (lf 1144052852273938460) (lf 7583703085) (lf 7583703085)) (node (lf 51132995510293) (lf 1022413881831981068) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564565) (lf 81373390077966) (lf 7852564565) (lf 7852564565))) (node (node (lf 102815008776331) (lf 95666437832750) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825639465) (lf 9298239963929923944478) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 1022405086678351898) (lf 68725718556701) (lf 68725718556701)) (node (lf 1148555360443678910) (lf 6494001592850987663380) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 172037) (lf 3473719) (lf 114359544709146) (lf 172037)) (node (lf 8412526037914533249156) (lf 138547391594586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 954862083089530932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 15235219512) (lf 893027) (lf 893027))) (node (node (lf 25840603766799) (lf 3539303) (lf 12752044070) (lf 25840603766799)) (node (lf 103915460059277) (lf 98962086723612) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 1026937269984641108) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454063665) (lf 82472767504396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954846693886673028) (lf 131950321729564) (lf 936856480941473860) (lf 954846693886673028)) (node (lf 1080961228892078224) (lf 963865988372480030) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8117540287063797563540) (lf 1022408384407977998) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974951) (lf 7674566188674247294990) (lf 974951) (lf 974951))) (node (node (lf 51129237020685) (lf 98964972716084) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 9371783753541599313964) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564335777) (lf 15234973722) (lf 14564335777) (lf 14564335777)) (node (lf 3178765) (lf 8117450179329202356244) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204805) (lf 3195205) (lf 96767761055776) (lf 204805)) (node (lf 3288670247) (lf 1135033558995271782) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 8855364999165921312826) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 1859774) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 3539315) (lf 972881984928546864) (lf 1187857)) (node (lf 26941189349415) (lf 113255738097692) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712335) (lf 1135032464785244260) (lf 1712335) (lf 1712335)) (node (lf 1085497268139327664) (lf 87970325725196) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1677910037) (lf 86870479028254) (lf 127558113624156) (lf 1677910037)) (node (lf 11363716797751741530132) (lf 8486340030305348829214) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108004270018969750) (lf 1022407285298987028) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 135256306548920) (lf 108861181181966) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10551960966121102983182) (lf 1135009369605242938) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1135011022429913260) (lf 1080958476085837868) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 1044959918857977888) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293461) (lf 84672461881366) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646725) (lf 3342673) (lf 990879885260718112) (lf 1646725)) (node (lf 12416589993) (lf 117658347618332) (lf 12416589993) (lf 12416589993)) (node (lf 14832771275) (lf 8486529196882861523002) (lf 14832771275) (lf 14832771275)) (node (lf 16980517101) (lf 1044959922079203408) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456909) (lf 3473791) (lf 12752191544) (lf 11879456909)) (node (lf 131403519221903) (lf 131955757547548) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 1144046255204073562) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 990895281510514700) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 954857684640038917) (lf 14563877013) (lf 14563877013)) (node (lf 9002839869819446395028) (lf 9371900839435329765406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777877) (lf 1022401787874983958) (lf 1777877) (lf 1777877)) (node (lf 1711436586065690716) (lf 693635712783958036) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1318945) (lf 116554273030151) (lf 1318945) (lf 1318945)) (node (lf 175925618933792) (lf 7822257252446690033710) (lf 175925618933792) (lf 175925618933792)) (node (lf 108203214782563297027211302) (lf 1022418281623388198) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490077) (lf 12617695254) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 101165404979226) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 138552827486332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027628456416746422278) (lf 1135002771931217966) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608659625) (lf 1044959919931719728) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624369291) (lf 3318163) (lf 8117360117232259432486) (lf 13624369291)) (node (lf 1417261) (lf 954858784151683100) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1026933971449757774) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 7674485122781442850828) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 14361526277) (lf 108864402604102) (lf 7748434236364146507923)) (node (lf 97318524526761) (lf 7822194193255813709854) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726248130400518164) (lf 1022425976460066828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007269) (lf 6789077437138304417806) (lf 2007269) (lf 2007269))) (node (node (lf 102265185853578) (lf 1035923580733145134) (lf 102265185853578) (lf 102265185853578)) (node (lf 101716906541208) (lf 963865989312004140) (lf 101716906541208) (lf 101716906541208)) (node (lf 2072797) (lf 1022418280818081818) (lf 2072797) (lf 2072797)) (node (lf 3195139) (lf 7231916391796985692180) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3440955) (lf 120956614574106) (lf 1220741)) (node (lf 6912598055) (lf 1035953267547095140) (lf 6912598055) (lf 6912598055)) (node (lf 4899528773) (lf 1080981570393604148) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 124808529936464) (lf 909387) (lf 909387))) (node (node (lf 81605370723237347941498886) (lf 3391851) (lf 8117504232420335550502) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 1144013269854748700) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781587041621250719886) (lf 1144030862041104468) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488242360368) (lf 846761401736445964) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237015) (lf 139646903238684) (lf 114362497499206) (lf 1237015)) (node (lf 483379) (lf 7600869293167915466782) (lf 483379) (lf 483379)) (node (lf 9003002018649834291348) (lf 124807321600014) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783975) (lf 91268994875406) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164982626875768844) (lf 1080962875541815348) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9224227824150620029082) (lf 9371873825534146887724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14765654176) (lf 1022413883174158368) (lf 14765654176) (lf 14765654176)) (node (lf 3293453) (lf 108861583835156) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598033) (lf 3342661) (lf 101165807632416) (lf 598033)) (node (lf 3825541157) (lf 1135039055815114757) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 8855392020763685584954) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 15235317828) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 3219847) (lf 107763951239216) (lf 5435957263)) (node (lf 11142328842871013457958) (lf 1135020364117164060) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16174948559) (lf 1144040763551629414) (lf 16174948559) (lf 16174948559)) (node (lf 958515) (lf 6494001588452941152268) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 1080950781048127518) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740197) (lf 7822347315643144585246) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549287205720621080) (lf 124807187431444) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2056315) (lf 9530228750) (lf 2056315) (lf 2056315))) (node (node (lf 88521357582479) (lf 113258623877198) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866527) (lf 9298185928430976794668) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 1022408385884373028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 720658410059857942) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384601) (lf 3211609) (lf 6789149506826970382372) (lf 1384601)) (node (lf 1400875) (lf 1080950779503951900) (lf 1400875) (lf 1400875)) (node (lf 14832722061) (lf 9298194943326812946490) (lf 14832722061) (lf 14832722061)) (node (lf 1941733) (lf 124809066037336) (lf 1941733) (lf 1941733))) (node (node (lf 14027202705) (lf 86870344319004) (lf 12348801080) (lf 14027202705)) (node (lf 7010555477762724118670) (lf 126450683035676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 9372081021903331885156) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 104463000649740) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1026915281966759980) (lf 1269787) (lf 1269787)) (node (lf 3825524759) (lf 1144031963700510750) (lf 3825524759) (lf 3825524759)) (node (lf 1777817) (lf 1022413882503069718) (lf 1777817) (lf 1777817)) (node (lf 1139548161054703836) (lf 6493974571253223391252) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214830105) (lf 1035944469373550597) (lf 2214830105) (lf 2214830105)) (node (lf 14161584323) (lf 8855274920576303972398) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1022425978204897318) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211553) (lf 990874387702579222) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p34784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135496ac88125a7236443852d180ca1ec446188830ac94b3e32f8496a59b197c965c043007a125a404c6f90caa1bc435a86cf0d9a1d4c13b80ff08c205f474b92cb053e0afc15c8d2d1be600d413092cd0c3222e446f880904460d3c1cf52cd888a112c7378e6100a6010c04252cb8eda0f52964c04d06114b1e3e3880b91b2202a527ca4d149e021295ec7010caa1db43788629257a1b3c2f382b907a14b168b083f0a58705f40424c7b99d61db463d8b09030a36e43b6819d1cb2079c66b819f8e061be4961419d833e00940ce52c38ada154a960c5a319354afe15f83d4a57b1c0437c87230c521d541b385e6a35345a438991a8a5770ea4959858c8a7f097410e45378a6e1bd429f52b988060ff429a52b78ce61dda95ac34b0692493292dc76b0d5e496a959c84510aa2242904c76924114ac642a8844a55f20dc956c8cd11694846323921110814aae18682e0a55310c430152a791de20ec952c7630f1a1b941d2520da33223828d3c767241945963b3818722ca0e9c32291a6a45319b491452a38e661a4c3c552a181e2033a91ed1ab24794a7e30686baa53b23c4424529b89b212fa94cc30d07e94a5e2368492a52b117c04252938ffa1f9e46e87e6a3fb47f4032527d8ace49f2948c6790d994a3e3d4878aa51b1a94369528b9182191a944c6a10f29483e3a087948f471e8c47147a98b2a1d9447788f30f521e8c4708889241e18e43bb52878e224a163d488e10ee54a0e14b8664a503032c260527f8832124a93ec4fb0aa549ee37b870b0a7149e63b6829707ba1abc1de86ff0f3949de4788886a47b1d942c485870c7e48f23c8c6990f2149d6350879aa4e7238c472884aa4e31cd43c751ab8ec223bc47987a90f46238444491aaa4df04540a9526d89fa13fc018526b8eda0f7c3ce4557a406207a199c27906590cbe199807b065d15462ab86fd0aa149a634d92678ec61cd43c6526588ea11cc0185263a43e497a930c4310e86182426284bb05f603cc066525f8ec61ccc349878c8bef171c2fb525d88da48ba3bdc7130ef5496e1ee8796a4b309bc13485e6a4af172c2e7824a917b1ea445e8646911f191c47088f111791e963d2888ea4ab1654929c5a30ec649443b888e10f52221c477918ca4a3168c23586990ec61b6436e878b232e1612927c8e511114936238846f0061465e8cb8888a49700b40cd5249813e101408e8030a48f0f2c34282caa48b0bb419a5243862e1aea920c60d0be948fe90c88f4a47b1b8c3c5523b8b9a173c01847858b3e1a0c3c252398d7648de47188e5118d48d61ca838902b20fda919d15f118948c640f88f1118948be34391e2a45b1a34915c7630f1948a618b86bca44f41ac7da81b11e014896065829707b60c12911c297060948862e4868123c5487e90188eea43b17d490dc8232433236c4595217850e0b7a90ac281061e0b7a45fc8bf0c8d484e07b8334a4232334460520f8eca16542c286dd0ee9483619f83a4a4170a1c8b6478b8ec61e2a904c59d0e4e1dfa903c28706220b7a902c887240723c44704825919a2092900c2490d5609328ffc05104921aac8dc51fd91861ec22fdc3fd08690bc602885fb05e2092a1bdc04104d2083411b437186e21bdc1bd51fb80a209ac1768248816700f415f80b2a3f31f440c8c8df0ffd063e0c88009031d47de08981110e1947d61a183bca3e71a940598679012a0a6433251f1807e1c84391813ca3df00fc0ba8084a3ab17fc22c91d48c03172c3008664a3db083411a51eb8e460dd28f4c053080211b421951e784d609a416551e588a6115424951e38eda0a4433251e18d5211b433251d1851a47428efc00d0002145c20651d580a247528eec05104da02128edc10f026947661f186af07cd475e087817502694756126802f086d474e0bc8208a3a31aac18151cf80a61164042507da0fa1adc83a51cd857e0cda8e5c76d07cd472616291bca38f0e7c8e2c72306f1470e8de91c18d0e0b2a8dfc0f5041146f601e80b2a377237c40451b580a246d28dcc26900a2083412651b785da46ca8dac24d003202128d9c05104d6093a8d8c00d000a0004032841f0f56218646e8860a35f139404251ad8ec220ec42187a90f4a238444791ab8b0e162436e91a98c721de28d3c6eb0b1546963b4867d0e4a1e028d1c7630e6a1e4a8d0c4630109467e8cf877911c21ea441d88d1074a190c376519f8c6e18ec37683a511aa236c41f519d821a04ea8cdc6b109894666478883a875b1d8c19f8735075a46043c651978f4623ca215c42b006145e62e287190ce245e28cac38f07e5464e1a18378a32307bc17981eca31f17242f2518d8ec61a64235878b0dc61612429c8fb07ea1e9e3d38852a31711743a951898eee18ec1d25187846246162e484190bd9460e38a86730ee545f63b1917d0f5223848bb883d0f4623cc3c787910db218d43b95177874e1b7c8bb518191e645fe472883ca2fb1d8c41d88ef074e1b943c7517b867a0e928bcc21b0bbd45de1d4863b0ee545d63b1888711121ea43d188e111e61dc431a878aa2e71f0c46e886ca2e31d8c34d82810f1a45be32388f3117f239445f516d867e0eaa8b5c349049945a63b284f50b2216128b3c3fd08a61c7c390841aa2cb1d940c383a8a2c70c3434d83f10f1a4586424915f91e223ba8aec7270f0d456e03c807f066d) (ReplayFast.packedGroup 6 0x1ebc1c3841d027e154450f4fa98e6e262410d89c30ce200fc32389d70ece0cfc973883b107e23c446d88a511aa23043c98a089183171438b85d70dda13cc28785090e1a0d747d44793807e0104021853b0e160f541bc464780e20054033829707b60c0c33284b1019d12a66ee862114aa010c4f28a49107a22cc4c4821b13861c8c39b86710d4a182c2e2803f0082134c36592cf06ee1bfc1a189d70ece0a0c9738841108a233442a88b5118223ec977879714ce1a4c3c987af0c8e107423484a9097627b2977c8b313121a94908928907cd4b3e3a885c0a4230ba41ed83e10cca275c53384690ece0a0c9738693242122ce01e804106460a3416648198e321714338830d0502176415288a911b6206241ecddd0c4229544d286970c16010c4f28a490b8a1cdc11f85f5116222cc45a88e511b6233441e8823106e4b944e192ef259e262473dc30d1cf54bbe4d28071007a010403a830b065a0b7c13f828705a20f1c4eb52e586760e3c1c252e38cb21b4a96bc8251081487634b8737047e487417152d391e2207a967c03d00820b3413f8291234e275a880ce5f0baa3a52853c2eb05e60f12056c06525f602b2848c6a10f2d37766ee804313ca4244524507f8082010c83f90a90baa429a87cc69f0c09424639189c300e601040218075071e0e7c88090910baa43e2966c739251142ee8cc8848a10b1a8c26f86cc9d0b17140208043210a17d42ea90ba9cf70a0416f4e618e7a15b43a94ddd9bba39843a94e6f89d21b32730c56d143d377639e8a1e93cb172438f86290bc9134e26984e9259926562b4854e9013233445548058aee14ea3d8c76b0eda0bcc1f447af8d2617ca3b8c8d90f5e01923afc8770406211c40244d3932a1bc496789e50c6219543b886d310124b4c3d8860b0ebe1c1435a84d30ea2377404281771cc2195436992ef06464b8a4fec06513fa0872730c7110cde17141bb82170bb21dcc71cc8a911b6239a6eec32b0eda0f5472544d39cf61bc437c8db91bba03a4742844d02ce134c438888191b222042b149958de21be496789e50c6219543b886d30f6236e431086b51cf6377407489951d0a059c73d8e851be7113496b85629aa305bc04249959cf626542b9808501e235442538e92932b127c21c899501e235d2125c2ed049536e674b8a570ead365643e87db91ba1f6a6bac57f0109295e0bc8a568f63195432f804d00a612fc97c8751132a1ec2469c8e511a61bb24cace7b1cde12946a847b18e06013c02986f90aaa27723b8c80925a62794318860b259e1b2c71c84f10f62265437c86f10eae1c4433785c50ebe1c0c8f7853b0a7210242c785d71152236c47387708f631be43788e390eae1b2c31086310ba238947428995010a47bc0aa839d02f205bc6ba8ddd1b2a00dc073804725c636e4126837b005e37cc20d825d1cc2112428a80650f62230c44192fe9b73011c71280e70ed6198432a876d06060c041f381c103d236e40d292f71c13080c97287de932b389438186f90cc21954027804d00a2014c6a88e090606155416c8994a6034bfc095887f0fa3237c3e852ff8892159297ec065014e4bee96e87ac9c731b2c3a892fd01fa38e497d8e248f97209c44f87caa5fb1d4436586311c72389497c808502f64bee1f68ddca5f301440278e391b2a0dfc70452f7820a050a969c65525a631ea8e5c76b23951ee60b8814a832306443dc52f58afe13c404252f3870e23d4978c8db10694bbe3b683d11c954bb646d88d50dd94bae46c8880a5d31ff43e1c8dd0f854b9646c8800a5834b0466752d393ca4b3c37c86f10d964b4c3ab92e502f21702973c283234d4b9631886f90e064b8c1938085239e013c2aa8a22a5c71dac3b683e51cb14b869568840a5a71dac969856d19c94b4e4f286cb0c624b3c32f86550afe15b49698e92a5bf21bc96ec8df0f714b4e66785a31446326c04280f109813a5e0bd8a5781f602124f2c809259e1c0437c86550de21b3c366875513ca09dc07f92dd1d2e02148ee80530c0a4b4c52b4e978082010c74b8df30baa398296ec30b0df21c4433786f10eaa0e343af83f124e61dca969ce971c1217c473752cf8df21954378862f0d9a4af62308752942703f404248099012392a4f2c6f90de21d4c0be875490131be437888090eae284c4f2817b1bb9279650986f10df220243aa862f0c621d5c95e8ddd0b6e197c32a86d31cf64b3407d8085239e013473784bf1aa212944f24a138de21be440487550c5e18c43ab92bd0caa4b3c96984e90da615b496692dd1426021296ece7b0cbe19540788d511d26130425392bf193d4b6e32f8498a5b31ee446f87dca5a71bc437c88090afe1d5a967c6f90de220243ab857f0de21be44048755257a1dac3b68e390c5e18c452783ed1c4a396419383e4a57f168c64a4d2d80ca087c4fed1bb0f59202640486210c5e4af43b689fd1a5a389436592cd257e0f4419182b91be609548d98e08a57f0e741b38df304aa38248ee8327236534b612b825d1c1237cc1b3837a93fb19544fe8c7b89d21b4a4fec76d257e4af440486cb259a1d447428e7b089a0c2c317827b071a31ec3af865f0d6a34b401a80e5259e12642c789fd0a0e1c4c20d877507fa238c73788e50096212c1fc816700ca135496987ae93fb4b646ee80fb02f202142cd89fca5b311340b3856525af)) (q (ReplayFast.packedGroup 6 0x66c14b8343078a05fc49f87110cde0104391803f06ee1d84039807100ce006c03a8077147216543bc88e111e2221c94285cb236a0c2406584351be2010c38391010ea2153c51352858cca1c3423484f30b15498e855893f07b6258c1d9900712d1484639c925a9037233440d4f97903e01cc1a78075073e22cc1ec8f96a1231a94310860505da37727cbc03f00823b7e84a8faf06a643ca72bc5770a6d22d601e8043116922de3108982916b13a424e481f89a622dc40f8e570df64a241f2483988d645a240fc8b70df6172c254804313ca00fc01e84d3107222d440f909107be3e5c76f898d128e42ac1d9890503f241fe6aa8d11209706ac6cb4edf8b9622d440f83df1dbd3e5e039807104113b7e033807524ae172c0388edf1c0e08fc4de895d078e0cb44c1892f061a07e46df4edf8b9637e4855823f1379207e76f81f7103d20e645b85cb0952010c4f284d320fe1bec2e5804313ca4a2441c48b78952010c4f284d3116e3e5c908878900ce006403a824907ca3ea485b904b0d361d8439a823f0f1a28fc477866f250d48467cb804313ca019c00c807504923ea445ac06700ea006412488b52097266c4cf8e858cde1c443cb48b58ec200fc02088b5137a1c8c1a190ab0e6a0ddc1e3838d22c6260a45ac69b007e0104399925f11de23dc47888cd109222d4742872306860ddc1c6904b216707dc1f94e85937208fc74250ab807e0104840c7232325412e92f88f7119a22d4399869b007e00f411f8f991dc63a1482781b112553e5e7cb806700ea00641248fa900862794966806700ea006412480410086269c5268a5b07ca27642e286970e6e08fc8599081050e17548d392e10be93e5e0338075003209247d48f9703ee4b3440fc03f0082269c4e28a5b0e460d0c34b823f06f20ddc1e3838d13160a0418682df07de4a7440f4f9780ce01d400c82491f523b7c39c9091007e01041ef8f97131a251c391834306f20ecc80389049f2f019c1ef86a100ea00641248fa900862794038803f00823e5c391834306f20f1c19686cf0c1642ac11f904b125625640fc904ea15725744c1892f061a07e482b504b8e2219bc2e287610d2e1cdc11f85f5250a22ba7cbc9bd047e413c1ef894b03f2242a7bfd00b1efe06ac7664edf80ce01d400c824900e200fc01e8041134e271452d8723068608fc1bc83c7065a262c49f830d1dbe3e5c0d8904a916f12a402189e500ce006403a82491f5222dc83fd07f03ee1c5485587610d361cd41c7878d22c345841f9507f80e60d3c03a839f00ce01d400c82490e2a41fc855c99b133e19bc3cb507f807e00f41c7905f1f4a3bcc85581b1242122de0338075003209247d4804313ca134c966883980e60d3c03a839f00ce006412489a7149a296c19d838f0b8a1a5c39b823f20fe0e1430588390bea215445b5211847e24ba901c287234d1dd63b08774a2f708fc9725093850e45ea803c1f9007e00f47644fa98c421cec87c4f7b85621992764cf8b1dae06ac8094ebf8d46137c3694ddd8c421a7c36748d58ee6480c95348c1a25a175488e486b919a21aa455c8ab1d9e06ac80648ab834a06c475f483fa50a20ea41ec8ed0f4e0fc23cbc76124c61dca2a0c515260114262a0870c895312a432987070e121bcc6ee862114aa182c02189e5149201cc038803f008201d403b84d3107a22cc4c491b50e6e22ac4e183770ea214ec504850913ae230449d8ec90f2d142638b86710b8a1d9c973833f107620fc47888db114a23542eb86ed0a1e14246b448c18df61c1c039801700ce0f6c0a58553143d22ae10d88aa9033086c40c4797807e00f46b08d1d0362371a254c04313ca292441e88b30d4a12a46ee862100e601c4020807500ee134c3cb8f7b13861c8c46091b51d920f548494f7b9312182c4554797907a22cc4c486a5095237743108a5500862794524807300e200fc020807500ee134c10d89c30e4646d44608ec913ae4b9c422885511f63dec1bb86ff0f2d3dee4c489d725ce20ec478884903ee00f41c683ef05420f5477a4ec980e200fc020829706860c241bb83c503b6474a460c83d116612a401f804112c63b2441e88b313121c8c254896313ae4b9c41f88db11aa20ec47888a5067e1d9c6ee862114aa1cdc02189e5149219c4352860b0b8a00fc26987510e8e23049778a090da616d429b496380e601c41ed82088f270d343864647a55e4b92254c0410952425c02189e514923774305883d1166262425488ab13863ea4038807500e6188403b91b50ce21a942e2803f0082134c4b186d30c8e275c973883b11e222942ec871714121e4c764c3d506e11e4e3a8879292c7010c4f28a491bba182c41e88b3131212a445589c31f5219c4352862114aa1714269921112c63b24977873907cd3b2601f803d00820d0c1bc83b3127607e47648f7b0356401a455c6710b8a1c6419d838f0bb20d54416c8ab119a20b27d4c6710b8a1c3c39185d9138622ac19d838f119a20b41aa483587b20ef2254c83d116626243528ddd0c42295402189e5149201cc038803f008201d403b84d30436270c39191b509521b4c41a83770dfe0d0c4eb92e7108a215447d92ce8f2f1e5c7d452cfa5123ea692f8a66906b262410d89c30e461cdc30585c5071a1d443a38fa906021e5c14b8a6713ae0cfc9738841107e233446d88b5106a) (q (ReplayFast.packedGroup 6 0x4ae01b812a914f1d9c8b6442180961082211c04b0845107e025841e884b012c212478f8ec61e3a2fac5c70be9205e47288168fe323943f848a391ca229a3d9c8f10f6521ce47888ae906323c441840139186004a42dc8c310b51ef646187bc8f93230c3e44867918621ca432c8c310cd216646c88588fbf23643ef47d391b21f4a42ac8d910c920be42a882e903b215440e47fb90aa1fea3fcc8550ff121ee451887a8fef228c3fb48a9919a4a2a450c8cd119520ae46d882a90f3236c43c489f91b622a2423c8471141225e423889690bf211c42f4885908e221243bc84710ed21a642388689133227c45d4827913e209a409c89f1025203644f880c8f3f237c3cf485791be215a3f4c8df0fd1203e46e88988f6b237440746ed91ae1bb23d9c8d10dd901963da80648f5b1ecc03247ab8f5a01923d0c7ab00c9004e3d080128f3f1e7c0094845908a215447d878a91131a2c2e392408753169c0c383a70dd61d8c1d486450dca19043c588f311ca22242c647918ec61e421d2c76707490e9e3b383a687571d9c1d547798ec21de23bbc7610eed16263b285888b1b1d942c645858eca16122c3c7650b0d162e3b2858a8bb317142ec45dd8b8a17722edc5c50bb5177e2e285dea50b014c94244af80a612ba90dc04d24353ec633d8fb08f73013c3dc52a1809a4a8287cc5cb21f124be26c892ea5f719e475f48b58cf222d2269c76909a549d63b59274a5131dac944520f8ed6483a178c26b05e147fe13491fea403014490040b381ee02ca8aec76922b949662e492588bf7014c2fd52478522491a912c6b1244949be027926e8f0b1da43c251f58eda47d28f6c26923d9475e01f91d6a3ab09bc8ea51db807e476a124c05104910936028824c84a30144128443780a610da21dc053087510d602984348867014c219443980a610e23ccc76b0f311e6e3b5879a8f2b1dac3ca479d8ed61e72127c051049d08d60208234a2d701448b543c58eda0f123c1c7690f0508562e78214880f1734203413b807e04ea09bc03f026d04d601f813481a3013406840d5809a0352304c5cb0c11467601f919c829b013c0a6414f809e053a0a9c04f02a50546027815081a7013406940cd809a0332067c04d019d04e601f81388297013c0a552f9807e04f22f3c5c90bcd17ae2e485ea8c0f172c30346058b961812301c5cb0c0508ce0208232846f010411b4239808208e220dc04308350ef63b683bc877f1db41df43c18eda0f021e1c76d0785460e3b091828bd317242f445ed8b9217b23c3c7690f0d1e063b487808eff1da43bf529d809a4a724f2c67513c922ce33d88b2a4af014492b51678086459a977c76b0e721e5204dc0cd0132026c3324be780ca04a43e887ac974b2f9c188831717492f9e615830d17cd4b8621b85cd08061c3214ec65d053a0a6c38692cf8a02140c01852cd8cba4b322a0c16300761502966c65b014248ea954d06521e60fb486952a78d2617d294ec0f30962486a943c28d01e603e418191b9059912be2579285880210d2931c6f30df61d4a90dc09b019d46d602680510605462e38f85c90bce1d541398962a23f1c7c3148752a2030eec33250918ce2086c15250678e7a1a8c2e5862125512016402900780a615427dec5cf0cba08dc1664fb18656138a7d4d0ff07da41ea7cbc73319b93e167a782d9216d179638f918b0bc93cb680e81a71dd53c5639e85530dea1d5a77ec73d0e4215a43ab4c278d361a4c61348058e7a15442a9840308691d7639088048eb71d6c377875c9da33bf47d881b120cd289e2818a269aeb15f46ba4ec3834a06c47614ea182e205bc3ab4a278ae615524b1c7530eaa05f41cf495d8afe1702497c6a308da1302477ced11f0a06dc83348e39f823c542528fbc91ab3d3489184a5223d23067968f1503563a8245bc01d003e066a2bcc7210af21d4a271c6a309c61b4a26ec6a30c5e13743664887a2be229241fc5c70d2e1cdc11f85f490771d8446a4835807e010c72b481f8dea150c3ab478da4360b7a3b9c7110cde18063b087728953172c7d44067903e22cc35284a90ec2010c4f284d300ce20d441d89cd12fe0a0c39a91a7108a215447d925f0f1a28fc34c85cb0c421cec3028ddd13c61b3430182e7095e180241dc4a9106a207c45980670cde1c4444387610cde1c443b988e111e220ec02080430f2e425c41f86211181221e45987610ee62384478883b0f2e20fc2e5873b212120fe4c192e7139d20d6254881f1166019c26992cd0ec2010c4f289d9149a262c3378711107e4b9a033cf97103e22cc254804313ca00fc02084d32422019c41a872306860ddc1c68887116e1d8401f803d008225fc49590971f6a3c0415081b707e249cc95b48b791661d84388866f0ee6238c472884b007a010402190971e021e5c1f888c1054222da443c04106861c8c01f8377071a42ac02189e507b6258c1d9888712b2401c49548878ec219bc38887730f2e238c472884b07e60fc41858ddd12ba07e4497483589a612a440f8f972422019c02189e5137219bc38888350e761e5c4de48358952134c40f8f972422019c14b8761008627944dc87110cde1dcc47088f111de22cc443883500e601d437b839f0eaa497c31089bc910f497c4de85cb2121019e352804313ca2714526926300ce1cf45134067852e0d0c1e28017002a) (ReplayFast.packedGroup 6 0x1d9ca3988a9108223dc95254738dc21ba4a38d22b28df46041d2442ba59e51442a78149085551b61388236a8d709cc11a546986760e3c1aa546783920564a2c81090f8e1f7c0a1529580864a52a32c3e501960f9aa31c5050e195186397926d0a75517e31a922aa8bb38e42eb545b8dca0e92829c0dd01b6414aa2cc08d01793e3e07480df1e61134601b803b00723e3a265c4cb00be1342a2bc513025518663d688990c31515633987130c01514e42387e4a8a34b3c2a9536f8e2a4dbaa27c73324be48fc3d7544d823e00c2a25c28705c147ce22991f2a893082c10e5447857608d2a22c2f301e20cb2a21c34327170f0c9c583bea87f0a44a1f940ca88305dc97c543f8dee0f0aa1ed21f0eed50ee1a583c2a873487c3ba543791c2457c45d543582da0542a19c0ef01a550c63e887dca85f1aa4332542d8122066aa15c097033550a634d878aa84f20ac1ab54258e520f241a187810ca20f0aa11c82b28431c6c1c7833b283f049c1ab541d86764ef2a0dc3c50696054aa0cc38d07e5505e1e38c4ea65f1c4c99754158f7a1f52a09c0790669504608e85050052066aa07c71d0ea5503634283cb0f01502e38e8780a813039426a92df0155501e08a814ca80b0e3c19d8386a80723e447591a30f1e18d436c8778a803061c76153ff8cb20f128d5c183235622ea9fec72f0e194fee35487430862180a9fcc12716294fde10d87190bb14fd632283aaa7e71a6c8d153f18e261dd29f7c7290f014fb638e8756a7d70a3416753e9851a0c129f3c28d0cc94f9610d8354a7c719bc3398bdca7c313d42c353df8e724f762bb8752a7b708c41bc53d986860a748fa53d7876a1c329e9d3d320d54f568359013076641929e9c3b320254cce3969332a7a31de490f878e90eb209c43a53cf89ae4dee23686a926f5496638f9258a68f1c5499745799dfa15a42bc9346a79b1ce43cc53cb811e00c2513c0b9144d309634d8c24a7931c543bc53c786761c549de53c58ce60a929e1c16b02954f0611885e6a77f08fc16f52af8e6e08fc41f92af07094ef62e3873725d94eee0c191ab0f1d15e603b8578a42b1a7490a53b98c1618128c3c72b230d4ede38a8774a76b02e434e82e0a7671ecc47053b18ee21f1a9d7c23f216d4eb633182cea7570cfc1d353a9a35a0e9a9d3c17102a11fee3fd8890a74b20bc37653a384da093a9d0c30d07e14e7e27d85388827104c29a539d86860dd29cdc3b303394e662d48790858f0b1c332539782da052a9cac23127271a042f653918d6219929c7c3b307cd4e361a1870ca7170a5c1f5531da63a23ca9c4c66f0e221de29c3c09901a94e1614891f4a707024c8de5381844a0b2a9bfc4f522e94df60bc8084a4b31cec92c537b886212ea987c61d261d4de639f86a70f294dde3398600a6d71c6c97651758e26164485391750b0a23cc9b5537590aa21c29b5c63f0f150d36013834ca4b3187430186070c921aac92c936b04914dce90f8600a6e31aac301536f824e14743bc936d90f623aa9b5c20d0bcd4da61fe8432a6cf18049b2d20d074d4d8e2be86250ea54d8627d8534a6bf070c7fd535da3ee0d8409a535b8a2a3f2a9acc40d10be01929abc67d0e4a1dfa9a8c45708b21d4a2f2c62b0bc915e639e857d0106020403e84fb0af2473c22f855526a21d729aac29706114d4e04b80cca6a304340a5534f8b3616e29a6c115269705bc0a5534989c217029a3c73d100a05bc0a59345a56e4d0e0168434a68309ec319533f84ee0e7a99ec17502694cee14b83bca673025c06a530f8cfe4c3a99bd1f702693ea67d490eaa66b135c2cf85bea66708c41b953318b36170a997c6730ef1429e92787a3214d4cb63ed87a0a50f1cf403f85730eb64a1c3ab532b8b36106427d85670e5614d293fc4d708da19fc2cd927ea33f1c9433e919ea65319fc93f53278d061dfa992c097019d4c8e2d9875aa643135c23684baa63f1abc977531d8f461de298dc5770eb54c6631c8778a62f23ac3bc53158d5e483a989c6af0f354c4633f872b261f10648c7530da40a1de2985c0f301a512b623584ad22d14c263418780a60f1ab4907486b8d0616843bf44ad911a21ac25653058b42106a981c71d0ea94c0613c8632a5ff13d497bc46b0b094bd621a802d02954aee08a814aa56f15442a7850302954a9e38e919ea51715b43ab52878e3e18ca938c287075549863568794a4831ab4977521d81e2034a90ac281115112f632b84bca3e70ff421b51cd8e3a46a6341919f8b3e1dfa8c6c6a924c102b601a80aca3131d9c95d51778ec2467a8b6c7612311026e026809aa2c70c849434fbd8b923ef2277c4ef25e9429e3b091a8a12700f48f94ec38ec245da52bc76322c517962e485e4944f171c90e48f18b464632472c5c7254d237e0a28a26903f1bf440f48dd83663b0a46dc76d214d23663b3909291af011c97b47af8b8e1eba125c0510495234613b8a568a7f00e429f48cd8ec24ada465c16f073d230e348921491771d8c938413d807a04f2457c0f72399175e2e285d6825300dc09445f38b8e17ca10fc039043d088601c8220843b00e410e440f8076103a206c03b081902ae01a80aa814f00d405340a9806a02a20a1c047028504b601b812c8177011405d40bf808a02fa05ec045017909060248240825f00dc097441180761042111c0390445)))) (q (q (ReplayFast.packedGroup 6 0x1bcc37d8756ab3b194c32d84c70976363c6c484a3192635dc2c08d8cab3705cc97c4d9582ba050c6ca855eab33043c09d55978df61bcc3aa555782d6555a0c8c1910405565637991a8aad717242e7956aab27466441455919b3e36641a98d52ab1f12d421a558d82b2050aac5c04b008e3622ac4c51703662acaac3c6fb0e0e154aac2c0c30981560e322858aab0317242e78275046d55fe72f85151d05149e2e485cd0a4e106aabec5c90b964d049808e36921b22643d646478e6e20fc11f86469217242c4868084920f24144838084aacf00fcab34def9bde35c41a98e34aaf705d497c55798b92172c5758ae90c1a2b9aabbc8f32aeb45fc1d355738b92172c037806d0c6555c6ab28758aadf38d41f68e1e9c33374471783ed1c3136d674481a91b6955b631786cca57b1bec379846325794d4637d86f326a11ed63da87a0aad709cc11b4e379bb638dc1f68e22aad309ec1cf4db59b6a3a240d981b51ae234a4ab3c10f012248eaab2c5c90b96558e040807f0c65558603d80fb01ea3ef2aafc5292881557644892b1074d42ee97390bb07e94f0639693c0aab71134251841f26eb4dd426655598c921944182548f82e2523aaabc10d026955563ec88850abd554e1fe841a8a9b216c441454b8a96153438655518ffe1f44094554f84da0932aa6c10d02d6053a435c72710d5552e07b91bcaa930d2414d83bcaa8f05cc09a518f8bda09d48c755458cfe10542f655438d0e0b42aa0c17723b554ee07b80ff092d54e633c84ed01ea1262364c0ef26a51b1636486c50cc95486027804d03e915e62bc8aa095571ce494445798af22aa45558a9d2a822ab43b68aa309be1a8c482867908da24bc97d9085097609e407891cf2a0e29bc04d85a71d212aae2bc8aa91556163ca908a9f0ace13a42dc517589ea168c8ba4aabaa822ab48e68aab2a76238493b915f2a7155062bc9505155154462548ddd2a7a09aca88553f8f461dcaa06c71d281954f634f86210d9954eea788774aa7323c455155378a76123429c47ed8f921fb29fec3c927dd1b5e27d93fc8dab1b5c32486d4aa6b19e48424e6f8cf239baa97c16d029948163bc920525ed49ae356926aaa2f4ddc91b92428af32a84a978aad0e822a8ca78953307be29bc93093790af22a7454f85a5239a545c97f8aab262f1e943359316aa671d043cc485f84c2217aa98c16f02a154be8e68aab0cd653c4300952d8d1a54ae470915f24cd54a68af925eaa4f10c43a1854eaa4b1de4a91d4e711c15486a8b8aa2aa3f4dcc3c5515d8f4618022d0c5a122b947862e591e0a6b744ec9ad9152aa3b4ac447d922aa30b1cac8c2551b8c1a1a2c921551984e20cb2a8bc5912a2b47345555513865e0c5c869551181fe0cb2a87d22b0c820e92a86c82b28d1542e18b82a4a48719b492155098c361a7c3665507840a15bc2e055058d42483a9a4c20726914e96a34833b274953c638794f1154a1c448d48aaaaa0714d429b86fd06d21d5aa78c70f120a241c33f950315561c4c38a8a9f153215dc2cd84190a6a17b429b84ff045253c2a81c70f235151d63469474aa0318743ac54ffa1760fc2a7ec31707e153ee305830b0d7553e620c89e4a9ef182c988529789ae4a5a8c3c687230d26663b98998a9eb09d431954e18c1648ac18b94e111ed53ce0fc88532455266633594ed0b1e165c2ca86010e1e1c545f78c1b1332302aa77c34329dd266620c867f0bda010411489990aee14d429b84ff29e304cc92694e4a9df464c1b98175026d53b63358776a9d708c434082caa9d3228c4634887910e175aa73d15f2455233e40e88cea9cb19fc249849b231e03e4316862b0109538e30685d6a9c3228435d53c18d024f029ecc76d27b1537e0f087b8a9bb18c40338084a9b7045c08c948b8e96522a0a2c02b004a0514a28421d86a60872a17c437086647a4a1754d9829e535e08c81170e19535604780ed237a51dc06694d388da1ac49f34869801e002425280bd083e21a43e654d18d560c02a67c0ef03b60822a66c5152997041409654c98c92195c24b449d893a193c24a475f81d21d7c26654c786920a6c1e154c582e604da406c80d10b9530e2f88240800b001405444b98bf212e421a54c18056009c0d054bf82f203bc94a54bd836204aaa5dc5b10da534b639685ec898721a43f244bd897a130a413c7ad104e0c7242fc0490072082c69682410f6a201c3d08615043d1f06206885f0f8152e62318461010602041cf87230ea5504e03f9412a96f0cd413b82790eb552d622c8438a9671abc1f0879aa963192432b8498a7cf1a1c9f354af8d6e4562696c0390c22183469654ad822a1ee2a55d441026e1c8c8fb54a9a32a49cca53c66b294b1c5430054a38c9e198c16554a18d0a1ca43c3549f88f2122c332549d84be00e4023815b23f914ae290852b0e19526e25a80d08237046c04883b5034152662f1841aa92f046c3865495820a04aaa49c12b2862235a134c26904911f5e29681368f7f018402f8063043a20343eb87bf292304a400480a6a91f151c0a7548d8e3e179aa45c7450e1952260878136a90f15b40a75415a82a04aaa42c7c91139520e40687d6a903022405e80a925ba1f12a3fc1292862050aa3ec529026d1fae084818d02861f7c3f5547b831a51e63f387b6a8ef023c07680cea54b457c8cc92a4a8eb) (ReplayFast.packedGroup 6 0x954a2455618c96558225cc4590971537e08b94deaa1319d4a84543f879650fa997c597265d511e1389446a0a7037c8294f8f81d63e3a987c71f261d4f8e33593e291cb1ccc47248df8e7a237a46bc15711ad1ebe39987ae849709ac125520b8ece482a09ec173027922be13b88ae953715e454d56b781da5adaaf1c08f2bc55b4e0b99488813303c404c555388a6554aad8c0ed2b61149e22e8526a72b1cb49ca536988a64da2257c455095d134e32684d2a3ff08348ff45fb88a617ea8f6c04123d95476a8e91a69e8f07240e58f46ada30c4441e94a6a63b4c749335687868e5a1ab67d37324cd5b3618895daaaab058caaa53eb86464faab65c1f907e55b261e693eead8f18a49e056c58b461622b61c1852a3a229ab60d2b307555afe31a863b28e14b0e13b92c2ad7b09c415d8336ad7715240a756b991a620cc1c2436d82ea4be41b696048ac3594420d455d8aba01842b056af8e5617aa406c44b0baa46f414f8411101a5abab5bc08f28ee1ac406656b583ca5ad43589352ad6b079499256b3808e05743b856b1810601f419686a5066d5abe12d85d50416087ab56c6a306695aae2ff8434ad531a8c36896a78c9e1302b52c56d0aa15a8e35884bead43178c11b5457820e058c0d69456ad3f129c266569d84ce5a6e0b48770ad3304dc97c80252c1208ac8de569782d21592003c03b10b21dc4003840cad2b03dc8a45693a2e61332b48c353025d5a3e17c8664ad1b05dc09b568b8c921964165568981e603428d0c279234117e604f809d0cc912ce2fc84b308695a1e1a28030ad0b00bc11a4269841a09a2b41c6a308da19e43324a1382da284a2a6c54d08194e363b6938c8f3b1abc1f0879cad0319e4236892f05d659fe078809aacfb0c5c9bb967ba46e1af2b3cc3110d7559de37a86fd0ead207e2a8873d103e153ab3ac5cd0b961c1c37d854f2ce7115421a567196fe32742d28cd0acdf1dac35787950df61992904c17304110c1e33b920885ff0c1c32c82feacdb1a441704c078d5a1abc3538c06acd71c743c156698ca21e1ab33c8f322fe4eaab2ed65d0925125624a84990cfe554ab32c8e91012177ab31c5cd0b92106aa71c66929c559860779324acbf03d48a4c0912379450633c82790d964a5424940a1815e0a4c05043ad850e0eb27adcf5b229212948a0565d8d0e46f424e50878436421ab2dc18d0fce1f3ab2cc44707f6128c20f549582ae5252b06d60309465832b2bc4bd23e647a435484c0921b243430b5497886657ec21b411d823a525ab2ac1b72ca70224b2951858cfe4612b29c0d90151594633f85e68023004410f564f87f65892b26c5810b55592e03f807b0411592601d844723f9591e06d962283230644054564588ae0212b21c08d2be9590622a84b5086558fe8fe88830ac5180e39d8602ac7b0704104563b82861f94442856285a747f4401820285930b2432882d2a8c3009400f801700565182b1cc7470e1958de2618422ac6b05ecaf0563383b653522a6c54d0abd58c62ff824caaa35544101562f8356589ab16c45f083558ae22c843686f71c8c1bd548581ea46f22d7c0df094e160405e94850b5d58a607280a8ac4f022c054560d90e221bc42a92dd2c1a5896220841eac4705640e18e099c12050ab10c27b0109587e06c84a72901501e0ec9406ac3b022406c80bcac37115c2195619822a053ab0bc1e52bcd5856a3b83db2b61584e13a91ce92d71334438886d10b21f0c206800d017925a64b5896901095846356879aac1f111c266560d801a02a2b05c10f28f9582600b801f0109581e00a801d010958168fb8136ac07110425184ccac03002405455ff826a47c48fb55fd8e7a1cec21b435f86be08da09cc13906c20db438655fb8d521812afcc369267902561b491d68127024c04a8664abef129c0e680bca933117ca4c55f5894a02f2af9c1cf05b202eaaf8c1cf28b1572601b95c8abdf00dc0b1844d2b9157b60ef94d488430fec2f88420abd707a49a947d7821e1f5aaf4c59d0e4e1e0aaf3c171280d57965398a790b462a0aaf1c0ed2379578601e80f5010912c625884b70cc9218e21f83fb083e103442b8862abbf12f423684bb29621ac4ae255dd85064a92aedc735071e4b1491554a1879a52822f0c67521090bae17582f70cc90ab6083835302510a8e151863b05590dee2f0837aabb301f403d841b005e08daaebc107035a57560b185132aab555409555d3887210ec03e95d180520342a3ec17728f9088612a820b044114ee27d85690e4214eaa49c157020a07440d69492ab9f50c4095409981320bac06851f9840647e409551a181fe4682458c03b089247f2451c8a31161519e06d9466ab9b013403483090669351606d8d44ab9714a4adf55c9a3fa1f5409555c781da571604780ccab87010401e82d09c1b389c1f68e0ca8db17242e7946cab8303ac06e8d44ab7f05ac0868136aab70fecaad55bd841627f26afcd5f034a3682adcd5b90f5556ee07080e91a4152463b887ab0f761f44a4855b98fa204ba6b1c0370076358aadbc0f105e60cd2adacd1b0362357aad9c36b2ad556c604780d09c0b56c470f82571c0956c6132825b1be956be3f08142ab5b37340d28daaab571b2c9a055a9834a041c2a055a79d0e06a46d955a589463222ad1c5b50efd56860b681e1041155860389560ab3f)) (q (ReplayFast.packedGroup 6 0x23d4a8754738c8651cabf4c1f303de025c06857e79e96073483257e58d3650e491557e38d4a4a0abf0d1152fbf442c28a8faeafbb19cc9b9537f8b4e4dfabedc4590aa15f662a985510a0210d2bebc26b0659140eb4092fa8533154c2a887030e0e140c280805305315f563b586af25055d6e3d3975aafa741e47e481b11e1946260c29188af7b44647a581d51fed5c2ebde83c48da31364b85461b8c361b4214cc2990cc95d5ebab93b4afa31364be7c46d092d5f369968142af9717e4bb557c987ba4ceab9fc3112e7d5f1e3a0879caf8b0c4434886bcaf87010c02085ecaaa30694aa857698ce64ddc18682812ed223a2be0c5c70d2a11ac454482f905e23b2bdfc6a507d55ede8cc97b6af7b0a441ec57bb830a162abdcc18127555ede32186e907495ed60c3818116095ece123970287830f141e0834307b1103e2ea840eaf6316449f057af889e0b4aa43c57f290d5c862c89720af5b1c7c8c757ab8d621302bd4c44f09995e9e28d851d089258faba2c4d72e8917ce20e860d0e6e17cabd2c3432e195e8e024804505c55e8637b86ff0eb15e7e2c8859716095e769069376af371a744545781a8b20594bc05799871e0d5abcbc1852ec95bd6b7a9716af2b466493b859122c95e4e02880530c115e4618886912416512c0e283f4af1f1644bc5578d91ce1dd2bc5c5a525fd5e265eb830d18395d9627a9764af0f16442cb8b00918708fc46152dfa5be1332a7ec1f9030606ea3dac3112eb50e269bb927329f90d061c38389068201243da8240af0b022c07081a703215546083815f2aa15e0e01b803b0a3917a633f85e8af03113c9d8577f830a4eaabbec1872e9d5dee34786baaef347dc09d4793805a00bc3c9429985320a540185777830a482a959d2b3114d5dd6b1183f2aee702440d0577188361272bb7c025026d5db60ee8208aed704740d0576990360aa2b78c185170d4ee634888251142230c921823b277153fe143831129fe0e9239fc3452de11816353873f0c095d9e27a85932ecb11ac2c556f1851e5bc2168c64f0cc60b42ba6c46d2e995a3e236968f2e995d8e020803d05915d860c0818716055d7e22e85baa7b7135c23684988e5b1cb49ed575d8d3a4bfc25382e0aeb707e41fa575980fe01e419641d783f202e42d281d69def3eac77b81b120c15d5e9278820aeab09dc1964f359e6a3f6c0ea9062a0bb06dc8304fef972e0c4459d4f479e663fd4790c1cd1e413cce0e581c91e913c7e78f905d1fb207547994f1f9e8e3fbc0e68f1eaea705d4a44575185220d0c1e383c2a70b0f1c9c2574f89ea1694235858cae9b135c260574b88fa123c33257498e6e08fcb5c57478e7a154a3d9c7b311495d162369280ae87192432b8492ae83117420d5669acd20f0ab9fc6910d755cf630e973b8e761812925c02924955ce61ed96feae6f164c67c572580ca21dc2665651842e3b4638f861d2ca13aae03e8081041123be76888ef036606d475545e78c16085c2f3571bae4a5c6c5f4490d889e2432217c053085e00c2b9ac0f922915cce1389710ae631834682572f898e1272b96c87311895cae18082ff0d624c920a6c17102995ca68ad972781f60822b92c317061a30b204fc09f01221262b91c11d03355c8627a858aae3f013c02681f2ae3b03fc19b4405880a14129fcd3f9189d5c6e1888ba6ae330d24b6f83c4ae2f19b4154571580521412b89c76509ea234ab88c0f1066d463e2f6918f04655c3e33c86a308da24bc25d95e32aa6125a940c6b125015c3614b83db07895c2e2368679125e578c24c57098b4e468aa35c3432e12043c8c9946b06e95c261a194ef046a01fc139813706e95c1e33d86d2ae0b0e1416f8825106d4e061479380ae071aac18094fb0c095c0630586baadff0a5c8fa478d8d2e0c443c656fd821a0532b7dc1c51e955be639a915f233248ac32091a6adef19bc38885d8adeb069c1fa56798d2259e2b79c2970686091cb78c225042946be27591aea47b169c2ca818324795bbe14882caa98f5b7ca63478d847e1e34b6c56ed98be2bac0c28cbaadd71a3418b95daadd30c341409090adcf0a1c3b9920d234d542e10d82832a155b9630088e123321cd48d3864126e55b8e2d3818723461e3c320863f0dc6462294fc311253d5b8634b860d2cf150dea1b8600adbf009c015819a903b0a0418791832122207447656dd8eb616dc36a5373a6e648aab6dd4a5241a2362b6cc60d107d537631794dca9cb1c7ca72518d8b96463298ec66b26395b3e33596ce8a9b11242a651f982be47e2b06c0e52c1904e60ba8138ab9b01b4ae655038e46540a14ec76d05394b8602992e0aa3b1cd4a8e569f889a5a7ab4ec4512d3959f6335967cacf319acb3c56478212591ab11c1092c4516be04685aeabe70234af9486981be21a20a2c07302894f0e08693c2a8e718f4a39528781024a1a7dec64b1f795b5e3469266adab1144b4b569182c25a42509c04f14250ab60b082acac87037cb2155f581be57d2afbc0df2bed10862258420ad7b05740a154bd82be52f2a40c0d9290152fe13d94bea99b0574a6654c384b6530a10ec25f04394d8e39d9362a14f164485356bb81ee5af2b55c1712d755a8622c96aa896709d4b50447188b212ca050c471014151860989460ac2b03b4b0a435f84e60d7a3ebc1770fad58c61379630a893) (q (ReplayFast.packedGroup 6 0x56163918041007e0dda26dc4db2b094636236918c86db1c8c1b9836d06f161ce18b8b18b09f11b4c2751c185220f1c8e0586d8b22165c578425580920952948c6a1252161069bb927325315a3e2e2968ea7d719ec9f546158cde485a2abc6910c2a01142ab581da1be175484557d781e20bbcbeb566183b65982baec16d0aa52dae5b585a7195d5d5e8cb981ead1f19c490a5621a43e468aa2dc5a5242d512e92f837ca2d316448b487a528051e3e8d1878f0c82516a9f9c2872f351e462d18790a63306049b986e526cd485e27a85912409155e14383110ee6155c170519f8c1a2324b3c4e938c1a610230ac3110d221d8433485c5050e1dcc47488e111da209445088a923321e9c90b944b2f8a5cfc90583f107ea096c06f84a10c2a51640b293b099031cd4c0e46c78d8e199263ed7572f1d31be2c8931898cb165c3ba92732d9531761ef879898ab23a4450967897fb15dc390875696af020403f8acb8c661d6a393c6290da90df6bae8c6515963174389837d16ae61b463784f50e4e3204983950518aa31f42d2919f24091c9e1be8b5718de169c5658c5d214e23cc9f98bfd27321c9cb84912b18aa1a247498e912d1d56f625d94f388ae10daa1cc73d0eb1447e204853498ff03ec19b41a3812e068a63bc68d062e53ca565cc6f0b3621ac63f837d16ae2b2c0c18595033a40fa5d9c4632c4127467af81c920051c9e1be8b570cf219fc3438c7d18ee2ecc34687112e12487c9bb4643830640f21becc6506fa31dc39e856d239a447cc39437d98de1c9c63f866f06fa32044e8864324a51c9ea1c83070e4d50e662e91cd18fe61b4337837d190227449298c6e93a350e4c3989d1155632024e8c735287231fc4e895bd245623cc3d1877329f231daa1cc9d1060e1c9c4e8c9d118dd4cd619d871b11a5274662e8c552e8a2ff41be8c8130f6274463f85910e264506a1c926893a324bc06186a309ae11b44e8859f266a08148a0587ba39a61ca1bed50506f961ce63e987318fd61e62b685c0b0ef0c441409716b0e719acc395875a43e5fbac39cc7f30e6190c637587398fa0df46409871a87a5b5ac37c427097961b62c88c6ea33f19a43358c77233e31fac1ec7410ada4984c1e437d98fa0df4baed1cd18fd0df663797c717fa1d04ade837d0c8716545654381871e5b421bec66b0eee19ac18888e911ce23844768825114249dc3d396792f8a182c1be93df18b90df63b284f50e26498462a975d1072190c25382e307e20df41c092ecab7b56f463e868d0d223204be38bfcab7b56f45fe869b2a0a3202c35c8e9119956f6be38c810d323154065892e85cf09ac10882e704911c9e2b384fb0b3a1c9c39e93571dfa16e43a9854f08aa4d0212ac2552b795ab604480baacff0afcb4a40d381e259fcb5680d2b0d305440a5873d29ad619e38e877eb0cb439c7d0851521bd618e0b991dab0c31f54096585f81ee0cdac2ec5951891616e03c8134b02b4d1c10d981511cd4e4614b9390b0b35dbcaa55857adee5fae71c938898f719e463d579daf3a4b9abf1c76d2fc55c6638997ea881f112c207505d8362417214dc29b2e315a7e06f969e8b5f074c2d755f381ba57ca434c44110d1051603581448c3719d430d57d18cf25f429fbc67127ed52fe02694bea7bf1c849ef435f841e0d7abf4d7e901e207cac2ad17f2405614e2748499093a52c4237962d1cdd450633c86cd22821b4ac28c7413091613e26c84bab09b09d41b8584b898e1262993cccf0b262be2394c729264d5cdeb9b8b16b0931e548ec8798b08f1ca48d4584589ea334233ec67d2f85610e065919ab0831a2c35c5833811a60caa3fc10528fd60fe14383a4b07b17043a0855108aa5f629b2d3650ee960ee71c8778b067073c3f554fb8d1a1ae230dc69f0c350e2e0248047071553ae9e094fb29d51cbe39785350a72105cc195839841a12cac1bc4e92a1160d632b849a8f071ca43c15473b03e168ca39583382660212c18c4090a7960be2b385b8ad931a14b6458278d62609ab71c3a923025b8ac16c28d0d4a0c8c180582b8aa61d0c2fd58298cc60c0ac11c4fb3045609e0658302b04b19dc75f58238ace549ac10c6932aed5e5e2c99796b03f1a642d1878ab0371a6cc0d581d867e5fc2285c50d0a163eea15ec28d06050abe15782bd0cc9606e34c8c08b03313a436a581789d216fa1d6c69b0759105633f924d0062105424955258dfa1e5231ec4f50c790a9e140830f054d517e351850282a7045c0a9463d8b22517c31b863d2a495b3e34696ceb02b20ac1aa58138cd61de2c08c27723dd603e1a18379021e53ba9d9c5c527664e22a13d42711cd6036141951caf67535c0a94295852a5eca9fec597263b1a3498e51f5879247d432893fcb01709bc127545f8ec2234c97688f311ce517ab87c4d92e1d60267d79599204d564eac9835aa8e31a6c1439470aaef0604abb922ab00f0c3c35d579b88d65e6ac02c659059d600e33d82ccb003239c43c851aa8bf517c3bc57ffab6207c2a87d15f2332543a98cd24f0f464c64b9057fd867a4ecca5257fb8e821c32bfcd5dd10295fde34c97dc86c70d8c38653bf85020c349df57f5808200fc1bc56fd82d65bf2bf9c5a325fd1bb63b186ecafe35afcb7257ef8d3648aabf6c68d0cd64dcabf5c5970ee951ce8cb92f68ddb51cc37692ed2562) (ReplayFast.packedGroup 6 0x9348dc826f23ce0dcc6f28e47175a312c6288c310ba65e726b1c701071e389a69fc04f00a2358a67dcd7d1b2217c46c44c2d9b3635dc1bf8d9e85b74f0c6b142d78b96173c16a825105ae0f946fd823f05b6565468242db8b96173c16a825105ae0f946fd85c9047e33ecb738c2c85af1c0432e87090b92172c16b82db078663c411f8cfb162234fcaca82bf2ea2341462687110cde0cec1c78d9f1a3206bc0d594269a7f0b6c16b87090cba0f0c72e98f1047e172c2e48cfb05aa55ac38086f32eb20cbc5f2888f189a0f241bb87010df6196c32586f30eaa1d5ca6e98c72a75223e1c7821b1bc50b6e2e585cf05aa094416d8dfb076637e216dc2d705aa1c042e5956b047e296cc7383eb172a2c4471481f906fe371c6c2816d2e4d0b5e16a87010b9663c4ab5823f14b60b5cc7383eb315e384436482d91a7d0b5e2e585c9047e33ec16a87010cba1c241e183c507d60b5c7058d9d06fe0e3c6bf8c4d03c20f1c1e48dbf17ca341458881a72ed10b5e2e585c9047e33ec38082db05ae0c345f295952ea234146268761071e367c719888f19e563c62e585cf05aa0944703488f8b06223ac77d56700d245226b1cd8306fe37e2616c37d047e300a614c5c90b9630a4616860d18451c066b187012e3a63b62bb9262b1d70204041839eae3b62e4931554faa9e372ab32c49f0bf53a0622284431d01553e6de85f11bad458e33787112cca4e2272dc5cb0b9e553a52ece5b0baa37a2380ca5d1ac6192c38086530d9e397436680ff04ee1beca5c85c924c605f48b18a4e94bb29746b1926294bb1c046b186530c96297423086cc94bb05f4b8e87011ac6194c32585cb0b9e173437986cd0d9e1e0413b80ff049a5824b0380670062591452e8e070be239b2c74d8e72e1955ae52e823f13511c06380956b06ce3922b8ecd631d29563e13b971ca5c30da4abd51639d2a397c2ea8df08e03458c2e585cf04ee09346b186fb0e121c042e486f324c615f42b692e11d2a397c6f88e071cda17c42ea8cfaa2c7358c37d86530cba172432585cb0b9a3a5472f8df11c4617545268cfd19f61adc18b831124c639e45f08c2302fa52e48b191dd1c0e0c0c2f8958f1cd9639e0ca819724754b2e18183ea9ac7392413d92cb2aca17242e5934108c655ccc5e92951ac622bcc6c4d63a59655ccc5e827b2aca4a541cf836906ce0d3c2e485cb2682118c21e87510b9e09346f898e71cf2388c6b180eb1d06381c6b98163062e0952c73d2cb2ae662f413d9565252a1d44383875d2afe3312c72c59b25f163866b995a91b6d4b2e3a892cb0df61c1c02780530aaa28aa965c27b31c256ac31787510df6196c32586f30b824b2c6dc58e381f61702c70c65318f556ae2e485cb08c656aac6dc27b0df617242e586f3268236e4c6d58dfac0e46f2825d04b31bb06c40d38d52a60b196c2e4864b0b9a4c1424c58db8ca6192c36958d98cb6192c24b557faafe35cac6bcd111b7e0a846dd58d59b3a367c1f68d96b0bb3144c2e8abeaed31c44bb4587f87da61fc6dd58d39b3236741508d0ea097412c6aa58d180ea01c419658cf9c16378c1508d18b19b218420f4d619bce38a41a98d60af6f11acbdb58cb8ca6192c36758c98b9617342a384369bfb377c2ea8dfcb18f14b4c5c58c582da082241ec83d0ee55cc6b988cfeb07760ec2eb4ca78d161a3c653511f918e1e8c464889f0e0e1bcc38893890bae163c88f58c3abc60c0ac60cdf11c460a8469558bf84de495ac5ec5c90b9662ee03e807b0c6562e622e9662aadf55bc6eb58b78d6e388ac5ac10d259938367068dc29cbb17242e782b904e208d26f5cdeb0baa3972c59c65b0c96116c24c54bd801252f2c58c75708ca4c02c57ce291c220fb46e353f9a7f23312a07c56d281d5fd66288b17024e331a9ecc7232fea4f6276bd8af202606bc76b58af835206d476358a9b1523e2c0da8eb0b15306ccc5458ad81f65d52c55c66b24a562a60db8ed6b14f028c0de570b8622436a1dfd70b077d5a9e32496a6a09300fc01e80411f2a3b740d89048b14b086c0938f9487f306c41fc58a38d021874a4658a1861a0c5c4d05427a84e1de2c4fc5690ea5627631786310109626e26b84bcb1333d64255913eb12f45348a284a51ebd4a6e3518053009a11b494d58958c42180a1add3b7105e0d6ab09c0412c25523e22b948f0a8e00b421952ab85024aaac49c73525c9539e33997ef061a0a04a7388f711e6206c3d182a9036a1ddac48c04f00a61562c47c687252d62360ae87eaac8b014cb2253d583064f52171c593024e53f216ec2e30c820b72b5cc33b0e360e3cb5c52d78d2e4b5ac45c69b1075507e38d941eaf5719043c5523f88da5eaa472d25f247e2392c44c6d92455621e22a8436a6d7164c9f044c589ea4daa23ac47501921312bdbc5a50b1145de3b3860111d22384bdb93f2911f1714337888f0ee51ba637386db0dc21ba48bb546f8e225b9241dc83b310e1b7ca375887a4561b6441d58858cd61802c41c6df07554b5e901823f25ae0b7ac40c2750469610604980b2a9cf1a6c94c984110921b64a73587f85423442b62c46b2d8961f638d812706b550ee09d959928755d6e188975b11d94cce0fc94a88e5b0f1cba883430e5a4ccc8c39752a4e3024401848458dd61b8c4229270afe31bac37186dd2fe161ee0f7809703e5))))) (q (q (q (ReplayFast.packedGroup 6 0x135c2fd8e7f1a4e3754734803501b205cc2218e4523b602541b78e331bda05a46fdc25f25a1327e72f810f1bca14c464f8e8a9bcb598c0408136993f397c37d86530cb61c1c64f956700a6624424284bb1bc6277264fc58f1cbe631c32585cb1bca116cb3193db09d217ecb3a8c9f1b9612ac6498595239a326a64fd675098e1bec32985c90c96172c37995a30f2a02ec96085951bf6328c6508c9f0cd21a2c306911f0d7137ee2558e6c9bcb196c2c7864b0931378e25384ab1cc5371e3f6818c9b4b0574b1d4d9b889a158a6c8c6fb0e0e013c02985549b0b01349e54d83a5c21e026c0c10d247535febb791bc9ac706d40ac82029a7f013469f4d618b961734c434d5d8b9e173401e92709a7b09ac17792569a670bccaf54c2d82f24cfa5f3c0f5174f05e4bb6488f81de474a429c10517cd1f2e15f832e8e030b14af145d3811e02ca265c85324bd0b5e16b81c3038a34ba1bac04d00a20c22063c1e3041102ee063837501761c0437d85c90b9a1bcc3aa875717fa1b2c13c862f0afe58b432d864b2a76125cb0380b286eb1c0437d85c90b961bccc588754863b172c2e7826b0499068e69980510ca619741ed92c91a65031e38086530cba1f2c616888f018e0f9c18e8d3d0605031e05d87cb185a223c1d981a3018e1c0432e8653236a1c2443a8d3306ea2afc5a58c49030636da1bac65d0ca646d469987010b92173c1e38d5d06ea38d412598810ba50dd638087090b92173c37983752ade092cc4084cb06ee4f0c5d343758e021bec37983750eae092c265817b0ada05445d34d5d8e021bec3798a97165a2f642ca81831b5e0b6cc6a44cb87da1974329824b0606578c38087090de617242e7988106ee46d418b987f099603bc0b9989d17312e9e5d38df49a671c24c744c2d8c160dd243ad5851389031eaca81a318a2299c32e86530f9646d405d87010b96173c06388750766639c1808305315e0934077807f041121d61e38beb162e1c04329865d0e1217242e585cf0de65c345cd81f909960ddc8dc8235060601ec03f95e3041241fa265c36f2786132caf198d7106703bc90444cb8ca619742e585cf0606093403d807f0412635416bcd79039e34ca063d595162e068c6288a670cba194c3e591b501761c04384864b0de6321c1ea80c706ee0b34ab382d707ce2e6c0c08da485af197432987cb2b2a068c62887010e121bcc05d8a67018e0ddc6438b17063a0c0c16b8300863b092c1ba42d78cba194c3e591b52b2a1c040f58c2d030a33e2063c65d0ca646d438387090b96173c2e691b906de0c0c18083e7018e07ac0f4944c8347172c2e7865d0ca61f2c16b8303049a01fc03d80bb2b2a0d3c6b08d5d03460cec18e82090e6e0e3c32e86530f960c0c11d95950e02172469d8dc1070a07144198b9b2a7e2e3a16bc0bb2b2a1f2c1a78d611aba068c1ec831d05ae0d3c3808e370c161c0437d86f32ac208242bf8758863b172c5888b95030633ca16bc34f2b2a02ec16b87cb1ac20f6417d8d5d1ac60d3c380838f053e19743258e0b1c6a37dcac0823d059a51dc26b849f1c5a03ac26588750639358e05d95950f9635841a78d5d0d6a1c04acb98bd2aca082471b4d61834605fc1a795950176197438483c507a5068e1a7865d0ca61f2c8da959501761c042e581a31aba0c041828da5237234fc6b04d5d87b60f4a0d1c34f0cba194c3e591b50e02172c2e781a32aae30b4181824d00fe476c1c78d9e985b34fc6d282fb185934fe01f85cf0b9a025c087803083470d3c3e59595017617242e78d3f034601fc11b8d5c9a7f0d3c38086530cba172c1828303237234fa0d1c65d0ca61f2c8da959501761c040d18d631afd068e2e5814b034601048dc923b012e30b20d1cd612b220ecc0d14d7fa8ee0d3c329865d0b92172c2e78017004a033c03d824d046e3ef4180959107660f5a6b1c34f0f96565405d86530cba172c0628d5d23720c0438083d304120eccc6a4d5d869e565405d87011ac234feac88c2987660f4a611c66b0cde33f24d4d7b52de22a0a447c6530cba0c041258e548f970b5c2e486530c96173c3e5888f31021b3cb8d8c291c3d223e16b87cb111e172c2e782510e021c2437983771a7e35744d48e111bea0fac0f08ba786fe35fa4d4cba71aba269c4d4971b184663026aec7011c6d34fe5d389a713521c0470598cf2e3638dc611c17301ea6274c65488f974e172461187010b9e08e44478bf28f9734fc16b9595185e1724611866f0e22172c2e7825101761c0414f83c7155a2fcc19d838f1c52382c6fb83eb0766095c6cf8d5d1b02358ca548dc103c634ec06e95f30f960c726b1c1a9034a509a6aec1e12aae37040d28d5c9a7f0b5caca8c2f0b92308c337871118060cfc9b38aad030a308269ec1e31c6d174ec6198ce86eb1c04acb424b8b96173c137824c81771bcc32582d71c761e043808e2701760e3c380824b0df61bcc5f983db16962afcc2e81f91c82370c16dc5b30ead092e384865d0786389c69f85cb0de656141b9837531ce46e416d40bb9ac6174c6c187011c4e34fc2e485cb0b9e0f9c0e081e703c207ac6d08e0d1b8634f4046824b01b637e405d87c7101636146258c51186251b43888de52f3a51226c2c7090b92173c379958506e60dd4a2398b48ba7358c3808e270cba1c242e4864b0b96173c379837f1bf2) (ReplayFast.packedGroup 6 0x1faa3dbc41d090a120432593db0b6e367a29fc41d08be1edc06c80dd0a7e12146aa8d168f6f117c20e87b70f76594c6d6853f88be02d4329865b0a7d1ede22f841d016a194c32d87b7038252046ad853f897e34842468877122a578413c826f0a7e385c16c8e009ab7121469547b788be107405a87b71ab636f40448dba9b7b02d420e8d5b0f6e117c05f87c525ba02a46ddc53f1b5b1bec2e485cb0de613a42db93410ead14fe22f86530cb6197425f8d21091a245443b8a9d0a7e57826adc45f008637b23dbc45f00860b54c5f87b71c020b646f68e168f6f0b54c5f845f090a35543db80351a2a0b6468b4d558b92172c6aa47b78f6e0b54c5f845f008a37d46d68df704c6356c2db8e029b5b194c2e485cb1b4331ec9a047b78fa60b6427487b69ab7110cb4d47b78b9a1724b16850708be1bec2e586f30c664d0498082751c163784b488d5b318e1d5a212c5c90b96373422d8481090a598c68880350112036405494810f761edc0e087c3017e0b5421298bf1b7a0b646df8d558d964c02212c855008a375c2228da11b9e631c6aa84251b8205841338770884b396c6eb8445083a553c2124da1888a011438386f30ab65a7429c8dc12b6636ec13096b3278635e2267ce3515bd048e0328123099d367e37d87070a9e2b52307c5312da5133e20e80b5098e196c32984bf0b922b64aca8adf0e2219bc2e58adb0ca6192c3bc88e91012175c3058d5c8247107422080651cbe048c267858f0cb6131c325860f0931357630686cd15b9183e72f858f0cb6107432980b5098e12fc22080df008a183c6ae8877122a243c38386f31c3e631c6d68417099a578443882530ee25acc0b48d771b3e555c1b48da09abb2b5c5698591193f473456f460f8cb6107432980b5097e245472f95670c1e327c931460fa0fe397a267c65b0ca602d426384bf01be01142e485cb1b2e37ec7088d7915b22b6c48a95671aba355408181571c1a1174c5c8507292a57243ea82530c1e219c6eb84cf0d6a18ca706cd550b1e1c1c37985391b9e144c5694dfb81be344404492df015114fe13783028247110406f84cd10da1f0c091964285af03d4904412381be13340e9887125d61f4c26381231c8a163c32d864b093207042c782d701ea21dc10442d7816a0b5c6e794571aaa555c086816b06d204dc6e085072d2d048e0e0858f0cb6192c24c8dd5013f03d40bd820880cb397c04f80651b2e14fc2428dcd1b52372c0918dd49b5302d46b4453f9b2e1bec2e485cd0de6344482581af318e37446e1853125c258b43ac4065813e02d472f86530cb6019471d853e9b333a54c5b8e789ad3194c32d85cb1aa514fec59865b0c9612642db96630a0e172c6b485fb0e0e011405a80430de614e429f806d04a64b34081810d1b3236b46878da91aee110c01a80d91b3b05749684d999b3206bc6868d1f1a46073c2218d949b3301147338d251cfa363401a80d90886073c0ae932d2d7914fe38396630de614e4325865b093203f428388770b9635a42fd8043142614fc0428d991d1601440d78d1b1a1a34541b4837f1a3136660228dad1a1e36a46bb8443006a03640ae8da106d20dbc6cf8dfb1b3121de0218707010201fc035807902f621dcb314d698cb6192c26b849880cb02d472f86530cb6172c24280651aa713042fd4065813e019243bc72f0a7f1c1c37984170a7205ccb04813480cb397c2428065318e12342dc412383a639a2032ce5f1c4e121470680f5008a39446b4817b1cc636a46d58d5301be11042668da110e221b443b880b0f860194b1e95f480cb00dc043800b237a02cc14f82c51b3a366412e853f02460192731c1d31cc6399c7398e6981be590c3e688772c05398e0e981ad1ace359406f84412d26590a6b4c6f30df61c1c2a785391cc635a473e81ad1b59398e32d8653016a12fc7318da91b56354c6d785132b49398e32d8653016a12fc73185811925398e0e98e671ce65a7c8b996429ca3123472f4e279b66389c6b781ad091a3a1a713cdb31cd2121473a844101be1bec3838e0d318e12342a7969301be5164af881c12dfa5672706c4851cf2172c24f85fb008a037c2528da9091a399c0d68e3d1aca631c70696630a0e3994226817301ea17242e58e271cd6394471581690aca220c43384d50d6a18cc129827523fa00e46f44e5184f65824afc4e0db18e1bec379845f082e4b843ac409f816a397c329865b0b96027c7068e63090a13042fd8de30df6398c70887070b96397c329865b016a121426085fb0ab21234aca8e50a0ff15dcc5c4e518ca6196c05a84c11926326c2ca8e871b1a07545b081dd1ca1398e72f865b0e0e192c3798e633166598c29c85b70931398e05a8e5f0ca6196c71dc5cb090213042fd8e3b1bc7378c73a84a51cd138ee72f85270b9617ec38386fb0a9e38b271ac7110cde60ea716ce5f0a4e163caca8e2c9c6705b4a034e2d8b92325464d866f0e221de447488090bae389e30592629c1b027c72f8d551c1a389c29385c09c4f3554706975f0e0e1bccb318e1f8aee14e2708c04f022a3572706c4811ba212140db8d109bdb1bec37982791b7201acb934de59cb61d6264fc7070b92173437995372c59027e72f8c9f1bda043c6f285311baa05cc8ed810f0cb6192c24c809f31de06840cd81dd270937b60878de50a0e631c02285cb090a)) (q (ReplayFast.packedGroup 6 0x118403280db00aa06246a183fb05b2345c6a685cf0b92511c69a85d5007a035c0278171010a09ac69b85f100ba2174207405d80be017444c861686f3016c02f845a8313015469986532e99015602a811f896a34ca02ac2d900aa59fc2448065009a559c3838e11007a023c91d81031a7a345c2e785c9288e1bec2e58559023e127c72383790312355c6ac8d650baa17c466943799b1a3a1c0e58aa48313016c02f80650a2e06cc09587cf0faa218442d841100ca102452e84211bf9047e37d87071c22156432582d92cfe1bcc3c3806508120134ab3853d0e12173c2e4944706f2023c69e80d701a25a54191811f1bf206246b88e890f3e56220c4c0650be235946f48e670a2e203208fc5cf05b21724a23803d00ca10242e5811f031237ac1008dbe8313172c6da8dbf1d11047e2e485cb19a50156026803d011e48ec16c8d3d1a2e173c2e4944700aa035c384811f09ae034416a82f311b6346469981891a46379a0c4c10300ca172c6bb8d7b1afa362467d820b07f6530c1be8189102134ce2e585cd2ce5348e68c808f09ae0b64950804d007a48ec0a48d61011e4a8437d80d701a21e7405d80650baa34f42e485cb0ba639146fc8e3d257e17c46734d1985b2345c74a479f8b9e1724a238def115e391a0c4c065007617242e5820b0baa1e7c0c48ce69a2f118c6aa411f823e070c0e58db2823f0b64047804d007a48ec05980d7023e034424f84b51a2d116e22d81429a2f040cac6805f0fc2219471e80650fc70fec20f411f811e013401e923b0e0e1c2409f811f0fc6040cac647e385b20bcc16a808f0166013469e87e3102637e42e785c9288e00f402e80d706fe379c714820b04ee56ac0ba8241010a395422a85f11c992a9602d805f00ca127c25a8e6702860fec22dc7e110ca107a16cc0e71c4508e696e87d1297a02a2032ce5f20fe019211ac44123f9019672f80651aa6498a0c8c0f11a6505ae0d39626815b396c6ae4065815a1c1c3798e5f1b52116cb3185390a0e01940b5803501c206d40d38e7d1b5e39040b38d3f012a3524717804503223a24228826725a1064603280ad036a1c1c3798e5f1b52116cb318539034e36bc720809503ee355470c416b815a1c1c3798e5f1b52116cb3185391b3e019469281a91a1e346c04a8d191ab635541f68d16815b1c1c3798e5f1b52116cb3185391b3e02b40b581911b9608d48f7959e846b397c22d80651aaa345c13d83ed1a3106466cf8da91cbe116c0568d5504963a0c2e485cb09d218cc9a08253006a01946c581671cbe116cb3185070b96064402492d10886135c2fd8dac832337d41f68df682d713b4c5e40ad9b5213ac37986fb1bca064474187070de6397c6d4845b2cc614e42838d9f00ca1bec0568d291a2e0b64228804d016a1d6469191ef0736555a056ce0500ca367c6c58e8302ce172472f8da908b61c1c37996630a72141c02185cb0b9e00d40b5958723e635a46ae87ab015a4b7414f80a92ca6021c0458235247604c4087823931a508d62e485cf00da013411a8d44832306446c8892283231c1c3798e5f1b52116cb3185390df660443ac416b80ca03840b38e5f008604340b58d810296021c0e0819085b31974329830b060617242e58d291a12345416c8aa5154e18342748aa89b9713a4ab94dc184f64a526d4cda900c936fe5878ae90b222bfa6dec52715c535ae6d781a51ad536060278d809b77113426692d50abd36b671583ed1c2936a60fb85c29b3f397c03281f7090a170a691cd091a46343469f8d0f0386048a6c5c0e701c2345a6b4ce811cca11447354d4782ce05646c54d459a8a562c6a68d471a6a3424228816704c203849684d5d809601246ff4d45807200d4689487781d23512293d86d264d048e0848d9480cb01946ed8e5f024621dc29386fb0ca6196c38385c90b36554c2a784bb1cda39e474884a31c59354e2e485cd0b3658b243bc5270b711ef6c5b8e948247397c22d96630e0e048c29386f3090214e42428d4f1a7e3a2c69581af1b6d14fe2e785cd009a023c29f41239cbe048c293c5b70a4d1ede25a85fa8a4f149cc6398b90086194c32d864b0b96173c2e684990ace47cc25d8d4f009a023ca3b853f80621c1c38481df03b6047a091ce5f0246498c3db85c908be010c37d85cb0de61d5c9a098db25362452091c53f24c6048c3dbc45b1b5914fe2db8122884b4b0c3aa4123893e010c32d87070e12192c2e785cd0246631c29384991a9e0134a3b808f03be076ca2641238246117c9314123a69e598a032ce5f0b9217340328123084a58b4b8e44259cbe10942e5849f0bf6378a267c15728fd109672f845b099d048e2e5849f0bf6372c2558dd480cb019472f8123084a372c6d485c91b96114caa987070de612042428d111baa52040ea81c11af263249e18538884b397c212845b2cc6133e6d698ec884b02d472f86530cb6172c6a980b50ca6196c2e484bf15b2196c32980b5097e17242e68e5f084a58b429f84cf0b3621da267ce5f08be17242e58633122a182c32d92952bc254e4982858f099d14fe05a86530cba09e41378e151bfe0c0c16c8a9c884b02d4329865b1ad212fc73586530b92192c2e58d5c814f1ef4053412380ca02d472f86530cb6172432585cb083a048c212853f0f6e12fc73b8d5d95b6357456c4d5b8df61bcc3ac4d218b02) (q (ReplayFast.packedGroup 6 0x342410d83550e2e17140398075073e345268cc03f0082629268ac35510b61d8c01f804100861cd41c793a51f1a143c8464d099a1247344e14d09940219c41aa871710b600f40218d09137e1cd49b986992fa226b2684c3550e2e4ddc470915f18cb5b5c42d4a0186aa216c0208043140226e433e89e50e3e17ac41a89c3137e182c4b887130d1a545a500c85b007a0104500880d12fe3194146868d1a12292434282cd1a270c2caed4d098846216a500c85b1402342433e96eb1411342650091cd149133ee42d8041008619f438f85eb1412182c4bc4a018082010c500871f141719fc2f64a019402216cb758a449403010c4f28d0892f31a3492148358082010c505435592f20d542ce883486ab25e41aa8a0119f62914686c67900cd342642d867323061c54473879725e228fcc49823b095133ee02091849413010c52489e514c128063908041008628045048a4927262622504c85b0cd65b5c47987a314121dda500c85b14025b5c47987a3119a28262c78834940319b434687350082010c52494e12d5d276e020804318ca27942f68681130925e61aa885b0082010c4fd89e50e3e28142f585ed0c161a044bc89c98d1a490c91996d686ab0d5452e91cd0ee62822344c73b0c421d4a1aac355071a00fc02186890aee26c6b3b875c8d1323848af885b0e6a48ac42d86890d1a1a643498a0513b62804254862109be1b3436a864f05de13021aaca5d06a9254e39d862112331c849ee483d930a12a44c1435591c2457c42d873506aa25e4459922d14090d5647083550e321c444d88a0886ab216c39a88ed0f4e23848cc83551362282497389c912325b2cbee883d12a61a64185922513b526c68cc92e71362272467d90aa86ab239c415821b06760d52632cc6512fd33ee4d883c91391334e10d985693d327a4459897490b7297442d4c65916629125f3c6670cde19acbe18a449713074c0e78fde954b3ce40e88f188a7b00fc02187232b0a1c2c29e4a5d8b3620d242dd31f10b5161eaae858694b71c4c33592168f030d743c0485ba39a216a520c18503423de242dc85b127d282e38f939291b71a1c166485b90b6282c5338597138a4fc443ad42311cd216e42d984714cd216e1a78a0b00e601c401e804300ea01dc389885b149a236c14f979d26ee2764470834324ee21d449f8a39071a31944b4970d02fe5c84bb3846913de4a0491297d12b1d236e3378713131621744ec833f26ce24fc0c28a38917b0f2485548999d523e0c0d38f7290ef273433e89d690c30f2c3cf485d878e42aa42dc041008619f44f28ed10e3e299c5318a5b2f8617ac34586810c16545c4c548118b8a22f440a9090901b19fc38f97c28cfb1c9433e479f851a1a14ae147878b225e5447093f08cbb014402686630cae0c22207d653094a4b7a008c5d50022103a30ac26f08b217fc31945d3832a0d2cb8642ad81e6115425a95d10869087610e9483055914fe3b4876d07a5130e291852f0e19116e2d18614863b1c8c38e872107a60c72211d52d294d10868af96d6863b2b0c56287230dea1bbc2b6854f0aa644548b395572fbd07f626385b883134a24566411f823e44dc2529130823f12ac253912e80bb364c18e811f00ba16dcacf405d823e0c742da8421063a05e408f8189007a019420487070cba192c37985b70a6a0174ad9813725c20b2c00f8277235d017618e811f031210842db805d02f200f406b91d30a7e108c15f81fc884700f437d86f30846345c3a9442380ca102437987070a6a1bec2aa865d0c960b2c13991af2afe27ca210c189023e035c8de801d2bc60c7401e84e511a207f66a780dd1c45047e18e8189007a035c38485c90b9e1bcc08f841103fa05e422d84230842511c13b975523a6068c8d483d5238d116e01e853f23a5108618e8189023e10440fe81790e1217242e78423288e09dc15f91c68823019420483bd8cb6192c24941fd83fa0c7216dc065081255fa08fc31d023e192c32d80650812124c0fec6fb0de60b6a08fc31d03121974384811f17ce02440878095077a068208fc31d02e6062408f81fd298a104422d84211a9e037c738445b80ca102432d864b28fa124a211d5c11a72037c70b44218a0e017c06b82090382048a208cd3101be36aa08fc31d0312016c02f806508121bec329865b0e0e192c2e585cd0206124c16b81c10b66047c26085530876050c3f087e510ca22142b180651cca1084738411f863a192c32d80650812035c0c4802509261974ad98411238616cc16b81c1007a007c468810300b6017c9a88143023e1f843f28865110a158c7328421acb239fa208c59b25c10c7602a8dda85b31d4471b41fd807a173c2e68d84831301540c480650812196c325849b0b6a376a0c4c0650812636208fc1e31c9d01762db95871ac1015602f806501c2036c16c80552b76342468b8d3d1a52345408f8d1f07f617c402e8d0d0312343c08481c30846130cac6418980ca047c68f83fb1a7e342c69381cb2c6e235a02ec05501c2346c02a80e105b2036c6848d3d1a2a56ec68b8d29023e347c2f880650b92172c72e8d130baa34740f581fd1711015616c80e900aa21dc2e98e3e80ab015416c8d1724c5015606d80550312350c03282d91a2e35342e785c9288e34d42ea803d01ae172c230805d1a5e0c7469b85f114824b0c1bf8d3a80bb) (ReplayFast.packedGroup 6 0x4734033412f8cd21a6c94f923324bd019e2d0812f024a01c4020807500ce0cd4845406780ce04bc530831107991686033812f14c20f341888067025e29840928071007e01040218075066a3e843e989c30b420d4c4c483f1106a213c52488a10cd2607468d47d3807a04940388075025e0cd4775803f1f420f340338a612e161e24020872307ca464c1d9893b0cfb06ac80e45a180ce086c205c80d1491088602080432f8617ac3339700825f0f342d0885d05021a6c18687352fde23dc41282df2f464aac47d87a7053e0494c68803f007a00cc020804321163e8486f8eeb14ae0fd412f80d9011205840d880a90f761f4c4058771025e102c11045a190ba0f34186869b00ce168439989270cee19f414f812531a20104a88908b043628fa493c6b514aa282425496e9047620549698e7a8b430f3442e829f024a634418686b500ce295cbf788f711f6206c3d396e907ea282433e85a11255242e33b940a90bb0f3434d8067239a262433d885d11670a1ca8e485d879a1a6c033803d0082275c148885d059a344c4e145a1807e07dc1f6904906a63e821e6c067024a26942d088b3124e0f34485896c924f19dc9f7490b80ce04944d285a111660a7cc6883c9131e60340338125134a1a64c128990917b06144cb48b38b42049403389a513421a34459896d12160f2445e490b824a019c4d285a1116625b44d0868d0e4600fc0209193117b60344c748b3824a01c403a83cd066a5d8a2d0c125117a26844c68067134a00fc48585a1132622cc7d745a18cee1682485c125117a26844c68067134a01cc038807500ee242c4b68907124e0c1c4c94927824a19f468c899a9217049445e89a100ce26941e589271216264a493c12500e201dc03a8073120e263c4c6803f002e00540938a41132d242e0338125060e269245ec6b5024a263403389a50cfa266c038804100ea0cd445e896d04360c5c84548bd824a01c403a86b5066a019c4d2868d007a01043429247059a263c13f951c916b19a401f80430d7617547cf48b3824e241243bc041008617a2168c6870cd600f4020804305920b44185849b092e163c263967b3025019e52e88b300ce049443b899327fa241243bca5d1166019c188887691671c3c3898711062627ea43bc0670cd61a3401e804324d223dc98e88a10b1e5cbc35e48618e264ff242fc12500e200f402080750d0e0a4442dc33505990d562c7877680cf019c1aa479f8d3e62521aac355007e010c502853b1431019e33c876f00cd1e06143988a8ddb08fcc49445b808627942548a3e86ab01d4092801904921cd438983550eea23848af97ef24be2684254899e86ab16442cb892682cf2034522412586aa216c021812502ce22cc9ca885d08b61bb45308a4913ae1cd4b6b85c50e2e0cfc51b46ed824a059c42e88b30e460d5442d871317ce1bb4b7289d28ddb216c1aa952d0a1f1c4cc42445b82ce04941e6879e82cf116c092835510b6059c38b87130a1e21dc45e8343141256142ebc38d0629143e42d980d2df21a3434c8693118a282467d868313c6291451f86212109059e22d850f067204941a181670cfa0d5442d85d70e6a603491589cd11e61714b8989ca8baf04941a1816710b61a3434986ed0686274c2eb89ce8ddb216c39a868d067204941a1816706aa1bb427a878110b61a4c51847819466175e37f87230cee18843c0930282cf059c42d89d7301a1a3434c8693143e29844f6906714a9143e42d845b024a56141c68167062a47341a0cd0d14c10c5618b92c52dad059e0b38673024a1c8c1aa850710b6005c00d87352f3a5b3cbee8797139628cc34c8a310eda0d0c4ef85cb0e761c34833850482cf4ddc18a88e124ee19cc1aa885b0b225fcc0b38a1113c65b3c3cb8a4520ce28fa18ac1250e460c4e02080431415059e1aa859110b613d49bb88ed0f4e238493b88e725e221e43398125069e0b54019873526e618f49bf87970c7e0ce42c59585071a0fc41f983150626554428e851b0816059c1a080472c7d116e092872306aa216c28789890e265b3c4ed89851d0a1a944be898308b662544ba843112f5143e09288bd12e625f419f83550cfa25fc38b885b0e6a13d4376412586aa216c3b18a010b8a1c5c684812512e21cd419d897d09ea5c4cb5c88f304765b5c92f883c8a174b148d141258a163424500807300ea0e7c45a8c6511ee23d4479880910564bc48bf807300e201d403b81251386218448589ab2efe26da092c85b0e6a19a434683550e2e17143b182d5007a0104021833b071e624c99a83570a1e049484685d71dda217c07195da916b22cc1aa803f137e0e3c49b81271f49142e285858f1a120d54500871710b64e2447388e125e2457c45a96d706aa216c4df8735067618f451948b590b61ad4459897131263a1411d883c8a1722d4684850b10b627a44b88423130927a6500850b0cde34241aa871710b600f40208043051a1a1c24e8601059a126c26388e9061611b445089e90d1a1af24f4c3550e2e216c519845b13d1346e34686ba8a17342468f8d091a3628042858a6106aa1c5c2e2885b0e6a0cec9168a3791e65c4c51b450b9a3a342468d898506aa280438b85c510b61d8c039803f008601d41cf873506760e3c91688f525da142c87e4d1f92e2270c68ec68530cd346e45989891a2b19dcc334d099402)))) (q (q (ReplayFast.packedGroup 6 0x107cad7484fa0d644ac0e68f4e907b1e8c8bf833d294a18ec1d2481d8e7a1b5a40cc015083213fc936924d015e126a406d001039e3d723e4c4fb0f91139e27d856909cd12fe324864f097d1f26029804f0ad21cf42aa470589ae4c8425e96b729611b1614198830c011a7ea9a92fb09b219e423686a30b9a172c032962b081212fcbe8953b2b8a0c8caf14503802a54d497d827909b21a8c236892f0976140c07891cf0de61c1c37d85731d42154a10ec20b043919d61ea83d9076a0dde391837685cf1c8c299919c802f19e43cf84a90b96134c6ee953d002e0b9c8f486c48c7300545d944c382ee130ca5546238386050a20fc7c910ca02f4006841e8c1304dc016807b010608bcb4c97708bd7073410140cf896a033a2f4c4fb0e7a26522acc0150dfa1d4cb3b827b26f914f600a91a10d96456a291c0cb0d620f6c9aa4475802a1ac43a184310c12610c23a824724ca4b3c0a485588a3f29e45b68597170914662d48b7889cf1c8429c416b81c205aa22dc447089e44ca212c1770a4652aa205c0fd24110fe639e8721313d0c3e3368281061e0a921e6c0150e0a4ad494143899f5e06c477d4355805200b40d043418e460f1c1b94313a0d60b461f690f6844303cca4d4125a8924b1caf940cd8d0e0a4c05782cc80ef05bc03ac8cb0e4661a2039c1e7269901c628f86dd0a31019e42192b10f4a23b42c586390eed010e93b919922c9010600a8085258609e43aa403f802a03fc8d08424807b19d4314948c80671004b15401b802a013c6a840198e2616449869720802f19e434f84e70c461b3200ac01500361c8c09280410086005c4c78019133634b42f593950cea03344b689a125ce1874420899f11421a2c1104019802a049400b898f067e00cc337871126ce22f4482401792e2006400b8739002a216c9bc8973019a24ea00cc80d024a00cc00b8015003201d401e89cd0e2209244b889d30d22545c305860512f500f64068281061a00cc092801900ea00f401f8773148a092442e845a807f006c47088ed23321e9c1d283f106720e34ac2403d850200cc339801b007a0e24300838d11c256148cc8339074900f640680330ce6006c36f87130e2260fca7f89fb25620e3447683550a79005e033801b0e4601cc038807500ee0c4c5278033002a019c4ec81252dce269a00ac0330ec2006c3918067024a01cc038803f007a0104021807500ee0d0c8c99585078e0e34c688015134e262c49f8673061a0a0451c85950626293c2e287110ef223a4476881b11425e6c3d382a9054a27bcbe88a630d220fe445a401580361c8c01f804123260f1c00a801707be49d4066c125314224dc4c24017802a006c391803f0082464c1e3812500e601c403a8077002e241c1868902802f006c391803f0082464c1e38015024a005c4b689713141005e00a801b0e4600fc0209193078e005c0fc807100e6082403a81250032092401e8311061a20f44c2823f24ea3b2c7be83b30356402200bc125128e0c344a1401582ce490400d807100e61c8c01f80412326082409283c731a2005c00a80cd05a2006c0928723007e01048c983c731a200f41a08ea51dce0ecc49543418362069c7ce83b31edd033603980170296006c0388723007e01048c98209002a049406683c731a201d403b890711fe244405c8f411e623c741d981c31e550b460cd884e82cf1ce462e4033a39a006c39183130682473409289a506221ad4092807100ea0cd48e6806714ce292435a807500ee00cc31986a7239a019c9778a668067473403a8125003209244d2806714ce181452a860d047e428a00dd1cd024a006403a89710066059c305801b14c221dc524860d124e295200dc1670c160494038807512e20cd4020804310ee217c00d898512da25fc188981c8037059c3058877024a01c403a8971066a0104021801b079a266a00dc1670c1621dc00d82d1061e1a441408715006617a401e8043294e59f447488e1103a131c412919913c653249da88d912b227341ef879a85a3217c0b3860b10ee0494038807512e20cd400d91cd00822914c5083d9210d059e4b8801b05a2102c42f89851032059a205c2d1003647344c1885f13122064205485f824a01c403a8971066a473442f897493073154a5342d1824a25c42f4801b239a26944d089910e2a1a3ca8b896d10be0f4c168497b939e18344e6485b8f2a192442d494b8e2a604a2f4d2410067019c4b88a63239a299c09289a70036529c47488a12cf2182c0388075066a010402180330bd22932019c067024a269c8e68a67294e23a4450967906220104021981c803704944c6894b00ce271400d80750032092435681c112e226fc18891cd138600cc39c926b1356155c42e89b92e7a26f200dc9ad002a01c409280d112e226fc4c6831100ea0cd403389c5003601dc7a2937921d612ac21a90e0929725c44df8125131a0c440388075066a0054066894b12f626b405c8f4492f7019c4e2897b24c125f611f8f3e92f7019c39c89c492eb0f4cbb14971a39a343249dc12512da21744c14937824a6284188896c925706c40d28eba924f0924302485b824a01c401e804100ea1964350885a8eff1dfc34283ce90bb0a1c96b484f807e00f47bf48358e324f9208fc11f1ea63d542518f50902319c440847d3850e46222d0c5932fe50f36c50981c80cf) (q (ReplayFast.packedGroup 6 0xa9c51a451d8076227ca9488a486b300d401c887311ee23d4404881b255a20ac2ee835914be270446c924114ca4f04305883f289e268c20e851c91b3261c18b82a2913f1c5ca7145dd807200ec2f086a3148e1c5c2ee860b1cdd21ce920925f14c91fc63ad97550da9176e2ed87f114390d6601c8037071e0cec38d83588fe323640dc89eb0fe2297ca82875b1cc229941c6870f0e461ccc4e08039006e0cec1ac882922be256a3f8c8d903721834523871f1cc1176e46c89eb037200e401d887314be227c52386690fe2176a44fc1b913d6236444f887390e6291c38f8e61143921ce49c87f1914a457c4398a1d0fe226044b049398eb623f401c803b0bb61774338870f0e321c5c4c387531382281cc0c86fd0736166c195872e91b306e44f5860b11b2291c49c8961143a1fc64dd88f727322994a82931514be1fc44d149bb807200ec40492ad0bb620fc33486711346297c4c3899d8d4a0c8c63d493991b2291c30589eb037224e4452915f10e6260650e8737107e268cbe38a6512b7607c51a49398c1623f401c803b0bb61774334871714be281c318862f09d2166c2e1892d840a081c04248d98c1618a444fca5f0e3e27ac0dc889f12c22364532873902ce52cc3ab89d513460e3419f92ae91b306e44f596d7289e23cc20e924f143a28d42f48a070b4224e244fc7370d2a171c3f889a3113e29943b196d711ee23cc4508a1d2486261c51a88d92656281a46cd24f09ea5d3cbbe933502fe2754ba889c0913f4c5450e47f18622289a362d8292d45178631485e08a3b1ac4990435b807200ec30685da837306e48e68a52855700d401d8037083246147818fb7058a0dbc8c780270056616c8e442a789ea5e0a0dcc035007200dc15389e703722604339892d06b6180447488eb10361fdc1558281133a28bc2ca9253037a285452c81832f8e256a1adc1b9130224b4339803500720d6c1be82830556205440d919911d21b140c28a2e86b71c544dd871313fe00ec032876d0686207450a41b983720df41588a3d0e5a26ec4968a2f0e2a00e401d80370b2a4edc1ad88e70dd621e428e89ff265628520dcc1b9133a0ac451e87f11376227c389918713fd227e1588a3d037226743f889bb2782182c1188681050e0a9c4f3869d0076019401a8039113e23a447088a1254a59e452c8a5109d21dac35086d3212a610476e489f856228f41189885007a29423f8c039006e1c5446c833d2b2506e60dc837d054e279c517846b125a00d401b81850b2a06f43f787f924ee23b42c584d98dba1dd2158c66f0ee638e446741b9854e279c01a8037056226ec1e3973906865d44be4895b02fe29649cc88f30fe224b40fc81b8856300e438a82b10753543447342b18e2a0ea43ba42a7945e0a9c52884d908da28244ff82b1130219cc505858f265228f4467889f11ce2812505ca0913fe00e401d916324fe28f2158c46d054e2944351803b00ca00d401c92fb09a65a0c15782b305623b62504c7130b2213d4bc188792f19233e01c803b0bbf1c442ef43a9945e165449642a78d6a0a9c1be83a9145d0a9e50588e9310a11b4335803b00ca1c4438a8a3d137619fc39689731302267450488cf054d282e236803b00ca22845058711147a19fc50489731339282e40d880908da19ac01d80650072177c51e867f12e62674153898123c61ab4b678a58854f00d401c82a694131a4433587130e2a27fc4dd93110e5a182cc0389808753294433583a9256223b4502c7730c0228f43898a048753294433580350072480c4ce83a913020a0c155881b11d21dcca2a8a3d140b49fc4ff43a980760194a69876b14b20ea4ba2895a83474ec405e407582de078403a4015802a068a500c01531cd27ee00a98da93df0054c4e49ed802a5912397c0150e5d105600a84148533005414c442f802a10ba4f4c015235d279600a8a1293c70054b4349df802a4b0a4edc0152341276600a8db493af0054a72442b802a10aa4e9c01528a1273e00a92ce853b005414e49cd802a3ef24e5c0152599271600a9248938700546ba49bf802a36e24dec0151d2d234600a88d089df005427749b9802a49924dbc015249926b600a926c935700548ee49a7802a473a018c0150061021600a8084934b1bfc3ab42a19df60a8484a49a18d425efa4cfc707306201924cdc76b2ff5093e12793a304de1d6a4cbc56d0b71234e2e287190676234a4cac7070dfa1c0c37a97b292bb08144ae4993894e075426691732c3908d60258234898b1d9426246c58ce61b1211cc0e1047100461308010932305dca55498f81c2358a4c6c34327b1095601c825493171c4ca2d49898eca4fca4c2c715302925fe389921692f75e7cb9b49278e22249a488c669122125d6338950a884b1c0c21249738eda4e424b8c66f28dd211634d884489b711b426d496d8e2631ba094c1570251033e07980ce8fc710fc3f1434186860d024acc0d92d59251e391939c92871c8c9c643738e460dca49fc04720051b260ed86c8927705d40bb875a926f1c8ca35492f8cf2614a493c761276518f6389863c92231a2c94f49078d465a02482c723301d240e3b2979a83af060c0eb48ff80a2573245ec72329dd22d62cb936e90ef57dc97485ea90bf07649e14129820a04a2292c5e307fe1494b16485b85765a5211ac0e90469107e0ea8157020a) (ReplayFast.packedGroup 6 0x111c07284cd10e221bc42c92dd23be02a2449c599112a224c42c87e7081a00340c64a07821211346d24a058dee1c2c29a409d812e027418242f1806e5242157c20d05e201442f191ed136e0aba501d4d72a5d27fe082955493f31d84bfe49f18d565cf22f6c1c51711083e2e485ed2f5a00ac107946293d73cac80581c91fa1084e109824c93cf26a45ae49e1835206947e349d5889a15924e3c0f101090d3608e834c938327047858eaf035a3b124e0c9c1207a06dc7bb49c1835606bc7e349bbaa4207d40f780ef010909be028826f010926be7e581a520f51c6e0b79868869b0d340d047178e2e1c6c62549a3abca169c2d48ad6930f168c56a49818e2e17624bbcef91f5a06c4831482d906a20b48bc495b8e7a49f249ccb1b175e060c5434935a03a40dc35b9042922f1cf4bed875286eb1944324837492131cd41c24907830a5b1246cd6072c120682453c6a10da51e462ea844b0c311b4617c929d0cc9190e27493308ac7487c15343ad97a6158c5f08bcb075a497c5ed93cf0f222ef21d6c8d917be23cc3d183ad1752190ca538bdc8c8723cc46c8bdf0c8605fc5e9896d1786166c927856317c21b445de89092d890eb65e588d917be190c0bf8bd312da2f0c27d859b0ace229c1d68bb107721db4391873d120d236648b8ba9075a23645d849178b3e2a4448b8bc3024e0d3c1d68bb1114e190c1dd83b328763eac2c98bd2922f229c1d68bb10c860eccaf4469f8e460d0c1e496688c87190c8e68bde8c87158c5f08bd30c862f0c38985910e6a4c748ba891717b9190e2b18be117a6166c34f8b250b4e2a442ca86428d3f166c2b18be117a60eb45d888a707b62e8c39a926911e61e8c54885952fca0a9c92893e30da22ef2281c5030d3e517a1d6d1cd17be158c1d68be0924b1c5464048cf9f9251048a843ad97a60eb454848a7914e2f742b18be10e6a2a442b18be1239a2f7c4678bc311fa1a6448bd70f1779233e8e68bdf119e166c89448cf8b2a2f4a453c56317c21cd491688f30f4647345ef866b17a60a9c54845638f12233c5e543ad830a158c1d68ba28ac7158c2d38b250b465d145de4563830a16548d685632752229c3d286eb2b05233e5f088cf26f22e8c5ed8bd3122e2ec4a828bdd10bb0c4442e4917a6f22f6c9838bbd174654145ee874118ba2c9419785a5047e0c44850856d049d24262ca8a90920f1c3429a840900c92406b3396d691fb548cb8c48d987921c8c98448cfa62a2f82456c079073d22a630693f6914b0924136826f0ea9228e39a833f2df25afc44fc8e10eed21ee141883a90e709d413d83769087031419082bc90331a4c3468c248f83117c3d4c3ff08351b968b088ba8d2b1f04b14461d8212073c0c645fd8b921c7c38645df8d6a544a2eec681291916b60f7946503d9161e39d861d0e3e1d522b1c8f910860e9c3758587114e1b94bd544d985061a3418b97f92e2d11be9599764880f164423580192eca18ecb60435b830a0ac62ca82b086b31b7cc4242b1a4164ac403388ed09b10aae13c826b21f106e62fe91b883271ba414387610cd61a44188877711d223844768825114222a48cc87a72cda0b7cbe2973f24165e441fa83f101be128412d978080e311bc203400186b200040dc807103260aac52189350ac61654bf542ab83260ac434a82ab0c1639bc350835b0e66168cc0f88f71012158c94789288ac700e401d866f0bbd1086337871126e50ac6269803b00ca0ac44f084e90d4654d497d89072642136c50786312a0e269a1adc039007624f4525859522c50aae15582b11556292a155c0390e66168cc0f88f710125bdc3d489288327064c2ca835b0b360aaa1adc4210c520d6a210c5950bba280a1adc71f1cc221cc4f841938e3e24d43148e61123d01c633580710326229440a88e1119e529c153892906b61082113c227103214d2210c901230e2422153c5950eed064e03887210d6a00ec032803703260a9c3b5873927be0a8c9a0845f1f7647dcafc910a854f10841588a4a832701c4210819305461c842bb859b0832461429a853709fe0dac99e42a38e4215dc0dfc7390ead064e9958a2480e300e403887150752529a038c0710cd600d401c8193062e0a8c40d88e90eee165448b419380e226bc4bb891700e219ac01a80370b2a0ac43bb89f911d61cb43fb89c7030a06f2038c7130b220a9c9b6981280030d6400082b1145a4cac506405984e60e7a02bc38d2ced000e91588f322fe1e8c3ba86df22d900061ac8001124a165c4fa4001924a0d644fa8035006e21ec0df81f903ee06f4389971911ce21e4bc184f30e26000c000805700b200d401d803700e2156c2b18a0d10fa1cf43f3880f0aa6064cadf8c810b5a16f47dc848d1d5d21ee3fc88ed2e310aae01d867f0e561064155910890e716542eec713054e21e4473971886b347341ac856d1439176e278832b0da9147633d8fb113de42121adc317006a00e415143598372176c1ac8a070a3a261c50e803b00ca1cf493e85e9084e0d6c52f84d309be246477e85c10c62006c103807686b717741ad94e92a3514762ed924114ca06e428e8a5f143a17a420e927f148e18341ad88a30f5d177693f8a4686b719a41ad451d91fa3ec433d908513de2874390873d1d4249f21acd24114ca28741ac8a470e2e147452f84df0bba265c456858f10f6))) (q (ReplayFast.packedGroup 6 0x3c844bb4de9823a17f4b8a976a9bcf30a49544de587be329a222c44b088a44d26f0c1651f4937362bf931f0e7237340788d669bbb3f5c0e5904094df29bc0d381a51d4d373697786530e721daca6c81ec9acf15fc2be8d669b9740fc7e481ab1e1936fe1dc876b06990d0639694f5068136e67fe90c106fe43ea5d7cf4720c928be0bb8a2e954b1a1c8f1819c94b3007c3a8874f175d28de69d8a37154a1adc52c4db58e965c8a6d6c5fd2e812f0e0d88eea975f04746b18d9894b3296483a445b88b60b4c5e18bae9b57417c7f0837f209d36a61ff85049b0b34dc0d6900c941f36145078fc903523de26cfca1d14ed36360d290269a9b055c0b08ff0925724ac7bf4d439a7624d46a181a51a99362e28285fc8d2b3c7c1f686949b1306c41a98eb89b0b283c0d281b3207d283e50790129b0306ac77d4d7d8d0e0b3a6bdc1b11d8d35de35b912c9aeb1a1c14782cc94a31924c1a498f94a2263a2efc5df151935c61bf90f69ad303dc909806d0081359e020806d06692036406903e9acb0bcc90e4d6381ee01026b0c02929e5356e6ad906a9abb3bac78886b71e0d356e9af902a9ab33e847e686b71f85355e8a590e90d6e455a6aad0e91f42145c86f4a1d8d2a287479781c91fad354e949818c943b071450e4d5181e201026a7d57d1b312376c5488dc9a9b3e8435b8fcc9a9356b46b34d45a0ea3f0c0d2903691bb237483c4d43926a34ec0d28fc29a7f0f041ea4d3d9f42069480e4d3ba0fa415a69cd03d03863ffa69bc1b303523dca69ad6df116e2c6e0cd89b9163534c68288d311f3534ce87883ed219d28d68a491bd004a28d2698c1b11dc934be0f395e69a5b62e41de4d0d829e07d251aca3503d9084e8dc821306ed24ae686892b034e3a92653c3d924f215e49d38ca70622434482881cb1fcd34a6325865b0935348e18885789a43528c2604d1f82ee522251ec04714792f0e22d8bc305a5346622e83ff0ac1344e7d181b11ddd0b061608f7a91bb23747ba81a71d5934364958f6e94df3af40d88f709307260c5374d0ba0963444c6e8d0b034a343a5eec4c306ca2f72684c279138d33ee15f82c507a609f492d825095332ae454c8aaf2dce2af2653ca81070229c22f6c69511ba17b24c1ca8114fa29c453d860d130531be1888a6e98cb02bc058965c98ab476c1df83d2945f28bcaff4c4b9f2241140d88eda85870acc1618664984b024408781a097fb193c9d64be78c9260125f0cbe11dee06cc0da8ea897c33b3c82e8f82950f0f7c0f94a5594aa2a1a5efc76b02e25362163c45708710ad615a82c697bb05dc99b4bdb8202581a5e9d61903e52f2e3468ca69787112c222912e977b05c4b0c4bb3a0e63cdc255906e808b012c02480451e792ec615c832e975f44f421f91389753416412f9044947b012c51e4a87950e3d940ad8f80974700dc01c80351d4511ce25e845708e52c6e04b84c0933f1bcc4cf47938b9a1e4a51cc0ed011e28e4a3b4801808e2c6a356c31130e511ce35684c1086f12f4239843688b703a4101880110061dc411a845a964b011c5924a5181ce29424c7c98f14a129560af8a54973b041c8fc4a45888209524c7c0eb1489001e0e5898e800b001c002803b0ee21eec054800d26b100163dd800497130ff4a174b25809601247f14b1b8092011478d4adb80a209ac0424aa5a0ae3d140e48fea953b3d3c83581c91ff52a4601b95b8950f05840af81571fb1271e02689c6948f035c523804d010905ae80e816b1dd5299e531914f088a44fa531c44f0882451a530c1d11a41297e138827706e129764dc919a948f291c52e80e501be3a7252eced301b23cda523c0e101d2036c74f45998b0216622f6c5ed148d29667ac81c91ff929560b281591ecd294e02680ed010927ae2f689ea94a3414c7c78f428d8309c413b83768d7f1b0431a86be949f3e84874901d1fd6524c8754a4d862e0c445d04a4b8c9a4b6a524c7730e225172523cf131eda07247b14a4581ba3cda521c05308a60212520c10903a2365251fc743237128f60228f2294731e740684a37a00a07247b0496f862e0c444b74a3582e2053a519c1e724dd15ee3ac857b0ad2053a4ebc9b713ad28c646b9431292928be1b284c2945b28b4517826504ae42a2517ca2d213a096c8644a2d84b2099c13190a2944f27b4232937085df0bbc13582488d671acc33245558e861552455c02f231d22664558898943f069c0d28eb08bdb1a542f68a1d8386071c792441f8956107a34ac6950bda2a9234acf291f9e075480844a59d66129474c454183c650ca004c5410a2a0024007869494331104251841e942b625c25384a31ead0a8615090d294273e947b5837f1f3119f633e8eea94232b6c41f8a9c83130d0c0c48acf0dee46a20c4c34303122b4439a833914222b0c31e8ac69423166c38586ff0dee15dc29c836117f906261a1818924822b020c4ca1106861bfc0c48a9b07c261220c4c3430dfe06241a1834526f20df411f873705aa094434e849f0d6a19ac18890c5214a0cbc50990bd094612acbe2923105b9284e1be841d0bf617dc9ca9219233e2b22508c6ff0f31283e83c81ad1f15283618b8b9c941726dc9174a098b7a16e431cc17901fa18e23d4c28d0b921a0433243cd8e120f321b1c72306c514ae087942c86bf11743a4874f06be1c3429587a8912b) (q (ReplayFast.packedGroup 6 0x4f349778653024a49042d886950122163c51c9379058e28f498f8001119e21cc5b38b3303260c445a683b321a5233e39c876b0e3a5c8a439c0ab248204942d89379058e1ce451c86be8d2b4904055873914721e4c50e80dd14ee4904055873914721e4c9bc82c7263e037450e869516660c443b8cd3d20ad1a5650a8d448a3f147c2c9859516e911165078d9e824b02ac3c9844525de194c39c93cd01ba1dac048819b2736049408e444581561e4c2df92410aee1214977864930ce4de4163873914724c7c06e87710ea2283c222869518dd1dc65078dbd0ee11e4e05580f502f6037410446bf942a6264c4b44c98e724c7c9778d670cb21bdc1e19848888b3554527441fa2363d2c8328faf1fee4464886844501b6107a1b8c3d507a60b141bb40dd81ba52cc05593790d6a4f3492092ef07be0b1cad8864903da1324b3f80f72d760cd413b82790f0a5234129800106e256c435f84890efe3b7c54c477f8efe445a35fca55147a299c88885df942a5c9407480df1e75132606e94b301564904ad881ed0bbe4bbc32987390ed61d2c08e84c90155177e05585df248211848e6857f01f20374a5995b103da4f341ef86bf14691dc63b88fc88eff3ebc0d990648ee3455c83c90e91eba40048aa9143088a039c20f46bf8156024497786530e724de43b581a100560474b0487230e9e33ec95445df81560374a5992412b6207b404892ef0ca64f341ef87390ed61dfc97780ab01ba52cc92095b103da024432993cd07be1ce43b5857d0afe068452c811d0e46379a092c74f255103762d985770156177c07a817b29664de42ad86b50e724f3492092ef239a077416385b72e86117406e8d67065e0cd456d827704f20afc391825314ce1afc8888a150ee2202c78b81ad1e5d03769bc80ab279a15dc92085b725de5d0c16381dd07be473439c85df0ed6049406e45259016323c2c98ca4824b05ec07a845d04de1d2c3a88db9142a2774af082750c5a1f04ba080290f2652141a7829f024a202c50981ad1fae407c1bf901681bb4f349bc9241058e07748e685770156177c6ab8d590a4a202c50a80dc90172b4c56f859115ad03765338f59227e3ff48a690e501ba107a3ccc0df01d63d123b8ca1501be284c01b8a3d142613344388d4d0ee11dfe38e976a824b049487446bf919e452c7ae900122aa450c53380df083d177ea5981e32c2256c2092d0c3207e3d748008125213114966ac8d57035a24d2264c091279a0f7c0d044a58b3616fa1ffd8a92fa50f8e7f0907b03aa3cea1d3c6d101350e261d992a886bf0f64954434d87aa4aa213ec0e301ca439206ac0d50f3108be1c4906484473b2450f8d7b1ef105f63bf83d282030f7c62e80d58f361bfc9ff40ab8ed61ce497786590ca615dc1a6872301560354c24894306860f0c08e8da913d503561a680d507361d440be92ef0e4602ac1a786530cb24c7c92093cd0e721dac35a81c107be37b44f5845d04460cbc1178481020108be3298a471a763564aa889350a4a04745ed81a08447550c118835e82032f842ef40d581564bbc1a6872306e21ad439c875526f2119413a86330bc627aa055c6b524824bbc2bb87390ca60d344f5845d1bda4c7c9bc80ab065e088c2bf91cd07aa250c1a183ff0a0a5d04015801f004a094406a822f13d20404b04422f90e60e6c117827c844702ac9e683df01af47341ea40ab8d6a490497785770e724f34329834d0e462f7c4f5845d1bda0d3c32c864926f24c7c163876b053e0f1c537830b176246dc1f18d670382373406b84eb01e205fc08e81a106aa021cba085610ba237a430587510672088c0c483a710824ab44508a110d7e088c52a8b25174636ac10187ff25ba1f4405584c9094a0b4c0948ea704be3a8a111ca4518962ea4689825f0446202c3dd80ab1e0d2ea679b8ba917663b4cb0e92c70445291652a8dab1a4629140d88ee306fe3bca522cf951f3229147df4d239d6e06c47b54ca789465892537c723059a0d9c11582310c661d521a6c34d0aee1ad497789eb0cb2192498f8739065e29bcaa18271066a37d4aec4a6fa4820d349e685770d6a4bbc4f5931f282647341e983df1aca4cfc9bc8c29176236b46f682c71b3e3b2450f8a1d14de3de40d88d891d8a3b0474d84ab167d14960f49338869b1ce4653984925de0d3432c86490a4a0b3c6f6931f279a07a444c85de994f0d3497786590c9214941678785248237b498f93cd07be329c99c8898994f37949e6434d994e4bbc32c86490a4a0b3c2bb89eb1b5a37b498f834d1a4606746cf434d9b5a4bbc32987390ed607b41aa97410e3e0d346f44ca7a5de19643248525059e1e149e6857713d636b46f6931f07be329c691cd311bd61ab2292d2ef0aee27ac292931f24824f346918d8ba39a0f4a691c7390ed60ebc1ef80d5005200946c5974093d7195c3248a510bdb16c424b4525a5de15dc6f68649279a4c7c6d685250902619c6148def07a617b469189ea8a4b15dc6d692ef1bda14946df8a1c9beb178c8c54def83da283c53b45258aee36b46df85249b5b1ce43b58171029e00b408c81171b5936fe9778653279a1ce43b583b307a61c746df83551bd25d02292d2ef296214942cf83d28a4b4bbc6f681ed2962194c32c8649279a1dac1d791cd14ee0f646a182cd0a4a522a6f6c5b30b6e52c26f5cf351e66) (ReplayFast.packedGroup 6 0x31146fa8df710c232ba622c68d1bea37dc640980d188a1c445e48def199137de2ca88f09beb324c39a81850cd61a34916937311e61b7caba4def8462628a622cc810e2a1c449878c449bd717144c44de991c253b2464d21911925cfa51ad7d123e628d2395c67f0e55379e204860d14713796354973a882713f42094de18d26576a395c4190e56463a6eec0df2d2651626ebc44f2e4916162c281a90b19373610b91849b934604bbf49f98e2a27e26dfc409147136f639d871f2a0135ae6b58dd09abf357c6e14db98d4a0c8cb834d8d9f5e36348324db59e5a415a6d9c24529a136b63c883d89b571e9447594ec9a873bec6a191169b474ac447694ec9a4f37546b781b11a4d232e46581ec935f26bc8204d9f87da38c26cec7511f51362607b82bb31bd361681390651b1a06a47d78529222d2f4e5e981f09af700bcb0d4657a1ea3fe41bf90b48c9f193c32b86cc8cbf195432f84c09aef55649464d618cd650f250aca1521b50dc61b88d61130d35b680681d11fb535a6555931f296d3596a7693f116e522ae041807f1ac9083e455820e9acf407c1f6901c9acb26aca4b4d579aca355cb544d658d461304b548621086d357622f826e9ab305740b181691ecd1fb606780292c811d363a696388c3b18743f695f09aaf116425e4d51820a36526a6d2e928b13516312873b08524dc26a1c1b520c91ea635887a89a7b19441814d3b8cd61a3443d4bb18ce621ea3c8c39d176109861308790851f0a3c0184d398e42104a1b6c22506d907166d98dd5038a352a69bcfcb1e1e06c483d4d2fa0823c3c0d58fca89db02c42768bb29a4b4584bf74d199a323e2476a81ab2021348e7828fc1035640d268ccd191eee069c7574d198362069476245f1a28a45642f890c4889712dca58443f80ca112c21f8e6a976719e45d9463d8e6a0cec31e4d138b4e33ee8b490a70c7e23cc8d14ca1809a014c25e4c8f864a0c9c0424c6f87aa3176194832b0109312e1ef953297bf1cd4a394bdda4be32825edc59111e12f0e0f983b303d92ecea6486d293134e24337898911d12ec61cd808491e349443ba88e124ee457c4784ba9871e1b925d1d26918392e7e1bb83d8964b486c1754a99809a354217bc2f7243929be335923929d92966335967b29d929567da8f01035640aa33ec67d1f41293e7a78ffb039e40aa43bc08d10ed2926223825485a30b4486d4a1f97863e824e8c7fd0ffe1f6c96e96010285188e08486228d2b287c6e443e387c61a544e845eb81b617aa43bc0e910ed103e220840e948f05d4c72441fa746107a290c5211a3129161359244947b1d94be04a398cde2922311c1590c4514662d18518847306c411c4a3782ae532a51ac6a3309d109637e8424945b1cf4a0742e98c5a0ba2230c0471b3900fe230803e881f03942074a1f9ca6071c6d345dd9ada17746e94a159aee4492509c1a9034e34924ecc9d9033928460f9971f022a00c24f5c0e701d2438a4f0c7770e2660020fac4bd0a8e07d24c7cfcb131e43fa189c31321b527663b693d68c3b023430e498f86a6426a4c3c46d2cb9260e8a694af21d5202e4c18d568a4b202c29285970b2a322a4c1cd59036e357249acafb130e2bc2467c40900ca0bf417c974a90e748b49198d1a8f9717342e5865b0ca656f23c9d88f2bc5177e0af812a8bbb06cc0d28db089a30c4418b8b9e863f0c8418f80848993037c06c8f04897f12fc7c18d371f5512fe6c29061034a408a248c491097e40440d68f88897f27840d98f76892340f47e381a520ed11cead38dd488b70ef45ee864d0cbe124a222ce430352368a20fc26904a20d141b9437188da12fc249433593b2375a174c22d0bb9087610e8d39038e072c7ea421da01e3f740e8907681bb03748098fe103a241ea092c0f326a503766ee81c3038e400a055ced720f23c340d3903e808b4bbc02286530e721dac2bb8990808b490406e93a70156037420f82e90e724bbc3298bdf0e9e05c40a7876b29b634bc0158025022e04642fe8125091a0dc4ad886b50b624de41638251008a111407b80b3288e0cbc19a84d1053e094c10e8a6720ca177c6c68de0888b03741b880ab2b624de41638171083e0ba40a7802b04a201140e0873925de194c5ef874f0ed6536c092848d1a5e16c46ac898f1a76350c516803702be116a20fc5b302490dc6a5993a685d34c4c9d38bbd2ffd049609280dd02e202ac3b586b50e724f3498f92ef029e34bc3e586530056009408c811717be47ec2fe87210e9e511c6d697430b6e552c14f8a0f043b425485890f31f5e0874813412581ba05c4055876b0e724bbc0a786490ca600b408c811729ae619c2fe87210e9e5d04ba185b7274e059c1b892a881bb02ac22284910d6a049423f82e90f964bbc329873926f2122406e95c708e60b1c24687930ed61324467841e899302ac35a812501ba13222efc5df1a890ba698982e92cdd1a560e681cb1e4d111605581250f26490422286952cfe1ce451c8bae8d2b490439c8a39143911160558125088a59fc35a869508c215fc977864930ce4c7c39c80f70f2603749bc83351ad2297c38f877f1305111605592410e7228e43c980dd0889132698f80f7065e0afc26446958f2616fa092d24101561ce451c92ef0ca61e4c06e876b024a16c434a88cf146e21ca467c0911b6921ce05580dd0e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2112142cdf700060f6c2ca8c33276e239c47092f122be624cb6b823b305a3262009c0170006176c2108c9d00262f442ca986b0ce63064140830d08d61d9440d968f147a4f1466c965119bd004e0018c9d08d602ec2ca83c70e5a5d440bf8a29144a306466c85c50cde4e2400c88e911c2240c93b8289050a162c27984f709f2250c0098883196a30642bb873b0aba093c66f823f215d189e34b93be884337dc60284210c0e2ee22edc0170b2a1d944dd86271886327460c846b0d3a176c5e88673268e0c3414088e9147a204466f983719b1176e38a8a2b0b2a1d9434493c9271218dc66c803d0e3e18a417494f9042e176c3218cb50e6261149d246898eca239c41592f1284232d42bb87210d12337c2e389f906760e3cba449f98dc645ea313c0171376310c60c8ce3294e239c41585952842189a107c71f041d26ee00b85951bee30cc60289898e2a450200bc017199d241e1e39118914b4e144524017802e3342452c32f21b521062bb8840893313a433c8498802f000c4528989002e241cb8c8cae802f322cb8c88e122be5b5c651801717b926266498699131222ac47b88f311421e8c3b98bc919924c443058629248633324c4c72d115623cca9f8cc8920f1a64a9548a5914a3342455c69924cd2296649869918761c5439a96cf11fa4dcc6668caf0cde53e4664484587b6441a303c73529cd10866fb93850e5a0f6c6028c950d361082134c50504d2100c303484194761dcc3bb8ced0b1e461420c82290a6e518409989d68fe32e845eb83ad29ee59e2210c73508411616235838f067622ec5d488f511e620ac92785850dba0d5c0d981a52d89089e39085770b36461420c8226852b0e3c19d946906ae085c090859b052a461429b8cdf19b21024a7146278cd632d42bb8721276e23a4450973f0c164c4466c860d19be1cec3ac838d2da1180e3558602852b1cec355829514150d6e09398088007473400140c3a8ea1af405184693095000e001835b18d1000e00192410185112e0d790208853419477d81a7204d030e00197450185090e358873b2f26090a1b8c22b06ed0b96391884484db56fc11142438d623514122892c81933c0489481b71f69030e00184d700060d6c06187f104860f94064824f182e4ebc66e40c9840e32842d9857d13861f4c13680c903b6261c8f993210896521417482e5030a40a42c98cb285cb241c60f426dacae0dc2121c0c312ba305c14383e517a602d466e823f0d2e0b94c2a88208187135c17786a90e765e4c0618243125a189cafd826d0eb50bbe35484290c4a180a121c0c3040e1aa439d97930b66270c31382432bf6180c452916708da5d34064965c81871704354873b2f2615fc1f28bd30186270c31382432bf60bbc13687550e460f4c95442438e76189c12195fa8fe35d143f84245848a189cb9d47f18b3649fc26b85770e421f4c2dd88410fe2305a420c205040e1aa439d974d26420f940ef81db085210b44dd862711561d623f8c9070fe23414bbb8cff1a0e210445089108fe30a1c61387f0920f33e46758cf5025e33c23f8cf972d850d6e001924100061f4c1ad44dd8fe2137c06596a7194225746ab84dd191d1fc626f8ca112ba15dc28e934913de1fc23e9c6a309b619e426f8ca112ba5374a9a435b86b6338c1ad87d318d522ceb3c83112f8a21ee22783f507e203a40ff83932e491f4e1ad87d2908b1e443ab47d38cd627e4668478b898e12f22b1c16f29b10d6e001856318ce5d141ad45638ac6000a321c9c30ea5158e335864318c6158cb6b46438c861ba6b7c88e08c8719ac3c09745133111be26b84a4880f15dc9a7400380062aac001846f080e1e2c6724407880e1ba463544078fa6190c0c28a2b193a0cfc20383251969190e3e98cd0864b15dc352867909d231ec321956d064a24b23e9c4ef19261a6439a8971199253e443d446f88de31a42378ce5199e06149608c9b182e11ac42287d288df000c2378c6b08de1ba66318df718a511be4598c19193a33441438595030a1ba42378989196a53e466c48b3920e1a6445981850b4645f2459c8b31821241e64984ef8b2a228a060c4a9048a4d8c344857f138613bc64780c11aed2176420983e8007000c4838c6919c252cc9bc8cdd10ba305a483c003120e319c6298c630b2a1a3c335804529664de41538bf906fa093c4748311047e1cdc9568a59218a128c2fb4907a9664de4000890706b733341ad8c14920f19ac483885d182227e6bbf920d054d241e6658595142e064c609458d80ce5dfa001cc450006338c6728c6b193a337c3358cd10b2a06142358019196a1c842bb866b08d6006465a94ed11d2238440492770b1613cc36e859b0a6a102420c94e319b1000e62280031936338466e92c118d24a8c667846b030a23dc4798809249e241cbcb858d0b1e32cc27986dd0e4215dc29a84090832538c66b4003988a000c6338c5318c619ac92a40038006333464c8cdb0b2a168c48387a511f24a8a001cbcb1bea1ccc001887b9bd237dc47e8cae800719ac39985c7000637dcbf8887b1d0a27e45e48cc9230e30ea001c003192537d66658df7192d37a647e8c88800716540014c45988a31ac6688ce519c637262ca8de923325dfa622cc450f17333c9608c9b0d3231a439a8dc90f1531166228ccd1bee3262622c66b188a318c92a8c52988b) (ReplayFast.packedGroup 6 0x49f42a885c1055b1d0c15645f79f0a436a2f3c56d1e29176e32892e28bab0d4c86545898e8610d22c2d5572b3207b22c1c55100a6274a284c49d2e861e4cba645058dde1bd42a944f981be129ca2c44f7893a26dc63244ddaaae1cf419c44db828e0e7a217c5450a1110aeb8f82ff042a2844215842f08021aca216d3e923fe0bfa066c0cd1aea273a20fd68b1a410ce693e813a864b63ac4d5430f889a133496a8d9a85df5aec522821485bf53044e9814903410b0616090ee85bb1cd4979926685833fcc1bf90ac828b55ec97c94412ae25de209dd2f9027651040a242a9aa92530214ac53b0bf617a2144c1010005090e1219026850b01ec456426b82e657fa121cd811f5d08fe2ea8616802f0b1c00b41a7a39a004a0d1cccd0b463262060c0c1034606d40d48eba8347406c0d38ee88183402c82a81af1d9902d61868bcc814b23741d988ee802700549208012802b004c3e980030026005411f80c104d602d41218001174a305c40c873519c2127c91588f711f6206c41292ad11421e9cbd181a30cda295cc3b897925321af413380a503fe375a0d1c1a317c5090e060826b0d521cec60b8ce1179e5b5c9dc88f6816b000c0098015047e03041358ba5065e1c8c6838c2f17d60a0405a8d0511861e34411882119fe486440b867f107e179c18740b58006004c00a823f1a0e2fac33682810d2229ac5348a6501761c8c24f86a905de1cec4a182431c26436470790cd19f2135cba684db21aa02d4af187912cda3b9c8638821014a0e541c98817117e5c941878583089a085c80c90d7084a19d2121c73b0d5202ec3b684d72e9a4c84af181e303d210b4252892b23ee1412060d3850e5a03041ed8243182e206439a922b11ee4ab43968ce119ba5b6466b42439a0e33fc6828c2f2e6219a446496d8847f000c00a8013047e090c26f84dd0bc23284160970e8487004c00182890026000c16e832505be165419c423f802a004c3e980030512000c11f82430b2a0a5460c832f2e36434c47488ed10361e9c5e8867305020aa49d088a507ea0e341d981a71acd090e197971b17b233dc61086730502229486983b3203a090cb8c8841197d090e47488ed10361e9cb7a423f80064e141e3872d2ea203040f381e9083e00044008243216230646118285047e340a121ccf704863082160d75114020b02135c3db019648941358522864b0c9460a43398642181c5e64321aa5a53b216fc69b199a0b7c39a922b29ce23dc5ea8825255a22840d142df999a1aa439d869b0cd60b7cb8c86010ee61b6491594e711ee2f0445087f085bf23a49dc8bc885bb4e1439683db01821cd440c82dd2456165447987a3271253b466a42dda70a0f6c06088190e5a48ac47b88f3104a4ab445087a30ee633a460d81a319cd03062e580c085831a8c92e428987b6032c9128523270a09ae8ad826b18fe2f4a142c595093e53b447488ed11421e9c459424399e633b43b9923712210306354925c802b005400980c10fa63382060c015018231020d1c311047e0b7416f85f7016a18ec20e878b0d79030600a8003002633940608f9700021a3424f81c114423374aed81a306160a12060cce50b961aa439d80c104860304672868d2d9a305a0d1c68b071e0cec1888647047e184c30892e52e0a20dc9788289104a213416e83ef040207fc0d14285a44a305a121cbf12dae23dc9dc925d175500ce2be89de802b004c3e982850026000c1218339002a13dc912830b187e378466d40158672165400980030eda1a3427c8015052e0f6c06592250a461ac418588ff04d645ac99d83d90582296419084c71386257425e933f00661d6a27cc59508462fb461e873330ea53b219cc5950026000c0608339187e262460a40c18d521cecbc980c08673004c21189b30e6a0ce2121cccd00260a1421197450e6a26d41218bee850b004cba280130fa60a1467144f789ee165460a8c3f19b61c5439997e489ef2e8c47a92f1183a311c3768cee8673090c192d52d1331090e335849f24d223dc47a88fb2d9e228497887a70dbe0e2c18897c510f65cfa060c5d307b6032c2918243048e03040f8428598860e0460c40c1832e28442168a5c8027000c0b38012802f4ae421d40138026339400b800300260f6c960912a802f004c00b8003064a339419c80c1050910862bb85b88183164c0608cb2850b0ce4c0d92c11936305c2108bcf050a19c45ef8cd709ea53e4659442188d65d440bf8bdf0b121b8c3d288f928510ce69608c9b182e338423583110e6a241c5e7832f0cda38848b84325802633940098017193631049608584850b0a042358765050a1b8c373916f303d0a16235876525ee51cc44686e12429030627484068027005c0018013050a03042ca83432e1a32741ed938517a20ce4671817f08d619cc00c8cb514560c9219cc17f08d619cc00c8cb50d1e53b418b88e114b249dc2638589094e166c7ae81db0b7d0a56a7688cd17d103060018df707b64e142ca8bb9119a23848af96d71932277439180c124be325a142c00300260f6c14b80170b2a0a1414a83c107b205fc99d95490672310c64e8bd108d619cc1c78019130a32d43958cd8852b000c0098285193a310c14a899d19c50a5638a8a2b07b6174c00a868f0cd6529c47488e7101222844159421196a15dc14a42858006004c00b828507b2)) (q (ReplayFast.packedGroup 6 0x166cadf805d043237c412a8e0680ab194c32580f70ce9002600492630ca6172432585cb047e384402a885b0da602ec9a04055815a1c1c03284090eba1c248e28054847f376c03298e11d0508666a386c28363019422384491ce100260328e83089200440328e831cf235cc0048d2a815b473437986fb0eae02b403284090cb6192c35b849680ab0044032803b08121724741957f1bb637c46b9844902c62acc48d8ae700aa086496840ad8de61bec3ab87530022194c2e4864b0b961b4c9a0843d26a202b40d8834f06d20d9c125806508123a0cabf8e791c4635cc0b180eb0d522a420d8c6530c961b4c37d86f30ea61acc3ab40bb887a004403284091d0655fc6b989ff1b25004603284090cb6192c00881b1017616cc24d40bb817606c42bb8d1f00220194204865b0c9617b429c41ff8ea628243ab41b183621bec2e485cb0de61d4c3ab81c9a57a13a49a041b18b7202ec37d86f30b821d5c0e281b10c961bcc2ce8d82838b1bcc37d87570ea61c1c6c881ff0a9d06c62e086f30df61d5c32992ef039102ee00880650812196c325849b00221bec329864b038a15b42d985b10f2a0c943e580bb1a4e06c4366823f034506c60e280110b660c943a881b11c6d08fe0d88d98838b071403284090022196c32585b5092d07fe9a889fa83931d4c00a81790ca6192c34491d2838b170400883250e0e0194204875d0df6172432585cb0de61d4c3ab92bd1a2e4d0475f84f12cea565437d86f30ea61d5c13d81c50f220b6c4f941c5939a0f6201fc3670599004603284090cb61a6c2bb857f002204dc01281c5007e03d42db965c807f071434d85770afe004437986fb1a3e1554a20857d08e634b407c803f0f22072470c41c58de61bec34d85770022347cadf85cb0b9a15b4a7986530b6616c43ca87cb017646a400a9477143a1b145b04011838a1a6c1de849108ee565414f85cb0b9a15b4a798e112b1601742be857f00ca00ec37d86530de64bbc2df8015116e605c4f482532afa1d5421f83351cb609cc6f8801111721eac11f81ff2a9d00468dd885700210ef60e2869b00ca10242db83bc892335ac24881c98aee15b403284090ca6192c97798670176005428c92970a4907162e585cd0d3615b4a79857d0afe1bec329864b0de616cc2d887950f9602ec0e28e112352005445b94770d8a358ca5d8d4f03462d946ea8d4b0392363a0e2c6fb0d36194c3ca80bb0ada16c43e585b30b961734a79864b0de6357c8d4801528ee352436285cf0d9a1d5445787bd034607145b245cf8d361bcc8d485b31abe1d442e746c59bc614646a545cf9c6e0afc2e746c39b9e05746bc45cf8e1217242e79881173d1a6e37d86530e0e1bcc97787530eae09ec34d80f502f247344d3854f002a474a34dc5c109121a6a35bc6530c9602cc07b88af057e0074ab68dac8d6717242e598eb26811aa612e82571bbd1a6e37d86530b92172c37987530b861d5c2318d171b4114e629c8d111ba206bc6cb4689ae4e19d636998bc8ce31ac43624611857654622aac01f00d604da222c4451b8906c66ed8d73034a06c46db967f1a5514e65098daf036a343a299d431146d136e36186c6897326b429c447780ca1024b9a83bc885706ac7b543b1a5f214cc99b42c997ce0b245fe9221046d0c96ada8dc285bf42dc6b88ffa856b009c11942ad8a2a218a14ed1e50869090e2188554819b069c15680cd02f2090cab48a2c8487069c39e82ad019a05e414e856d040e0a64027814903c207640ef95691396398437b83bf04850a760d382ad0cea137439e80cd02f203d42b6829903c2076499f95691cc21bd437b871f0a9e0efcaa983d30c2216d436a90d32222446c81397e10d6e5bb214cc73d0aa214142a98053122e15620f8c29d0789067e4ad83f90bd2116400d40cd819a051e2b681a6819b069c15680cd04ee136c2a880530b8203fc22a80850b7a141439e87530aa61b2c2809413090e11dc2388298819b16f42cf81f10b7a17040d3873d0d12051c0f4809703ca160c0cf958705be552406683d8828f07c42de85c1034e0ab426e86891132342c29f83d307b20a44066814703d655a41e286f71cc10336026873d0a0a15442a98e610a02033423b84b9056907c62de859f0b7a17040d382ad09ba1cf434481f1076205240a381e7050a55a402c83252a66398493186f10dea1bdc2a78671032e13a4243842b076e08ba1d8c5bd0b821cf42828551033e154c0f995871cc21404238848708ee4404be541f18b7a17040d382ad09ba1a2444c81f111960f4c1ec82730762121c166467592b619d41fc46979f6606c483446898b8212242de4675828e55a2338c3d3045d090e1e98e4b04d6090a323c6a5191e52ea156c2ad0c26069a321c3b3079d184e39e856d27d90ab60d382ad0c26013c0a3856d103e1d6c13c89db08b224b4c3c46178dee2692309c5e7034d0ab60d382ad0e7a15b42f3875703b2078437b83bf07a6441a308cfa7204206b48814589a22e3bec0db8fae8b0b409c7d781ad222d0ab695482ad18520c4a156c1a725520f4c156856d30f216f419cc48904450ab615695992a82166c2de42adaaae0ce437f970d2aae0ab430881ec86ab122411742df86aa5c7cc3d81f30aa20b7c25a84550b110ab6aab92f90b0a510409d9507055a15420d9cfa120ae06cc87446118ace) (q (ReplayFast.packedGroup 6 0x1204b6f97ad2ac61d6c9a68bae87631ce4c24423981fe35a2111cca9062230220a2c5c1047204ec98f930b25de19649e68aab0e724de43b5859b09d613942448d6905ca05141d8983d0aba088a1d8c6890c7a1a3c1114145828a0ec438f807f0c6624ea347d39b2b3235f469886ad16f518f631e8a1c8d132654a98815102a61d6c2fe95628c7b4e6c5198bae8473490409dc13b04722c0c31e85c1002a033427584e50d6d18f611c813b160618f411c813b0b822e140fc84d7194a16a483d463d847204ec67c42398b8213a411c45cb8a32324a1a0d30b05fa1b4211cc13b0b82163c1a0859b091208e42e58ae4847313ac27286b7019a137426b863d044608bc11c939b109e0c845c1463d819a33dc6249333170d157608a92bb26964a1a243c23925760f8a1a0c13b0b82135c578858f002a1aa45c396710dd908e6079932482770d0409d8b170b822be424084d709d613942448adf0b461a2411c413b8b8213a41a085c1098e163c359859b0902135c27584e5090e1224347873d0d6e04ec11c85a315a618f45584239a0f6454c7878fcb26b6157411c887e8d1f2bbc58a8ae10e2619ac34786e32cfa23a44738a97114220ac35e97c506162ab414682cd042e51a435b8abe833f0fe477e827b033d1ace1a085c10b1e166c26b89350dce2bbc58a8a5b15c11a6e1888a588683170427484e509d6135c2cd83410de61224359869b112a1cf435b813b1a6d22562d385a316cd1a6e5cd8cad03f21a6a359c58f0d66339226dc183030a2d6a004c00909b50ec600483b0885f0024217426b801209aa2b1c0090ac50db6004836c858700241614891801228ba446c00913b1220e0048aa4874f00241d3487b80122e22431c00929b10d8e00483628da3002436848578012280a157c009055d01d6004807480ef002403b4845801258ca420c00912e520de004899a884b002421244c38012130a40ec0091039208e004899090330024c204817801261a2069c00901a5204600497e28bf300242fc480180125f523fcc00929a51fc600496828fa700244a140938012024a258c00909610bae00482ea8f970024af6411d801204723dec0092c0904e600481388a9700242a546d780121b5a3dac00929ad1eae00494d48f270024a17478d80124f9a3c5c00929b51d36004948a8e570024a4f409b8012026a38dc00923ed1c3600490928e13002491747078012478a332c0090cc91bee004870c8d37169483d46898d6e137233ac66b29f50d061a085c109d2139427586f30912163c33a869a8683170424484e909ca13ac26b859b0b1e0d0437984f1033a1a241e9902511321374b3846898d6e59c4344434186821bce06680150d6f1cf417243418912163c1a086758e7a0b9426e8223045e4e6c9134341ace20d0433a8b7716d2296c5cc46758cea22443d287f911d61ada1a0c7230f221d5c3ad873b068214f47d446f183065eda377d28725e91bb60fc907a8c9700243b687211dfa1c6c4ad45cb960a192c9f888e122be1bb453c92690af25d142e546eda732497c56b8aff279e2bc2373caf731562b52371d81316291b862d1975725fd1b4e65d87b518151b3ebad94ec8af7060c2bd46cbb14e5f3a0f8c723068607c2363ccb71d0a32e2362c3432716531c49b46c38cf254f235bd4ed27f253f2359cce1002a2df434683bd030632cc9f091972e111aa634d832119991a6e1908b7b0d2f169c8d54689a35a2dfc33a87a511d60a9c33593ab190919d60c197b11969196e34686931a01194e0c18b4a8c97228c563443f88e610fc54146098ca2196436645ed8d825c421dec3bd19c9173e98c86d90dbe55da2e6c1832ec231ca2e5c8ab15ad10fe21f8a768b93228ca25457baf6e1fec0eb4571adbe2c6a2acc65913420f0229cc711286d1486346962129d91426021889e89fb4c5cbdb44f18306279a276c8a31599126e390876b0e724f7c1518491801205d49ae874c88ef00243b68943266d11ce57d843f8b4e2bc2208d25b0af103c600480f116490ef62d38cce866b35b40e381cb1fa50c9638997ec85b71a5c77f42d99f5e445483290272b52442a139c3eb1a7d067e0cf8efc84c3135c28442278d0e089a125c4fd1a71091619584ec80cb0204032423f8d22481a02ac57100a9086637a852083ff1aac12241c980fe18220e2c7210af506c601c8260815b1bd42ac408381ca264a032c083144d01760db889480ab141448b401183be4f0a004c011001216dc208805d002301546c8801112450156004805500ca1bec37981fe80ab16dc02a4065801216d402ac41100ba1bcc37d875700121bec3798753038a194c977865b001227ec9a884bb00a901762d980099c92002403284090cb6192c056805d036205dc694953b057e15dc6bf41b180ba02b4004806508121bec379899f1a5a34a468b875509d222ba02ec0090df61bcc2bb805d03620b6400441b1a5c21d5202ec0090aee02b42b680110ca6017497782d900ca194c32586cf09ae24d47438e8f1ade145cabc40bb8206053a02ac01100a902b600485b100bb002432980110df615b43ca87cb00ab24d474840098df61bcc3ab80090df617242e586f303921d4a004c6fb0de61d5c03284090cb6192c24b800902ea1bec37987530b86015402e859b1afd017600485c30df61bcc3a98a4704960d3cad981b1053e) (ReplayFast.packedGroup 6 0x266c0c84e90c9e014424c8679092601bc0118099291a108420d409980d601b40378d88807b6064274864f00a2126433c84930b8615fc2bb857d013201b401197411b1200f204cd81909d201442e1857f0afa317432784990cf2124c2bb80f7138609c4a46841b0052552a028c0990eb6014403581790201014604c875b303201447308723267d0146c0c809909d21a6c195875b0b3619e436686a50c9e54d494886c3239a1ad42e091d30026014462e80d10eb647cc21d95d3092e00b415f82bb026e0b6c840933e85b75dcc1f28d0c81a310f449a875b23a60a7c233848d065a0b6c06881e3010e448ca048efe865b2e9c17bc93522550b6e0e0875b267e5d441f28eff11aa52047a6405180a2014c17b40998afa15fc2b6859b09d219e436686a5303254d494886c3239a0b6c07b8adb065a2be400a831314463174b4a855901310cb62d9856d058e075c2aa82f7002a0c4c45b89ae85b716cca9a84e90d8615b4163857d0b3619e436686a530324a448e694c905b6075c036802300a201a42aa841b065a00f415c869f05ef24cc49a85f085b716cc2b684e90cf21b34c0c95352522473457c801505ee0b6cb0593c3143a2df216dd53509d24a442b691cd15f2005418985b30d3e34649cd82da8d3f005418989768d37606433c86cd0d4a1704c5693228d1f1d6cc5685c28d1315b4a1c46778a26157a105c28904151196232808504f66132323c56d0b7918f683296fb204e49bc5d746378f6a1ee2310c56d0089180608085bc8bbf11049ba87e28a6714cc46b45cb809e401a2ddd34b2f41157639e87d28a3b576c1c796d706360b7447d89010f4e5dd228cd19922be168c3c74287850e45dc36d86df12062172286c3c90199087e3889884841712a400a41418e6a1d8438a833b071e13c428c93770ee618043ba86350c6e48ac16e88f511f6050441592f125da1e9ca34835731265b2c8ca825d0416087c28694830bbd146639a88e711c223b4978915f0f4e501445d81cb232913c61c787152bb60fc431a915d109513b608085ba89d70774ba84359a2fe1e8c1ac983e89371cf439084fb0df50c1e18386770ed246a43c2859f18f61c9440c892e852b2a8c550829509d62ab214ad5152a0a2aa43358a9b067e53c4a8a860111ce2a6ca8a94f115420a5454f84f509363204556449b95361d9ca78920f0d4e4ef4553429589f613ac556849b24824de414a44eb95365454a788c8089cb128490a425b84b60b4c5cc44a9819a1a7c00144358b36135c236870509825a9c8f286550cb221ecba1428f85260a3a202c15d020a235c28995ce877707b40f783e101a10ee659e831117310d8e4d48ad109e231d21a6cd9d0da90c8635184c085a70b4c671425b85a62dea0ebc1010aee15b40eb804504b61dbc009858f15f64c743898ae284b704042b681d7008a096c2c7832116fe2bec66881f927a9075e00081010ada1dbc0eb801315ed075e2bb856d0b1e0d34920931f1962333457b8b7b182a32640eb87fb2f150d366718ccd19621cd49bf8b7a85a7169c66642aba25641ac0e58ffa84b70004080856d0ede163c155801304b6011457b425b84b613b458a42ab87620004080856d05a6163c190810107ce15b49d382ab16fd0b4e1f393a716f60aae0ce8d5a84b70c8457d4001800212a43cf86210e7604042d8856d0afa15fca9e86d50cf60aac64797d704925a9c6bd409987d20f548824001820215fc2be857706c6317400085e12e1d0006080857f0afa0d8c62e8c8f069a15b43b7800104b62f4cbf480992c320f0212dc56d15560106189912a801304740cd4001820215b4163857f0afa0d8c62e8c8f23660d3455585770b620004269876f07d607040098935001239bc020874920f617c48ac90c521fe299c8a680e902ca24c412d82d280831dbc020872307b24462020cd6315320104431875529920a140f687d3032a36a2004c74b086a0ee41dd81950e9a101400444358e8a342443181ec86c704042bf85770b621dbc39383630b621b542b68751155610d41898fa8890f50444464435802624d47d44313ace20c4c2e543638a3a5c3a1a6c101155615fc2be85770b621dbc33c8647048a31bc1f29106848b19e426986d50bb61c9c3a8874513de0d340588245059e0b343e0836307a50c4eb3885190b4e2d8216cc67b0e0d09b609f82dc8473064c605420f8726096c484416f8e7a273c3e94145949a5e2209dc311141904062cf8100824b469449b94248203170409d9379024a040439c93cd028a60f42cd81e72b7e120427584e505ca0f4c16c41458b8204ec97786590c920494a5982390e7205142c7810124821dac550859b090213ac272848905ca0f4c6be820f15f22b545788ac51bd62bca0a2c5c102764de409281012482000c3a095330b36139424497d903ce09b2080d4b307be312c080961124ea065cb448a8717a605bca098312824b04941d8813a824b04ec555858f0b8204ec0a28125098e4de490883a11536121c06e876b0e72490434484e5086a4adc0b7881e886b10d4377802d2695121e5408a7d14fe1a2c34d4125833a05142e0813b24220494243950524de0f8c53b44878b8204ec0a2921109124f34977823907662f9c2438a7f0d5a434a243c5c102764bbc9e683b3091208e45f386490e724904908812526f2121c040807905ca)))) (q (q (ReplayFast.packedGroup 6 0x43b4316963481e35b4c7d0800f21ca16cc87590e701e23d140ea88d70fc2219cb4f40f1ada63e848728e25108a5984775849f04fa055c18740bf881202fc07898650b663552078c0bf1f42055c00790e51c4a036407888451dd609f402e90e90b6636ec87340f1801e439406c84471e8a1e64266887110da21643e1840d001a02f40ea90ea81b3127cb308f45094e43aa067c1b7282a595205fd0eb2da6141c00790e5088e06d47a2879903aa129c4b5400f81fa16dc2da90eb21ce43a40ae80cf21be144422480bf1f42047c6ca800f0a99033e87585b721ce16d48748e25039a0ff406c8fa10a26524c05f901d08a212148768eeb090611c40db85f9080a07040ea80cf1e8903660e683fd0b6e439c87585b501fa04fc0b98a4301b206d43db9641203a052c3a18a4124fa1144aa9861f21d9036687585b721ce05742da90e91e8a036480e8581306606bc07840d9839a03f40b98a4304a60ff402985b50b6e439c71296d3021e618c28384851dd600d406c846108a243b450484832c26357423885f90062278c10a8373076e06820e6d0eb0b6e439c0ae85b521d203f48708443017e3e8408f81cd2da606d42838f451b2a157c255800f319a21f20e6c0fd21d616dc87385b521d2438422180bf1f42047c09f8551203a16040918b7915e212a429341b5821e076ca15411f8382482205fce250a260414aeb811f2aaa40740ea81b71e8a21147754087a0ae02cc2df80bf203a042482b809521d243ac2c080871dd6001c0458d52810f43a480e90eb0b02415c04a8086836707bc0f681b32b61021e87581591c4a188cb2387eb0fca3d1404388470b56127cb4490db03670be417e872a835709f40d7808b28f602a20a5c50721d2439c28890df029656fc7f590eb0b7a16e4b698485203a3bac0ccc581035e022cc46414b8382052c9e18fea829702cc82b96d3203a0744875411f8a263542068d01d017f02fc08f80d11f4215dcba940d1817e034404a80b3099e3fac03990da81a3034486d411f83ee16f2078c4851dd503461a790eb017e01cc7f591d71f4202cc14288d7017e01cc7f58fa102be02548748e250fba1f6c3e887fd292a17ac0038d551e8a3bac46795ea817f02fc16881f7069e4aa43218d1d185102fe16881f725524e6c16881f725520ecc8658165012a02cc0f481e71e8a3fac87585eb0ffa1ffc3e881291f4202fc9bc94b303ce3fac1d9837f214a530412840bf8f860f9416a8959184a3baa04ac1f7036643a40d4901d21a602540da8eeb05a20ecc61240b381663fac0e590ea8167070487581cd038e3d1480e90db022a4d2c04b81f707120662049ce2527861eac50f408982f2432c0b68feb02f6439c0b98fa100fe03d47a2808921ca16d487490eb0a26075429988d706a61f7484587d10165022603f816d02f605cc0bc815501ea439c7d080890a26619424690e8811311343cc90cb1fd602248458093016728dc1a790d323920b1415a40938fb222144ea4089820a52741a9986080ef043c020c0912cbe4e140d0403d84f6269a019cb6d028230da011c6c71979000627480330c6218bc01e80010ada61e42e5892c800300f401180330c5e18c431484e9239a004c020857f0aee1d143a587511246270c4968d63016231ec00097430f8209143e9835e808313a4491892d0b8100f601984e9007a1d142e084d3004600cc555803d0e7a01443a384e90d86473402040518cf211b435192fb01260b0caa54041a86a03d427480412cbe0222020c3131b72026201ec04109d217040288041006618bc31884e90d86134c281803c80a32aac01184e90cf2134c028847f0f560c841898077033a204404cc3eb225501de02084e900a22aac26985c1286a008c07a87ab08fe0c8418980330d8647348df817900ee0226386938304e6602c1f582c080ef36e4c0583eb0cad014627485b90083008c01986310c5e15fc3a5856d155613a402096351ac64bec189834c8083008c01986310c5e15fc529856d09d24a6c4ee80530d7d008e2748407006618bc31884e90d86134c028808915560264011892d0a060fac020803d900a01dc0b6814b2686207a011c0330c524734274805115560264011806b2536172cb168bb3007a0054b93403d8b961554029804d126a247401e8914813313a42e0408995561a9463d832700a200cc27485c101120a642e5816d13dd02260198629125e2674b87805109d217043528c7b064e0b5431786310d8619e48e684d30d6a10e404c8013062603c4b9391d3286a05540b980b307aa0f6414b881104260c2423d83b31a46230426480891dc23bc41bf8eb481130224068844d09aa21c443692eb0f86159401e80be81a33f140d590388167444c77c910f1e9203646f94099926a10e404c8923125902660788f0f228a45342078f5e80a300cc314892f09d21b0c8e684d30ada1d143a585b310464a2451a800100261a7c18984871a3100068e68af91246000201ec11f11c614547ad4033807a6064274864f00a2126407b867909261b3435280990166523401980d10652270c616875a81a35ac43478577083600a4a4240b381ee1842019c4e9303219e436686a50c9e014424c80f701321c8c01986ff0926034405982bf00525ac434785770ac100ce3a980330ea9034604c84e93032193c028849901ee0dcc13b89c30b71) (ReplayFast.packedGroup 6 0x36c6a685ea809300ec87490eb0b02021c82b8095016629e40248089801e3fac0f590da8093127c02490e721d6003c7f58f450956523c87040878092439c01d90e9001e3fac2db90e521d6021c2b3854721c2128c04481d903be07840fa95bf203a3e842c081ad15ad022602490e70b6e4394875800f1fd6021c2a390e109461104025856b007643a402780890b02407442f80bd1f42598401b8f450f321334b92886f04a64b74b1a96551dd5022602490e7001e3fac04494ad203902f608a804f097a03bcb5a85708113012487385b721ca43ac0078feb010e151c87084a3007602243828b628113003c7f5804921ce021c2a390e10a8615242b390eb0b6e439401d90e91c4a436c0e994df1e8a1bec0778723233a3e840d6960d1dd6577ca3b40878092439c87585b721ca003c7f5803b21d238cc80e858101123e840d68107010e07040ef8f450f3202342538dc701790226007954d1fd501260078feb00923e84aa680890076156c2dc80fd001e3fac0248fa10127067cadf40498ab600ec2de8049007643a42ad800f1fd6013c50490ed08a2575c80e811503b24d2a024c03b21d20124a2b901d0112003c01e8fea811300ec2ad85bc8093156c01d85bd2196024c775803b21d2144c3ec88852daa43b43ea800f1fd605b407a80cf0112118c4f2826f04a6429402488b1090a437a067c03b21d21f6444280ce812700ec87485130fb222143e887ff112e024c067c05f0ced024e01d90e9036e003c7f5809320ae00f487585992039024e05982028113156c2dc803b801e3fac01d90e70b6616c4ae5905721ca3e84067877101263d142b680888127079404940cf8076439c2d99057001e3facae58fa102be16c487280e9016643ac101880310ce033c2a3960321c1033e01d90e70b66415c0598a770076439c2d985b121ca003c7f595cb1f4202247a296170ee2415c07480b302be080c401886721d60364067849f126a52ccad840d9801e3fac01d90e70b6616c487295cb1f4202247a296170ee2415c07480b302be080c3ff92dd02d5033e246960f21bd022682b90eb001e3fac0b880892c324072054c003002a47d4066408982be069443b4087801e50d47f5403b801e3fac027855b020205b401d81d9257500ee01d800f1fd6013c2ad81010b6a021c80e8eeb21ca43ac0078feb02da02247a280ef03be0822044c1d32c3d021e0078feb009e156c08085b521ca113471287cb1e8a407487581d300b7129c6ee403b801e3fac027855b020216d4872844d21d6389401d87cb1e8a129c02d901d03a6377202dc115012207640cd403b801e3fac027855b020205b401d81df27864aec33e403b801e3fac027855b02023d1401d867d007b04540ec93968077003c7f5804f0ab6040487585b521ca129c22693c310be07046ee901c801f04fc0079057010e02cc01d90e50b6200f4080804d0b9625540018bc321a500f60078087007643942d881010b96248a01dc05b21ce113401d8f45007a003c82b80b3010e0404029855521c2141c4348d9480b700ec7a2803d001e415c043960b21d640742539466807700f4007905701d2021c712804d00b6578c3d581012abe582cba8901d0076000cb11403b801e021c02d803d091a437c01d804d0202557c3918e2528fa1c6c081817701da415c0ac80b30ad615140a1960921c21f84129823480b7013401e800f010e3bac044805b1b690226026803d001e415c07481590166080c3ff92dd0152003c043808b203a016eb058100807b003c82b80e902b202cc7d08105007a287c704403d9f42003c82b80e9007a439c02d81a52c45016e80e800f21d6415c07481590166389446b87e10fb6219c3fe820321a6580c87090db02364e6c1d980cd00061c8c217403d801e131c2ad85c0801f016c2d990e7007a407408490eb001e439422681d11b49016e007805b0b71018601484012cb9016e0448fa102e643a401e901d0212003c87290eb03a216040d58eeb01ea033c870845713da016c07a90e51c4a127c2538f45011e1eacaf195b103c60a346d985fb250a597202dc1d10212593444d889d0fbe219c0a1806100b5033e0e88109017f1104251964d113622743ef88670286016e02d84cc811343a401e901d001e439487581d101124384251964d28a6235a044d0e9007a407404490eb03a216040908d550a0e06b4aa9935711ae133c3ee834f0fd2063c1d083d321a502268748157007a407408481ad02561f6444b859921d500f600790e5017e437c08f8f450f32052c874803d01123e8406c90eb0b72286487093690ace14949ab95528113052c05f90df001e022201ec14b001e02fc86f803d1f4202263eb85b8807b127c0a590e9001e439408f87991e8a03c405f90df008e389401b8157020a033c77580f52cbe022423e848f098243acc4d85b90cb2075422983fd14861e4c12985672e4a14ccaa9844f045a43b4845803d0ba9052e08f8f4501e202fc86f800f21ca16cc30790eb21ce3e840ea844d1aa1047e0ed819d21a60ecc86d40f1817e437c0078e250a0e5b4c7d080f121d2144c873845d023e076c422966108da1254382411f8a0e5b4c7d090eb001e43947a287991432438428380f1017e437caa980532da63e84874851321ce43ac7a281d5001e4394253879908ba235c3ee87e125ba219cb2a97a91dd6)) (q (ReplayFast.packedGroup 6 0x31dc1af8bc08047013c0e08ae5004600cc65e83cb178230dc1c7833b03f20e245d4884d109216a4415915f191620d492f84df196e542465c4023809e1cd40e083c9078e32f45e083390ce632dc01187112fee50dc645906716d5013e0e0878915ca0c0c1a1938b03f2242c65e83390d8a008c191804f195d0c8e391876d021e04744a3838d0dca1d0c5b54303838200cc4858cbc809f1a94b7f83430e460a5c3b6867b05b20c8c9f596ef2702013c03796150df628fc1814389986e03341c796cb16d90d7e8e68cbd06be32fc1c493850e5a00041ef83dd196e2b945b6877324e61b4a1c4c35f197e32f461b8ae5019a2db49998375955632ea1afccbd06622b94066803286631e2465e876d0e5a32dc19887110cde2db41af8c0b0ff2322c2d4943686bf4e143c4833105aa0faa198c3c70e5a32dc65f872326120cc465e433996da1dbc019873506be316c19c833f178237bc572982119710d7e01987230e5a2f04657835f071a1cf4000856d19761d6430589c886bf0c541aac00119750ce665e8bb103ea1a3464585e119750cc63b988e122be25c462d83c72e7249a4605409b8cb21944079809a865b0ce453f833115020cb4470915f029e5b5c541434d8b66075a19cc4e9067229f40a7834d2bca4dec21f434d94f20ce453e833115020cb44709277069a29cc41c895314e90d3619c8a7d20ce29da19cc33115020cb4470915f029e497c54143318b3e0cc4536984714e2053c5418d152dd629fa198c685254d0cb6196833114da515453a932b14ed0cc61988a71294e000453f43318662461c53a859114f10cc64669389066229b453d918727e229d2198d3b714e105ae39e816b07f10136026878c865b1dcc53d432b8622003a0b5c4fb0e423bf424884e6829f2aac53f86b5239a2a049bc8a7d0762484414a83810622053c538800f14f61cb41974013802605aa194c01308c90c9e00984ec8643004c300428f80260a3a0b7c01302dd0406009810083af004c0eb431f80261ada0f8c01303e10b9600982e4861f004c31c430d802612e2184c01309ed089e009822685fb004c49642db80261e42168c013063d0b1e00989d6858b004c50442c380263702056c01301590aee00983cc856f004c23a42b5802658d213ec0130a7909ce009918c84df004c39742458026105211ac01313d1085600989e2841b004c4ef41ed80265782092c013131903060099294810b004c4e7406f80262712036c013138501ae00989be80d3004c4de405380262342027c0131371013600989b68063004c4d64021802600c200ec08500270134029801d097a08d40278951042a033400996c9041a008400183c92bd20492009c215041a08d40098954809f0074029804d0d7d00768e6804f046a259c0f680c100d601b4034806f003a25a44ab98ab09ae25420f6c23504e5007600e9533046a2554027c0c1003a000410a806b00d2014c027806d00de0334b8f95210b6e154446c8015270a0914198896f001d0306000823512be0074029804f2e3e16dc2a88a1a803f0d543bf401d803a22dc00f801d042a01ac034806d00de033439188d904de0ecc98480150b961f242d885550efd007e00e806b00d25db200ec21500d601a4029804f003a16dc2da85510416082200ec23500a60134027801d0b6207b42a88954803b007413e8235042a007c4a7896712ae09cc0c2903e803f013402781ec803b013402782b503da01ac00f801d0576167409b401d846a00044af821500d2007403694a1237a0cdc4a2831701810ad63b4827d042a01ac00f8135019a0ad41e782bb11ba0adc8ec872a85770ce410a42b5842a226424484be84fb013402781ed098e08d4000806b00d2007c036827d026a253415d82b5287e0cda15ad43f05690aee11a800112be01ac034806d00de259ca53866b0e2a23a445097c512920914b678968856b08d4000895f042a01a400e91bd128a0c5c495427d809a013c0f682350002257c034806d2ea2251419b8317001d08d613e801d003e07040cd823484fb01ac034963c84e708542ca895684e30f7c001426f80d601a400f801d009a013c036806f03362a1c46c42518cd23a4a122c3dd0cba0dd44004235809e013450e421580a6013cb52892284270cbc0d5800e841b014c02796a483eb1a645d841e9865e5c6c00741cd861a2a4a05ac0b5182906ae1888294831f182c344416b8e46278c37d4161886249620aac2831b460e920a7d6d92e5a24420a5c2c7296a1d4a061c68d0cda0c5c14195dd09b2231406141398aa2141427d982b26c1047e197800e82373fd40e1906281e34e5ca1a87410f69036631b8549274d03462538f4a816706a4b114087821a021c0a740959346579458285a515c10226106963080930d3c066403b8e7a1d5c8b3881e801f003c7f5804902aa022487381631f4204340a78095007602240078feb009e01248738169219628241fc4095801e3fac024808921ce058cadf8fa0811301240078feb1c4a025482b816502be432c7d0810d0112012404a9057001e3fac0af8fa1021a05540a74095801e3fac04a81e121b50256024800f1fd615b4b7e95311f42058486540898ace021e2a485430271012601d808720ae034406c808720ae02cc01d809521d6012405e80891e8903660439057016600ec04a90eb21d2033e2c08a78817b) (q (ReplayFast.packedGroup 6 0x588c1c140c3818604be47b96d68187228440480c30e5a2bcc334868d025e5b2457c81950d765bdc18581bb842e47020cac72d15e65d443b687230c1a2bd4355873b2de60474026412f81861cb457986692ea20f1c9c283430eda1e2414a83eb2e7e04bcbe281dd032a065c3058af5098e1cec3e981bb0062089484084c3064d06ee3e982691179030e0618af9158a34ec54696cf12e21c4c579822715c5030e56296c9151a1a0c2cf80c2830f0bb4b9d41278b6a040205bcb050033000400c40a3a882566c2e040198606061c1aa91cd0146006405b812715a206ec1e9835a816f0c0c8e6897b06aa028c00c84f50ba21c5c5328a69185e2c5cbfa8311019a2e6c0c181f929fa1fd43f987ef0fee209443c927710a2162c1f78645072e0e64b3680b72f4d049e4bd866909ea529c47488eb11421fdc0de80cd024e0b8c4f08b3d0772156cbe2800f296e131cc7141bd870215e2051c97b1a0e2c5433793c9019a23ac1af8b98803347341aa8187060613d40518c85190e19a42c881bb037a1a1c5688127279222d400c88eb081211ac3fb8c5909ae1b2a0decc870b2219a45db8cd30032182c306846b06fa31649fd8c6a83772b44066836281470d5418184f50ba21c5c1d283a70cde164410d80a302fe06ec0de833b0576025490242bb8d0e5c3415d89270d561cdc58841bd8b2219bc43a93c883772b84066818316d1028e2c884f506ea2b8409393c9116a239c4758019081221e43fb84690a3606f40dd87090ab6028c0fb810114a10dd6235801884370d5418183a5074e0dd42e887170b22086c33783a90ef10dd63378bbf13160dd21d3c3a506aa32b4181897b162e03345cd978b2846222a1d2c76d06aa0c0c27a85d10e2e17143b287f9074a341c5f5833b074e341445487370f650e9e9e78ce4874b0d5418184f50ba21c5c3b28591074a086c9a388e7283a20ac19d987d16224f3c57d43a58b220b64333876d0ff213d42e887170eca4f24473941d17a24f3c5f24375965a033454b435586ea061c618876d189e17441818717239a31442c883a516962afc1aa83a70ff213f461a43a786aa31443348bad265e262c00c88e9186a18fc62192ad0d624f3c99085f318990e960668abe86eb313c1818bf3157e03342c98b4b239a1b3c62841878606061c1d280cd030a2d2c19e837510520e3ca0f43a5830e0c0c2e887170b8a2afc58a833d0cd2473458b897b0ef223a447388091142131439883a5152e0e9cb7b82170d0e2c5c3348a83127a0e842ab83d3052a0a34ba282cb15c20c2cbbd43a78ba20e8458a8b17127a182c3068b1107a6155c88b829503ae4dc42d9959b2aa65f821d2c6690ef223a440d8974830f0e840e0819d030e47341e9902686eb49dc8cc93f506e90c0e18191cd198d0c0e1d28c61187219bc1818aef0b2a4f2447091992f710e961818c39074a47346638aef178e19bc2ca93c90306334c470860b24ee5edc65a8c9127f63304306953519890e968e68cc70cde1db461c868705222bbc066859527922ddc47488e103064ab493b97b719221fe43f891e1181e3314b6c8cc086070c0c5bb43898c1628b21bac4f50b265eea1afc7f705c50d662b6952686ab03343294339850a474a198c43506250c8e27f834b0df50c0e0668aee81e71ad407942d988da210211fcc3b0b4e2d0a11cc0cd1601055635a8317023d01560aa8055180600045ff868d052a54ac4cc405580aa49045fa4055955601545fb93df05462ffc310859b058901565ff86210472238493b8155093e2fec39c978f17f22cc4a9993790642078402a97d884732fec5ff91cd180219ac0c7c5910ef505568e68c0082771ac4421401b84f6006a079c13b023d01be07983a680673724196402380de32fc0008cbb239a32f40c7802318b60cfc0008cbb239a32f40378cbf00662f041e8831702aa1c8c85d858f0e7218840fb800f0eae563c2e1406f8046316c37491cd197a000465d866b0046316c3468789310a529c3b986d90dbe30dc65b8bb11782543c9e082e9118a2b9419c860b0c560054a7d82fd0ada131c193403380de32f4019966a80df00040378cbb0cd6008c62d8239197e1e04605828d0d1a25c449296f9196e30dc46294ea847301bc65d818fa63e302c348866b0046316c18883592db620844638c37047e1aec11d860b2782181465b96e1197101be65d802318b62f0418b8d3b197e047c18b802318b61abc3cd83e121a64c545b682f3217607dc31e4033806632fc037859f197901be2c780231146316a019c033239a32f2019c58f0046316c4fa89f715564c7c11c8cba80472b940c7806f2d92008c605803300de242c65d824f8622047a037c06f00460004027406f831e00ccba88905044a1cb465b9385197a008c3b988ed0f4e093c65f873907be1f4c5b6806f0da61a8416c424f8662063e0c78cbd00661e120c7c18f197e008c6058c3707020dd20c7c7350046302c61b80cd16da07e41c78d2480672b940c78cbf0046302c12780cd000200cc65d8cbd06220f2c08f424f831e32fc0118c0b07920f1c65e86071781063e0118c0b02ce49045b68c8b017232bc2b6832126f250cc65c824f12f9013e0a2811e8047008c9088cbe80472b940118b6d019a5ce41aa80cd07920f1c5e08723009e0c544e4838d031d013e3c4801480472b940118cbb0e6a) (ReplayFast.packedGroup 6 0x579c8134093809600445de82e0810f1eac117407381c2099c77d404b81b600448328087222217040748547221a012c22080931f5e00dc0af9725002241940498faf02be021c2e08547221a15ac0b891112232094c086814d019e5f9c0e389c7220e409c007807304c643ca0a6c011010e1704a5682e0821b004483280931f5e057c04385c10a8e443488881c1019e043417040cf8882036c008875f20c9024e04380110b82159c2a48e4b1045021e00883210022419404981710ace16c488b8163010e52b488b801120ca446481381c7019d021e008817102c6021c0a64163a0ca06a400f408782e200448328e4b02ca057c87980871f5d024e26b8092829b070406d801120ca446410187fd101e16ac2c09027021b079c88340db8022419488c849f01b63ebc0af814d02c6007c049805b0a8e16c412f910d0382043425582031e961ff40f287e702d1097e06d801102c6007c0a6849f2232151c88684ab1e964c2c98a8094829b127c008911904be0c840a68279005a4444b0d84a3221909e606d8011003e097c83291192bce09e4813425f8022036c24f911904be07947a584a709564444886801f08aa10e49bc893484bf0704008906501b63ebc0af849f204e363408381630126080c8fc87fd0fce0acc0b4cfaf204e041c0088d8d2232445c28b85812216063404584851df5058e008849f223244442e084a3063104360e080db1f5e127c00890652232151c192910d1e96128c0f29111204e36340498b9c81b756fc02d85672a99024e72580e701c2036c8698efb1e9656c423c848b05d5016e1908011a232024c888816300b6129c0088f4a80b7058c9e18e4b02c6217c813810d06a644540499111089a446402d81c103be3d2c06f94590f8e1f3442a92eb108e593488b94c505ce551c29885072216157cb278169221a43cc1b0854a82c70d4c88a80932222113488c81631e96129c19e81c103b23774813416382c63ebc72587cb04bd0cf60b18faf02da082407a825f9b02097a0b1c353222a024c888844d1f5e00f481381072aaa5f842dc8163091a3bea0b1c093222200f481380e52c4e0d4c88a8093222211347d7816311021eea049c25f0b6a03f402d817f067a024c2c2433d8b6a445c88c8353222a0d547d7833d27850d5628994570fb2225c2cc405ba86a38cc1a9911903be553488a81c1204e3d2c04683550b6a016a1aad0271f5e041c88b858528ae1604b2d405ba04e44547a581c12222113402d4353866e0cf60f09106866f15b49d34325a232127c2558319a91e443212fc03d204d0966879825f04b10c0e2898101222d096612c90948603097c87942e19b0a56fc6c642b38b620402157cfaf0b6a445c2c495d484cf392c07480e701b644448698f4b2bc61a1c23c82b309620bacad84259a1e6392c12c826304ce42c4869911b055e00b417041a98352522481342f184f6446c22782ed8b6e4442171c34706e50b86c1c9499055e0d1c09891ea85a3110c224910d07fa442a15dc2750bc65a14a4c42a5802a24d2145c52d2da509e60e3832c84230ff423884832c6217fc10884af0cc9030613c80c084871b0419b407f8e421db439e84fb093615a4273936106461f4c23b9557267a106420b807f048618ccbd0428385a20a343438d7d059602c4115801c8503081c0cf40758e421ce43b582a327be0b14080827b263e4de49e685410b6a01d435f895b029509a62d88126848318840804225a39a2b3a0aac29f02a904be09791cd15f2272430587352fda0c943888ae326222bca0cac67f05b104be18b89c90c1604bc306925f11f61e9c34688f7114248a42638195145a2c2438f821b8d120e341fb81f730f10656097925f11f61e9c4e4860b0cda0c5c3cb83f10e1e0e34344412f825e272430583170d1a086c0ca822507ea0fc40fb838d30f21a24263870f2cf90896346884b10921e8c8af988926ed086e1c489c8832b2b7c9fd8b0e825f065414a829f0d6a0cbc3468763025e0a043368317104a228417092290942129c70e9214832b0654196866d0b522724305868d0e6a5bac51685d70d121c3c391951f157907ee1a1881c832b065439e89c90c161a3493388f322fe4b9c18e856d0bae1d620cac3db053e27243058195145a0f6499d85d70ada5e820cac9c90c161c8c2eb8688829f03a4bd740a783a216040d68107011603940c694792c5d002e023825f06a60bc409487bf0faa002c05340b7816e2c2a061c14f15ee030c5558afa829f47340618ac515f2053c0ca40c38186000457b40c38d1a2b140fd80c3301a2a320fdc68d158a2ad419e851c837b24d4ba2843e81ff040407f85c2832b2384a53850f0ee62ad45718af3032a461c546419591c21dcc579850f15c619ac40a831705063734152414f867e2be457d88312332480c9d591a725ce0a5413f864105162a3435781bd03f623b40ca87a715ea0fc41f9873706160e141c3823b03860c041f0814e83f7529c2878773156a2b8c8c38af2837b01141c6838f156a1c8c0df419591d22284404873915f219ac022891f124206541c6838f07260e546de8ab515e61c8c38887590c161aec35c8a390bb20c6c22389fc832b17bc47687a711d2228416a873915f219ac48f892107e20fcc18c831b032a08ec120860513e25c0c409860b15e60f8435c8a39065a111c0fd87ac832b))))) (q (q (q (ReplayFast.packedGroup 6 0x1245d7404180223fdc88c97bd03a203bc8138ba7220d007e0068017001644540088ff7000e3ebc0ab8037008e58fc879800b222a00447fb80071f5e055c12c910b2fc2157c43f87d10722533200bc00b222a001c22684492222442c24284810b1100360059115000e3ebc0068513222e5f840088ff7090212348888efb089a005c88c801f204e01043dd88712ca613347a5849f2cc10106005911500223fdc0038faf02ae220200fc10503a258bc96c96bc802f001c005800d222a0c0c7d7400d801644540088ff7000e3ebc0828e4b2aaa28c4226844908a2110c16881c12222442c88d910d090611c410890b106fe441c879806f061e2eba005c0111fee001c7d7815700164194039800d0082005c028910c802f002c0039119003e444400b8063001a419403980111fee3ebc08281570946050c3f0886709990146003800b1b1a08bc00b845700a2216c07b820d06024252028c017001e095c132825d2162446c0449094802f0034005906500e600447fb80071f5e055c00b80512222007c0204051801a002c832807300223fdc0038faf02ae111c88580510083080c02087fc80a3002c003822f091a1dfa00bc00d0016419403980111fee001c7d78157006e011c02087a0801b005c005c0111fee001c7d78157006e011c725817b0b6e16cc8889119222e0034bde81d101de409c88386c9108a59840c882fb1df6162424f800f2162039402e82572e4a442c220844f221a446ca5f961321e64254150800a801b00447fb80071f5e00343e780418fb6235a006c0111fee001c7d7810502ae016c020805b040e16cc88b91190b6e44440bd80071f5e145c885845d003a00342cb85850b1203340ed965f0f060ca452f8f4b050608ac36a800f083e129c111400d82f6016c10380071f5e16cc88b85172216117400e82530a0e44642db911100223fdc0ab8037008e04a400681db1e96037c253961f14323bec886965f2aa608b4b9282f11dbd00360bd8207000e3ebc2d991170a2e442c22e801d04a6141c88c85b7222200447fb810502ae392c8138581014e3bec006910d2aa60ff43c2848f08fa2c0c028829d26f254244bd842316010146581805116024904211897a80b7016c196400d88822984251800d06f246c202dc5b302f6001c8df85888093001c7258086808304ac024812c802f41940088ff703964462003c077000e0104888805b204e5b4c00b85b7024e57a488b808303ba441a041c32d16fa16545bc4077800e016c8138011036a5ef202dc0111fee016c0e8911880b700447fb8109000e0104888805b0b6e00447fb96bd2229016e02d9115000e0104176405b800e0104888805b00e316d488b405b8fba1fa402d910b089214440088ff71482446202dc0111fee04240209111090a3bec045805b222e06bc0c685812231016e02091110b6a001a020c00700b616cc03b8f4b01be010481380111fee005c88b91190b0216bc25387890c3a082c198807080ef016c00385b3222e446402090270b0200447fb81d10212005c72580710a0e14b48858447112606bc10587ab1df501c688b8017000e566c01187830a4d016e88a844d00223fdc020805a8097147c19640418096131c2dc8007008214ac77d91192da600447fb852d2216111c04181b51e9501060259119021e001cb699863098e00447fb81dd03b616e47a5852d2216111c04180411df5012e003859b2da5005e00380111fee005c025911502ba01c4c3196d30e46141c9b080771df616d488880e5036a36ec068911880ef043cc31942d03ba01da038c0172216012c88a844900223fdc02dc15d204e042488c81d12c75012e2b38e4b1046001c2d991172da6409c00b910b00223fdc2a29119221a16dc0e883fb2222329c25188551136593200bc00700223fdc00b828b204e04242d991170b6e444488c81d10096151405f910c8097005c725852d104500a60e88a06802f005c77d848d090a16e200bc0110a0a154488c9115000e05cc7fb8e4b002e141cb69902702120744b5e87e110ce012c88b85b522221ef422680e5099a1d0cb3240178022446488a8ff7002e120488b8029204e012e0e881988053001c008801709025b4c26b8138802f446488a800700223fdc88885b9089a183c5209026800f0c840bb80111fee419488c81cb1c9601cc0038567026e347c4118103204e1514ac680b32c4644343f09117085221942d8848d00b64442003d06500e60c840088ff72232072c0ac804b0a5216fc0388007005a043cb20961b204e36147a5849f0179001e88c832120ca01cc02580710a5214bc2ba8177026a001c237961a800f16fc88b80111fee419488c81cb02b200a400b8efb1a86001c19687ff2f0a4b74813965303423d2cb9c8220802f00a42df95e901f246f42378283002e08849bc82a5066101c61908529222e14b4212906500e644640088ff70166409c0879541019e01c404882150125033e88b80111fee41940e581591df6350c4e88006812716fc04880f92e6a0084343828f302e0aa41779380809705dc0088ff720ca072c72581371a3e208c0168103204e012c8869623035210a4ac6911709121f84246911110ca016eb2c910a80971ceca79401180b6012c06d801120ca446404980cf274e55345de8faf204e057c05e8f4b03d6441a067c04b0022419488c81c1038e) (ReplayFast.packedGroup 6 0x5b475b817b1e123c3c04c85b500523c1a04cc2051e1a03840b98099065903860b68eb703a23c3a069c7b1288a56dc179867b01a5006667b801919f9029e0d78099835a3ac2044c1d303a23c9a01dc0cd04123aacb2581ed01ee00ec39c80891bda1e52044c1bf0eb61c7c5559379317500ee066820901fa03bc755964b03da03dcb9381050076618caab813525f2044408991f1005a00ac04c853f04d6126c39d95fd049a029c1e983d918aa0a441f581030ce20b34189875b096644ec787914d0d7e02248a240a78b3a029a04cc02b019a4e2c1f382c10492480412683050e76198437d403b800e03dc082875b019a5c9c755964b041207b407780fd00764734070871f01320f4c1ec829101fa03bc6dc98bb23a20dec46d40e187a60f640208757052203843938db9300608dc1f5829a81c31cec3ad98bb0d020b342f189b101ca52d4074403b8a7e0414066820901fa03bc755964b03da03dcb9381090eb600ec38e86130efa03843ab965709c612f439d95fd317610dc017924b2f5a1ea4a0680f8807703dc08280cd0eb6082407e80ef1d56592c0f6972707b200ec0a88313097a475409d83eb05bd00ee1e983d905221d6c30b80411e2a207c000803b0e3e00f430a94c925960efa084c105019a082407e85b8820b033410480fd01de3aacb2581ed2e4e16cc2bb92f9239a04242c48c29020904262d98589239a03342b685770b663aac29f83d3000244ac08283b52822096c3a6880a820b27042dc856d0626595c24e41038c9234f207cc3e914a903de066800a80b305e402c40f1815e0912074c6bf01d103b62fb829481d34d6c64440e7877a2df2072d74d2cae5322070c313126a143400140df96f2038416983130d46037c1838cce81c32de4668843f01be333c39a96d718ee23ec06d87a72d925b2c1c7823e81bf334439a8cd101be096c21f97ed19a21a345bc866b0b9e318c38a8711047e33243968c7701b5037e18980df0bc2332206fc31309be037c0fb877311da1e9c1fa830b25f5037e0eb85be81b72c845e885a7179101d603a8001152501d606d8a9700ea4904544407581b62a5c06f8045093e01d206fc49f01b62a5c2b6807481b7036c9958a8c81b7473454a83ad0e220004b678a9281a3183443940cf89360d9427340c788324614114853728c204cc16340b5960204bc54740318e46104c3438723270200c4149828f02620c32018c68727020b2c167822b015e02c4018826e81671cd491588f525e20e2c47d87a711ee228468d86bd07ea142c1078165029d01fe8e680b51566033c557807f15622adc0598abf157a07d428c8a8511c21dcc06340b5956e03442c880b481a32adc0598abf00fe2ac439a86e0819f02d40598abf156e01fc55885a300022aec33598ab12fe163c55985770e42033c37f870b24f6281423b81750812106439a97a11572607c3058711110d033e55b8001157602cc55f807f1562168c335897f15661db424d8ab4818f089c55c40bf88625a9203fc07f00022aea03fc07f0b1e167c55e8d6101665b5c55f407f81662afc0008abb017e2abc03f8abd025e5034542407f956a2adc06780c70b222acc05f8aaf000201fa067c7130e222acc93f8ab8818f000455d80b3263a2afa05fc00115762adc0598abf2dae23cc8bf87a3239a2af4335878128020a5405ed745065902ce55a80b3016b473455e40b3aa0a2aec98a829506224c1c55b9533156219ac143800f155e504c1ef856d2e4e0c82053c72910d64be2052c32f001e026e14a81ab0399024e67a9787004501be0bc806e81231cd4bfb408f89a202d2044c0e50bbd02160528be0802f1bd400b40838ed603c203bc661013501ce3b6832280cb01f403240718eda205a037c17b16ad018e315875a8027085400986d706da0212030c3fd00c1017e894805b80b6578c04780ed00de03340f181eb2ea2018c1f2805b00de078caf180cd0d0e0bcc17c805f059612fc1b58d3320c1017e02d805f00de078c0f58071019606cc46782f305f60334af1829f0e0201cc03b8fdd1fd206947b483ed06d23fb203bc0cd069e01dc82a906d20e2411c22380eb04aa056c0ab905b06d23e1a03bc0cd069e27ac0ac80772112438c52490dc80ef0694066834f00ee51247c9836907da423a03bc8070fb6188a039d083213e3f9482690b9217e0974073804702b259243f0862280e3016c03781e32bc6033422285dd1ba60afc1b48d9f1c3501be8e587aa80231734008405f80b6023c0768db10f56078c0f5805f00c749041dd405f80b636c43d581e3201e07ac7ea8159008e578c066975103820f942d6919105f6233c0d9901b13d6405439f902d061240cc12b81032c921f84ac6405b80b602aa02ec4b70da2026c258405ba252372c0778173018d014637c87030aa5012649c818503022c8a020c73d2515007e2b68298802f1bf427d87bc8023136c5c2400d81de077cc62400b850a0822003c00d000e01cc8324007801a005c7a580df2222017c005911500223fdc0038faf020a055cbde96bd0fca221433b8070802f003402f800b222a00447fb80071f5e04147258017108a1eac81381c12d7a1f743e89457222e1234bf08122802f003402f800b222a00447fb80071f5e041477d80e5055e4442006c01f001a005c005911500223fdc0038faf020a369400881c10082)) (q (ReplayFast.packedGroup 6 0x384a768b1111c246649d580d51616249c2798359018503860008063016a038456e891315c2064c98f829481c3018c081924112822c540c994ed0d160a5447488e1051a4ab48cc93ab01aa2c2c306888914de08ec185982706c503560bf924106c61a04174924101f217949e082fd03ae16b41908e8d0f16521a05dc59127e102a63d1883d0ee601fc8c38afc80d74f342b6815880c7030c112806303ae191a031c05515820c74035806315a24f3439c815b15564de40f1814b159a1afc022825480c701ac1028207020603e40c48063015215b42be802d00da0b6c1b840a980aa2b0434c831d24ce23dc45080a926c60df405d8001020a2b3456481fd04a102ee18e8757016b1cf406140a9863e030a031c06b044a03e4081805515821a6410282070b1e0d3493388f30f464e2456482e9020a018c17e406b865a0154560964b1d5601ac56885a9015101ae18e8739263e2aac035829506562b3202ac055018502a61f3912a80ab490456884d726f60df4399822500022b342b68327063a108c03f8ac700aa02a419640558e7a15b4103811505b61d643058054815308949bf812d1585029639c8410811b2a3c0f3859100e900a6103808d01aa00a408982292f4a029409e84df05ed00a6014807b01c20e3c87b408d81aa02a2014c0d5015205e406a83a1038244ac81580b50b6a00a489281df1e9e023427c87c50fd202ec0c540b5a05644a42c081f5160a000458080b5084601ec07040298b6a16cc7fd902b224a00a489340d98e4603620acc15b064104f62ed83330c1104de2ca8b388227053400341118eda140a074cb0b01d2183458840e98c1603a2063c577018d004e3b683c7002503d61e3807e817f03eca5b40af86765e62030cb0500c20c8403e856d002901f60308321170e07e4030819103ae15dc011979f20f101860008cf700fa01c400a80af00c22f62057c191170e4ccc6248577044e166c676877311da02bc3d38158815f1c840c886fd0e7633cc6f3853480e302bc391807d09f61cf44ad87d3017e06741b1816d00e2369c40b40bf850201f2057c0df00fb07dc0c880232f3e3344000873d0ada33dca7688ed0f4e01f4051c0cd007602fc7558079015901f63919419008101ee275938480c30a7c67b8317001e5ca458280cd053e005403088e1233201ec0008cf7009e0c5c08183db0ba6003c1a1915b026e090c2f680fb03e60c84b5585430fa501ee9738c750eda07ea030c01503224cbc000802319ee087c9958cec805b15dc03080ef01f603d407e807b00fa05ccb6982070b665314acd802d0056044405780a30e721ceca21824d07ce044c07640a39496028a057c42523e20dbc05787450e9a11dc3268661059a035a057c561093901860b982650b6e16cc2bb857d00da5b4c0e4813d1afe47c4a62969905b60ba4057802d05c65d0422d825f130e0184b258745126a06f40e0914d2082298c35f8ddd1ebd07262bb806d0afa16cc2db817323e25314acd802d0222109424e8a4b03921d342b041cfa082400c0e78f5e837b0b5c0f195b1037a44aa030c45700c209842194265834e482212fc76b0e722242060c0c11aba0bfa12ccfd703aa3cba053c0a71b95088615c842c823f088408f4257852e4e1a12ac757061e1d4a129c72305ca52e43ab401f840e007a124c33f0331046e19a811b2049091609781e6847f1d849e340e7a39a039a049d1cd012500468e68010846f473432d422fa39a1492116d1cd077d08ae8e6897a845347341e04223a39a3fba110d1cd174908568e68964842747344b04211a39a307a107d1cd16f908368e68c16841747345b34203a39a2cea0fad1cd1605079e8e68a9483cb473457c41dda39a2bb20edd1cd161d07368e68b12839747345c241c7a39a2dd20dbd1cd173506d68e68b16836747345ad41afa39a2e4a0d6d1cd172d06ae8e68c868353473467041a5a39a32a20d0d1cd1855066e8e68d06833347346414197a39a32920c8d1cd19f106368e68cf4830347346804177a39a0f5a0bad1cd169105c68e68b2a82df47345da4169a39a2e320b2d1cd1611058e8e68cc282bf038c97e415d869600820adc0830ada4de498387411d56056cbec8079268a4e5a0adceab2b425f62041c56d03c2081c14c407182da0784041807107cd012e8e6804a82b31c8c3ab838d2d95028e05194c50e461c6a053c0a71ef206dc76340df89f61cf405f40cb8f12037a05fc03b0ade5d7202ac055097a1074218944f06f901560fb81df019602fc02a837d0622132a08ac56b084e61bc0ef85508207473408140f9a39a03e202ec05d068100beb6f819b022a160a013d751032e05ba009c02f004e004a0a8c35d0c2d04e609c8afa80cf238403340d18e6603420a7c2d502a905368e683d882870e34020413b84fa563c98d4139825e2a3209ac6b50425037e0e085a701bd04ce1e38006825b166c26b982e825700f4a56832080cf1dd43bb86dd0dbe18ec03383aa825315b4ba341278cde2c1a01fc6590c9200fc16741238e460d7437d407580ea2a2a089d10308963bd2086c10d18da06045c0410d830606145aa4015a39a005201bc157006d04263a486fa820b4f04161939482070f5400340f987a6001a01bc047006e214a076c2ff01d90016224800481ef13ec41b40e98e762462072c17901ed0386066807e8133) (q (ReplayFast.packedGroup 6 0x15b439e80a2805303140d4806b03361cd42b6873d013e063439180511cc209543058029034a4dec0e68181046e4a8c47b88f3255a45fc41f87af0bea5dfc0d0841d0476066429192b6805306a42b6873d0e461d5c1c6806b03361cd40c6981f11ea23cc978924f00520e1c09f81cd031a06a42d08092805306340d486eb04922f7c3b681cd0b1e05ac01440c5807e06a204fc18d0352027c0d285a300d6066a04fc18d013e066c2d381ad03521cf42b6803f2692081400f81cd00760034129986f063d027e98381a88127256c0b14059818a1384b53405384562bba023c56d020100fe2b6832080734d6c15d898e805b056c9e640298126164c2ca81628017001c01c817b0ada15f4029802d078e03940058207135600fc01494cf01d900fe01c802d078e03942be800b007e0bf41748577016e1cd41c681f707b6349414a400b807200b41e3817b001500b62b6802d0e9e00fc2d9817d00620e6c023809b0191011e04f82b50ad6005201fc007008e4f3401f805900620f7cb254059807205ec01883c7073d00fe9e6815b0ed600e40bd803b04e21c8c1ae91bf021200fca924039807201641b38006807315b42db87510afa1d2401c85b302f6026c089839b0fa607b410c849c813700c400183b107cd00e601c804781f609dc036403981360b5401685b701e2425c7da800f04ba00e489280eb1cb20e343a787490ea2158c50a912d1ff6113c0238157006e18640d8882706a220b2078c09b279a05ec00a8eab2c96223c08181ed1bda488a04dd3cd005a16cc0bd809b002a3aacb2581ed0191026ec56800f0002026a074c0b9036d038601381708187030c54740df8ace0c82033c59500c1010e021806681b73bf427d873d09ae61e4196888f01ca001c32f812281af508419640b181622d34105800116ca00cc5b140b180022d9410580d7167e036c5b492110266055405840db80022d94196820b0cd65b5c47987a3054e2d8a06bc00116ca082c1c094a716662384908915f2dae2da206ac49b0097012c06b80db01aa2d7a06dc04b01ae1c4c2c888f12d9e00045b240d780462d8c39a869911fa0cb2025d3cf01ae497c00088f30f46012c6b240d796e21cd438997ed00022e4206acdf70659033e077829880df1c7c391832100de592c755839f159502e6035820e80eb009c03a93cd07be040a03ac001004e2a5c06680150ada001c08181e906420544b86805b83b2007a024c2710061009e02d802700922a5c05885a719f6012403a405b80922a3a013c05b0092009c058408fa00245540e8903e804f009c0188a8b0e7202949308a890b4a02e44c5869d095a18ec333866b098e31f4549830b114d01260588049004e060c02d81f9011e4f34003810327a61ce4908815b01e64a24658408f804e060c0fc896d10960fd49e6800702064f4c39c921102b64a2404740498162033c02480d50d2e008cb8c88e122be4e6492f8bc917762f549bd84df10c22f5a06ac0610162060c0248bc72e32001c08188e1029a1db493b872306865e3c9b58bbf01b6135c08881e90d6248fc99080c5085e109c18f4049819e02c402480db17a2500c29087a5247a00045eb40cf8b2e16540118bc90093035427d805b0e7a1f4c06783e7003a0674024902081ab192c0bb80b1003a07e40ce804901be4032067c0d70fa60532061c5950119016e2cd93cd0162009c28382a3016654c400380752736165402d880c81674f342b3815881632c840588b2d01662ca498a824f163102ce0589505165902c61968b23164237dc58e873501622c9c3498e8511fa0eb49958b1e81631cd4833816116520eb438897ec81030ecc00340278226009c5478b2303f2040c54787230686020442587a32e32008c07b8bc881030fd455592110289009e39c879d1556013a009c0270e7a004a032c73b0c4a01943a94079802a00c2031c5c50b8e05942c381da80a3020403c8573063d00c600e80630002073401881b501f21a3439180c30ada1cf4730875704f60e341ce8235067e0b74193813f003e0cb40ce83e7111e293a00ec01d006201440008b1480a30074018810301f2001c0288aef0a1e23b43d38723018602a62b6804106420e3485940518aee089c2cd8b0b01d236fca81403180d6030a00ec06300020074492807e803b040c031801d006225c48c38b06806300740318aeb0e26320200ec0b50d32018c24f81030cd661c4b6b883b0b1e23dc479827f11421e8c3b9850f00622b9c34382e91bde4e549e082310c562ba42fd860b11ca5dec33a823b15c60c2c263873f059a02c407888df003900c62bb80632dae23cc3d180b50d3219ac41d917f1d860e8c3b98781052a61c42c78723093e040c113824b015224a4b7185a3065a02cc185803101861cf4067939f0caa01441b481310bd2394c0e281eb2d420af205ec66b024d02d60318103000202d406a833f19021cd44b889250e2651c403f829501c202f401140e180c6461c57e80bdadc602f206acadd08465b3c4b8807f0e262b648c38ad2816b02d439b80c301aa01ac57040d5a4824f3c58840b58002040c05a858f01aa490458a92410b1e5e7c577822701d2623c6df8b0a81ab000456e8ae10c421ce40038d8b0e4606fc1628752816b018c00080b515ba243c4898ae10326038460392ee816b02d4031833f0002040c920893d162a) (ReplayFast.packedGroup 6 0x6ec4c0409180f2026c00883430e4603a4028876d0e761aac048973b2ea205c48f68315071a0ddc3ac871b2d19026e00880b907d6080c9c2814f02e102463b6873b0e4604741a186fb0d56180cb9d8403048e008404e939b000d01e600883430e4602e4074873500a205a4334830b008221cc0d7860b0e7601e49c2817100ae015414b81ff26760f14048809b025e5224243804711dd01e61f582f5030d01460748735000248b40288171062e19b4439860b11e6493c03c80b12622071c0e585a1065901e60748735000248b447b882500a205c403c81af0c4e080c0ca801080f3000405c805102e203a43468735245a23dc4509229062e19b4439860b104a1d8c03c89f11bca0fac101805701624aac70784e480f317bc0748735000248b447d87a711ea4bc40288171062e174411d923502e203a43468735245a23dc450922911f61e9c18b866d10e60854109812f062a0fd41c9820112190146008872d02ea0e3c19680511056508411381c680a303a442688f507e2499cb6b925f06161a640d780b100a201e2008c001036603a448080110061012635a804880871ad402140bb8d6a02fa037c6b500dd02d635a811e81671ad409d40a98d6a5ca200cc6b503d100060008018814b5b1c00c40a38d6a5cca04dc6b530bd024635a8c7e80f3186c00c4075aa0a0062035c6b504450186b6e801880b34a2400c40578d6a0cba02ac6b522b5014626f8018809f0d240ae4049a42201449208049052a006402a804f02ce01646d5805680b3016441794ec80b31e240aa8007166e01d41e380b3165e508459a405780920a54378806b1809013e024801902ce001c0278b39078e4ccc5f74055809201ac106405180921e240b393cd242201ac0528051026e03a2028c01900a208440039333009e0eccba88bee80a31654106404985aa00643108311001e010e05f80ff296d010633480d0805716dc12a40298512005200bc703002d00761388014803300a400c801d008200ac0c180290b2a00640288049008600a433780568093010401580290b2a012400c80510a1202cc6334049803201240304019809201040e0801900aa33143258ce280ab015492080b300b2010401585a51931016602081c10056001c9e6939b00aa02cc57b818320810156020802b003200a4575859524824844646857b1819014600c8049198a01040e0985119610126020802b0b4e00a402a804900a22c1c05e85388093010439a802b0b4e0124014405580821cd401585a7003200a457580498b2a4eea020c029012201e40208059002a033402480190136323439a805500262f14a7397451819026e02a809100b203341a18041002a1db424d407980aa024402c80cd0686010400a876d0032126c662405980822c540248add01225d14014801915d61cd414a809b2fdd015602480a318ae0154051802b0052165403c88f30f46006402c8c5e80f3028c03c801918be012462b9823008232142e48028814701e405180930121028e00c8041198a0124015802909de02d203cc04100f20242020c091009200649208167191a02cc0204091809202c492080a900522e640488b590eda2dec0518715168e0d0c06a40a9809202c400c8b73005219bc93f8b8a81472e6400c8b73009202c45bd982317221ccc3499373005102461d08b99005600a42778030809301241968029009200645b9802b1bee2e640598b7a8093028c9e681670092028c0b38789005600640148aeb0122317cb7682b0814700ac00c802901462bac6fb8cc48147024c051409b91e601443d18773160d024e14080de809302cc0244061990a00ac014806111c24664bbf801c80c300a43b98060812300645b98c0d29663312030c019198a014467e405980521dcc02bc05118f1010602493cc8057333400c8029004613ec015804117061cf43e98c47028202cc030404180ae33dc02c8091183a49a447987a30081024601583db270a08e202cc0570056006401184fb17ae0164048855d188d024602b8cf7005600a438a84f101220c2c9128ca280b32f5c67b873500523074a738b0080af00ac00c802309f61d043e982388057006401180b318e20064011802919ee228c640858f0e22139c0158ce88083006401180290ee60144674401980322bdc014859700ae010439a801901260704389825b27a218d447e405780ae006466640578052164400c80930f0e015c6339211248230542bd8c9880af006457b404199c6006602b806b19ee13d401480930a0e001c05d88e711c249dcbca978f190a32ac9e780191a0607a411f941680331ac416c932100b219fc21380190e460b6c02040578052024c68987132f0e1dd447088ed22be1e9c9cc925f1602328c67796cb06b215b402b40938a0e00a40498b7b009601ac5cc40938126026c051c01515ed026e9e683df0135024e01480930e26028c0188167162a1dd458088e117b6457c56e925f24d22c3415b8294814700a4066971911da1e9c39180a8813f15b439e8723007e081c12a811505c9024ebc3802880a300ac20c859b1cad00ae93f80512656461498882750126068c113823300564cf41518ce28127089c9958bcd00a24cac61f80290ce64614988827500a208cc0158029261e0144995809311e64cf41518ce32546336a049c71522b901462cd80c6805300a406281a9039a)))) (q (q (ReplayFast.packedGroup 6 0x63c03f8aef06861b5a020c58f02d6014a01dc035006d00e639e83eb024900de02081b50d1a15b41228031006e004c190807f003e0cec1c7826c806f15b402182950062091401b80112dae23cc92788f500621db412281f5193e00ec0ee974f02fe1cd4ba8807f25e200e4a02403b8b3605aa01cc33b069e0044ba784c50386018c19c8dd8806f1db43fc4035802e001a019c3b30039009e040801da2563d3c0ea8ffa802f00c4097842300fe0f1c013400f833a0012005c017025100160198011000a074401d800f003a012c3d5800d106603bc1048099085616cc02880cf001500760088033000a07440e98f27009a0044019800503a2074c793803b005a0074002400f8076592c7558011006600140078035011227944cb4035801e000400280330076592c755801103a2074c00580450b722794793400f80aa0012005c01108e6032c0c1807c800b00ec002816d27863aacb2581ed1a5e00ec025800502da5c9c028800f001600040fb8317286a4e5c08b8119006a5d4403f873d093617f45d480b6806b009c0f3400b806200ec00293c31d5605b4b2581ed1a5d00168958005039e0042002c03b00961eac4198d2f0076592c0698035006600ec02587ab01de082404c800b111e20cc6ac964b01a6156c00885b921fe003c7e5808f00ba098c0718513000a120c89d4035806600ec02587ab01de082404c808b0016223c4198d59127e156c134800f0eb63f2c801810721fe098c07180350ab645347e5844d2bde057c01b8507053e00e2005c03b2c963aac025801122a616dc005806d0ada01a407780570e8a1d2c42b81ce80af260c0304033a08200ec008803300ae00b4a1a825880af00cc0088259003b00ec025816d286a4e5c40b856d0002009408b872300de03e400e822d04e60252019c03b001a223c0198fd72056407c1bf83eb05f6405a019c0330761015601d883300961eac02b8055014e014202bc03b01de08240bd85b91066003402587ab005a154425a80a701290156008847300be004407380cb00cd01460198030809b50d401d404ba396394c01d80111b4e074c0e88d87001a350201dc01100761db43b583e70d2900ee190801100760cdc50e403b80764f0c025403b807615b402682690b790136c3c803b8076012e06e8010807700ec9d383268077013407c87ed009600ec02883c300ba192494e80f90e120532028c0f90fda012c01d801102a60ebc08d403ba83600ea026c04d0b7a01343d588dd00625d440088577274e0874000808d006604bc029404d8022037406c8100809719643318257052e01dc25d4041809200c201dcd5b03de0042019c7390092016200ec16d0075006600880330082012c1f283430eda015c3358019001e5b5c47987a3003a29340c7849b01e5007600e8134809700441ed81028083010401987230022012c34680b507b605bc33683170e6a5b5c43988f711f6182c45087a72452131c10d8041002200cc025801d0489012e0d583db003100ce0248102802300040088033009a01240258b4b294e239c415805101ae2dda028c011009a012402580331696529c473882b0e2a02bc0909469042e23a44049185171e01540288b9480ab012c026804900662d2c00894a711ce0e0459e8715105651a410b80af024246145c787210e7607fc4b1860b1472102429d8b7e80a3004438a823f29c613cc204875c80970044019804b2d9e004438a87131681012e39a804b0d1a0044335803313924dcc07087110e2a01aa025c60b009a00cc0258b4308460042025c76d0022012c2b6873d01aa256c39080730b75013601980f880870b54021832a806700cc028804d07622d72026c00100a2013401980112d9e1c443898b55018e2d3a028c00700020f1c070805500a2038418b800f0166129202ac32d009a001c1e380e1062e0144007805500ea02acc2c8a0e80eb5a54a4483fe809b02442c78033002201e45a9807516ba23c402680b080eb01d40168240812300cc5a880798022075c00383c701c20004028c3170152003a026c01101b6012a019c033074203e2019c04d00660e840088c81067e01445c38b770b220d8c9b2405187420ec2026c05101c2461c0198079067e0cb402683a100222e04086859526c9013639c832d00220cfc3b5872300a2038433796e726ce061459c86af01221bec1a283470099024627d8b7880f300cc03c80110ee623848cc83a12df20d8c9d54079802232045c7403380f20044389871100a203840488b6f004600cc052409180221c4436e83a101222e041968595021a1632048c07900a2461c070407980221c4c38a871100a203845a0806b844e2d12028c29f00830e840814011800201440b4801101d21cd43b1922d11e601e40ba88d30e3213cc02081af0122071c3b6873b0e421bec1a480e902ea5bac07082910e6a48b447a92f1312608ec1c7833b10561a34aed8357061601ac09094d103fe15dca9b83af059102460748735245a01e40ba838f067623d4415941f065901060748735245a23d49788175280a23cc3b188d30216624c38c838f067620ac47b88a1255a085410980410c1a094411e831b0f5e1104be6815706ad01e6008876d068601e424d820e80f303a439a922d11ee2284404805102d219a400881c700f202740d780910c1625e404d409d8cd2546c306809b81c2) (q (ReplayFast.packedGroup 4 0x5ec0e0800f000a592c75594cf056a00aa00bc4d7004a006c00b8011001e102c002803d04d25984015c0330b11009600b801b001e3aac07e91d32c960014b6f803d009216dc134965f090a623c23c8883015a5d1c1899201200643fc1bf90c4802f0c8400d8269001e0014024812b004a005caa040258eda021400280110f562a749c78bae802f006c007876d000a020400b401b8036051c190401b819a1c8c2db82550e7a069a00bc011064203641554013800200c400b801307b60a5409a801b000e0e0407a40138036004c0188049004a4e1403f842315f500960098031009204e200dc01303c9005e00981e5002600c4024803515f5004e018801300721cf42b680170d6200fc00d8005005e16d40128d34802f00dc009864b002201243358007002e2c14577898b15c1006e2b6873d007e16e4b258eab0056279428240138e7a004c27d8efd07f21f4cc758285003604a2009c037009200ec0298423025e030c009807e807700e401b80070ada0f6c14b80490e7a19ac3bb88e122be0c8400f81d9001a5b5c11481f12e1a088405080b70dee55140274039807200c414a8037026a004c1c0807e807300c414a80490076010401c83c702690106325804111da1e9c02480b70e3e0c440a183f080831db40248041160a1cf401b866b1296) (ReplayFast.packedGroup 3 0x2ec006845f08b21e6488e955b2241005600d8009001e011c00140098eda002400a8011000a04ac00c83b3010e0f8a00cc015000a04ac00880090555005600d8009028e0402004c04900120704066807b002a0064012873d03e10096024800900b60052004c005249600943648097009e0024040933a8013001401286c92cc200243b687f902990096002803d0022001c9cd801c8013001401e8011004e0d0c3918005003616cc3b686c901de223c04b8297128e0ddc004939b078e028cb9581b90eb5006e00b85bf0b72006c01e800d000a00a40f085670a8e626c35f822f2251006e00b85bf0b72006c0a380108037))) (q (ReplayFast.packedGroup 2 0xb4103801b0b66005ca8380f90e46007c18f809f0e7a067c730803d001a0524032860b018211642a7850102061afc05080210e7e08ec0128023030a0df44728c58804700b4038819710c2008a012d03b20623de4156902e803300240078003002a081c00d85b301f21c8c00b9127224a44ac00f831f1cc2) (q (ReplayFast.packedGroup 1 0x69c008800524965b7c1d9810f001a0082005c4dd06d2179a001c00f00062574005400d812e0072004c009001e000c00a8083003200240078003002a) (ReplayFast.packedGroup 0 0x130002000c00493c32b7e024caa640038012005c00380030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34784 : (runProg 6 (evenMask 217) (s34784,get4 s34784 0) p34784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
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
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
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
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h43 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,(R (R Z7289 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u32 Z772 32),Z4570,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1698 65),Z5233,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6426,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z172 68),Z3727,(R Z7492 u31 31),(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),(R Z4749 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1961 102),Z5580,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2786 117),Z6682,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z384,(R Z3977 u78 78),(R (R Z7732 u64 64) u128 128),Z384⟩,⟨Z1177,(R (R Z4879 u78 78) u109 109),Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z5864,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z602,Z4169,Z602,Z602⟩,⟨(R u27 Z1350 27),(R Z5030 u109 109),(R u27 Z1350 27),(R u27 Z1350 27)⟩,⟨Z2299,Z6190,Z2299,Z2299⟩,⟨(R Z3206 u128 128),Z7071,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3538,(R (R Z7353 u30 30) u31 31),(R u65 Z26 65)⟩,⟨Z888,(R Z4615 u43 43),Z888,Z888⟩,⟨Z1788,(R Z5291 u109 109),Z1788,Z1788⟩,⟨(R u124 Z2697 124),(R (R Z6489 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z225,Z3757,(R Z7575 u111 111),Z225⟩,⟨Z1088,(R (R Z4775 u43 43) u78 78),Z1088,Z1088⟩,⟨Z1981,(R Z5727 u109 109),Z1981,Z1981⟩,⟨(R u117 Z2834 117),(R Z6728 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z440,(R (R Z4015 u43 43) u78 78),(R (R (R Z7781 u31 31) u64 64) u128 128),Z440⟩,⟨Z1211,(R Z4912 u43 43),Z1211,Z1211⟩,⟨Z2164,Z6006,Z2164,Z2164⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6907 u30 30),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4238,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1447,(R Z5065 u109 109),Z1447,Z1447⟩,⟨(R u102 Z2391 102),(R Z6254 u30 30),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3323,(R (R Z7117 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,Z4676,Z940,Z940⟩,⟨(R u4 Z1825 4),(R Z5388 u43 43),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),(R Z6554 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z315,Z3806,(R (R Z7622 u64 64) u128 128),Z315⟩,⟨Z1117,(R Z4815 u78 78),Z1117,Z1117⟩,⟨(R Z2027 u111 111),Z5782,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2885 u64 64),Z6772,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u27 Z505 27),(R Z4047 u78 78),(R Z7824 u111 111),(R u27 Z505 27)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z4942,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2217,(R Z6068 u31 31),Z2217,Z2217⟩,⟨(R u121 Z3037 121),(R Z6973 u31 31),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z705,Z4305,Z705,Z705⟩,⟨Z1497,(R Z5149 u109 109),Z1497,Z1497⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z6306,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3380,(R Z7160 u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3642,(R Z7449 u30 30),(R u4 Z156 4)⟩,⟨(R u4 Z986 4),Z4714,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z5550,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3873,(R (R Z7672 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R Z1153 u31 31),(R Z4858 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u112 Z2065 112),(R Z5812 u43 43),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2920 57),(R Z6815 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4113,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1317,(R Z5003 u43 43),Z1317,Z1317⟩,⟨(R (R (R Z2265 u43 43) u48 48) u60 60),(R Z6134 u31 31),(R (R (R Z2265 u43 43) u48 48) u60 60),(R (R (R Z2265 u43 43) u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z737,Z4529,Z737,Z737⟩,⟨Z1599,Z5182,Z1599,Z1599⟩,⟨Z2601,Z6354,Z2601,Z2601⟩,⟨Z3427,(R (R Z7201 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,Z7294,(R u1 Z12 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4582,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨Z2665,(R (R Z6448 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z176 1),Z3735,Z7508,(R u1 Z176 1)⟩,⟨(R u53 Z1039 53),(R Z4757 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u102 Z1965 102),(R Z5708 u43 43),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2806,Z6694,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),(R Z3985 u78 78),(R Z7744 u30 30),(R u1 Z398 1)⟩,⟨Z1181,(R Z4892 u78 78),Z1181,Z1181⟩,⟨Z2138,Z5954,Z2138,Z2138⟩,⟨(R u121 Z2943 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z619,Z4182,Z619,Z619⟩,⟨(R (R u27 Z1366 27) u31 31),Z5042,(R (R u27 Z1366 27) u31 31),(R (R u27 Z1366 27) u31 31)⟩,⟨Z2319,Z6206,Z2319,Z2319⟩,⟨Z3211,(R Z7079 u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R Z7366 u31 31),(R u65 Z30 65)⟩,⟨Z899,(R Z4619 u43 43),Z899,Z899⟩,⟨Z1797,Z5306,Z1797,Z1797⟩,⟨(R u124 Z2703 124),(R Z6498 u31 31),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z250 u38 38),Z3778,Z7586,(R Z250 u38 38)⟩,⟨(R Z1100 u30 30),(R Z4780 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1988,Z5748,Z1988,Z1988⟩,⟨(R u117 Z2844 117),(R Z6738 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z461,(R Z4025 u78 78),(R (R (R Z7793 u31 31) u64 64) u128 128),Z461⟩,⟨Z1221,Z4917,Z1221,Z1221⟩,⟨Z2175,Z6022,Z2175,Z2175⟩,⟨(R u121 Z2979 121),Z6917,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z656,Z4252,Z656,Z656⟩,⟨(R (R Z1471 u30 30) u31 31),Z5082,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2421,Z6266,Z2421,Z2421⟩,⟨Z3341,(R Z7132 u30 30),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3614,(R (R Z7410 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z964 u91 91),Z4686,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5396 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z322,Z3828,Z7641,Z322⟩,⟨Z1123,(R Z4820 u78 78),Z1123,Z1123⟩,⟨Z2036,(R (R Z5790 u43 43) u109 109),Z2036,Z2036⟩,⟨Z2901,Z6779,Z2901,Z2901⟩⟩,⟨⟨Z532,Z4056,(R Z7834 u111 111),Z532⟩,⟨(R u121 Z1279 121),Z4950,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z6086,Z2225,Z2225⟩,⟨(R u124 Z3088 124),(R (R Z6998 u30 30) u111 111),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z710,Z4382,Z710,Z710⟩,⟨Z1533,(R (R Z5157 u43 43) u109 109),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6316 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,(R (R Z7169 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3651,(R (R Z7458 u31 31) u111 111),(R u68 Z160 68)⟩,⟨(R u68 Z999 68),Z4731,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z5557 u43 43),Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R Z6642 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3877,(R (R Z7684 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1157,(R Z4863 u78 78),Z1157,Z1157⟩,⟨(R u112 (R u102 Z2070 102) 112),(R Z5824 u109 109),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨(R u57 Z2927 57),Z6825,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4118,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1326,Z5011,Z1326,Z1326⟩,⟨(R u124 Z2271 124),Z6150,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7049,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z745,Z4538,Z745,Z745⟩,⟨(R Z1603 u96 96),Z5189,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2609,Z6374,Z2609,Z2609⟩,⟨Z3443,Z7234,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R Z7304 u111 111),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4598 u43 43),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1738 u38 38),(R (R Z5277 u43 43) u109 109),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2672,(R Z6458 u31 31),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z206 65),Z3741,(R (R Z7521 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u117 Z1058 117),(R Z4762 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1970 102),Z5716,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2810 53),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4006 u78 78),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u32 Z1191 32),(R Z4897 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2147,Z5970,Z2147,Z2147⟩,⟨(R u57 Z2951 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z623,Z4210,Z623,Z623⟩,⟨(R u27 Z1396 27),Z5047,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2354,Z6226,Z2354,Z2354⟩,⟨(R (R Z3235 u31 31) u64 64),Z7089,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R (R Z7382 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z908,(R Z4630 u109 109),Z908,Z908⟩,⟨Z1808,Z5339,Z1808,Z1808⟩,⟨(R u124 Z2710 124),Z6520,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u102 Z270 102),Z3786,(R (R (R Z7596 u30 30) u64 64) u128 128),(R u102 Z270 102)⟩,⟨Z1104,(R Z4788 u78 78),Z1104,Z1104⟩,⟨Z2007,(R Z5757 u43 43),Z2007,Z2007⟩,⟨(R u117 Z2848 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z476,(R Z4031 u78 78),(R Z7800 u111 111),Z476⟩,⟨Z1231,Z4923,Z1231,Z1231⟩,⟨Z2180,Z6038,Z2180,Z2180⟩,⟨Z2999,Z6934,Z2999,Z2999⟩⟩,⟨⟨Z663,Z4274,Z663,Z663⟩,⟨Z1475,Z5109,Z1475,Z1475⟩,⟨(R u112 Z2491 112),Z6280,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3355,(R Z7141 u31 31),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3618,(R Z7424 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z969 u91 91),Z4693,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),Z5417,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6586 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z330,Z3833,(R (R Z7649 u30 30) u111 111),Z330⟩,⟨Z1127,(R Z4825 u78 78),Z1127,Z1127⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z5795 u43 43) u109 109),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2908,(R Z6784 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R Z544 u91 91),Z4080,(R (R Z7845 u64 64) u128 128),(R Z544 u91 91)⟩,⟨Z1296,(R Z4970 u43 43),Z1296,Z1296⟩,⟨(R Z2237 u111 111),(R (R Z6100 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3098 124),Z7009,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z718,Z4404,Z718,Z718⟩,⟨(R Z1548 u96 96),(R Z5164 u43 43),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2560,Z6334,Z2560,Z2560⟩,⟨Z3413,Z7176,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,Z7475,(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),(R Z4735 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5562 u109 109),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2760 53),Z6654,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3881,(R Z7693 u30 30),(R u68 Z366 68)⟩,⟨Z1162,(R (R (R Z4868 u43 43) u78 78) u109 109),Z1162,Z1162⟩,⟨(R u112 Z2076 112),(R Z5830 u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2931 121),(R Z6836 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4126,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1335,Z5016,Z1335,Z1335⟩,⟨(R u124 Z2276 124),Z6162,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3179 u64 64),Z7057,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4553 u43 43),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5206,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2623,(R (R Z6398 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3452,(R (R Z7247 u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,(R Z7334 u31 31),(R u65 Z22 65)⟩,⟨Z879,(R Z4606 u43 43),Z879,Z879⟩,⟨(R u102 Z1755 102),(R Z5284 u43 43),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2692 u60 60),Z6478,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z213 65),Z3750,(R (R Z7563 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u117 Z1065 117),(R Z4768 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z1974 102),(R Z5721 u43 43),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u53 Z2820 53),Z6714,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4010 u78 78),(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u65 Z428 65)⟩,⟨(R u32 Z1200 32),Z4904,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2158,Z5986,Z2158,Z2158⟩,⟨(R u57 Z2955 57),Z6902,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4224 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1406 32),Z5053,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6238,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7106 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3579,(R Z7389 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z915,(R Z4646 u109 109),Z915,Z915⟩,⟨Z1816,Z5381,Z1816,Z1816⟩,⟨(R u53 Z2724 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z301,Z3794,Z7608,Z301⟩,⟨Z1113,(R Z4793 u78 78),Z1113,Z1113⟩,⟨Z2022,(R Z5763 u109 109),Z2022,Z2022⟩,⟨(R Z2880 u64 64),Z6765,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z490,(R Z4041 u78 78),Z7806,Z490⟩,⟨Z1235,(R Z4929 u109 109),Z1235,Z1235⟩,⟨Z2185,Z6054,Z2185,Z2185⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6943 u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z673 u30 30),Z4290,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1485,(R Z5139 u43 43),Z1485,Z1485⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R Z6292 u64 64) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,⟨Z3373,(R Z7149 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3635,Z7438,(R u4 Z151 4)⟩,⟨(R u4 Z978 4),Z4705,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),Z5541,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3854,(R (R Z7657 u31 31) u111 111),(R u4 Z335 4)⟩,⟨Z1135,(R Z4853 u78 78),Z1135,Z1135⟩,⟨(R u102 Z2059 102),(R Z5806 u43 43),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z2914 57),(R Z6796 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4098,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u4 Z551 4)⟩,⟨Z1312,Z4975,Z1312,Z1312⟩,⟨(R Z2241 u111 111),Z6118,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3102 124),(R (R Z7026 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z732,Z4418,Z732,Z732⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5171 u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2582,(R (R Z6345 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3420,Z7191,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3710,(R (R Z7485 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),(R (R Z4743 u78 78) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1954 102),Z5573,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z6670 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3885,(R (R Z7711 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1169,(R (R Z4874 u43 43) u78 78),Z1169,Z1169⟩,⟨(R u57 Z2102 57),(R Z5837 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2935 121),(R (R Z6845 u30 30) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4150,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1339,(R (R Z5021 u43 43) u109 109),Z1339,Z1339⟩,⟨(R u124 Z2282 124),Z6174,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3183 u30 30),(R (R Z7067 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u32 Z761 32),Z4565,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5226 u43 43),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2645,(R Z6410 u30 30),Z2645,Z2645⟩,⟨Z3458,(R (R Z7262 u31 31) u111 111),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u1 Z5 1)⟩,⟨(R Z780 u48 48),Z4573,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1700 65),Z5234,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6430,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z173 68),Z3729,Z7497,(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),(R Z4750 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1962 102),Z5582,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z6686 u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z387,(R Z3978 u78 78),(R (R Z7737 u30 30) u31 31),Z387⟩,⟨Z1178,(R (R Z4881 u78 78) u109 109),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z5865,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2940 121),Z6859,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z603,Z4170,Z603,Z603⟩,⟨(R (R u27 Z1362 27) u31 31),(R Z5032 u109 109),(R (R u27 Z1362 27) u31 31),(R (R u27 Z1362 27) u31 31)⟩,⟨Z2310,(R Z6194 u30 30),Z2310,Z2310⟩,⟨(R Z3207 u128 128),(R Z7072 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,(R Z7358 u30 30),(R u65 Z27 65)⟩,⟨Z890,(R Z4616 u43 43),Z890,Z890⟩,⟨(R Z1789 u43 43),Z5302,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2698,(R (R Z6490 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨Z228,Z3763,Z7576,Z228⟩,⟨(R Z1097 u30 30),(R (R Z4776 u78 78) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1982,(R Z5728 u109 109),Z1982,Z1982⟩,⟨(R u117 Z2835 117),Z6734,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z452,(R (R Z4016 u43 43) u78 78),(R (R Z7784 u31 31) u111 111),Z452⟩,⟨Z1212,(R Z4913 u109 109),Z1212,Z1212⟩,⟨Z2166,Z6010,Z2166,Z2166⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6910,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z651 u109 109),Z4245,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1464,Z5067,Z1464,Z1464⟩,⟨Z2415,(R Z6256 u30 30),Z2415,Z2415⟩,⟨Z3331,Z7122,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3595,(R (R Z7397 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z947,Z4677,Z947,Z947⟩,⟨(R u4 Z1827 4),(R Z5389 u43 43),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z6556 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z316,Z3823,(R (R Z7629 u64 64) u128 128),Z316⟩,⟨Z1118,(R Z4816 u78 78),Z1118,Z1118⟩,⟨(R Z2028 u111 111),Z5784,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2892,Z6775,Z2892,Z2892⟩⟩,⟨⟨(R Z515 u43 43),Z4050,(R (R Z7829 u64 64) u128 128),(R Z515 u43 43)⟩,⟨(R u121 Z1268 121),(R Z4943 u43 43),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z6976,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z706,Z4306,Z706,Z706⟩,⟨Z1498,Z5151,Z1498,Z1498⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z6310 u30 30),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3382,(R (R Z7162 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3644,(R (R Z7450 u30 30) u111 111),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),Z4718,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),(R (R Z5551 u43 43) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z6630,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3874,Z7674,(R u4 Z346 4)⟩,⟨(R Z1154 u31 31),(R (R Z4859 u43 43) u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2066,(R Z5813 u43 43),Z2066,Z2066⟩,⟨(R u57 Z2921 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4114,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1319,(R Z5004 u109 109),Z1319,Z1319⟩,⟨(R (R (R Z2267 u43 43) u48 48) u60 60),Z6138,(R (R (R Z2267 u43 43) u48 48) u60 60),(R (R (R Z2267 u43 43) u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7037,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z739,Z4530,Z739,Z739⟩,⟨(R (R Z1600 u91 91) u96 96),Z5185,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2602,Z6358,Z2602,Z2602⟩,⟨Z3428,Z7220,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,Z7295,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4586,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z5269 u109 109),Z1726,Z1726⟩,⟨Z2666,Z6450,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z180 1),Z3737,(R (R Z7511 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u53 Z1041 53),(R Z4758 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1966 102),(R Z5709 u109 109),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2807 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3986 u78 78),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u1 Z402 1)⟩,⟨Z1182,(R Z4893 u78 78),Z1182,Z1182⟩,⟨Z2141,Z5958,Z2141,Z2141⟩,⟨(R u121 Z2944 121),(R Z6878 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z620,Z4186,Z620,Z620⟩,⟨(R (R u27 Z1367 27) u31 31),Z5043,(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨Z2320,Z6214,Z2320,Z2320⟩,⟨(R Z3232 u64 64),(R (R Z7081 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R (R (R Z7369 u31 31) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z901,(R Z4620 u43 43),Z901,Z901⟩,⟨Z1802,Z5308,Z1802,Z1802⟩,⟨(R u124 Z2706 124),Z6506,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z251 u38 38),Z3780,(R (R Z7587 u64 64) u128 128),(R Z251 u38 38)⟩,⟨(R Z1101 u30 30),(R Z4782 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1995,Z5749,Z1995,Z1995⟩,⟨(R u117 Z2845 117),(R Z6739 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z462,(R Z4026 u78 78),(R (R (R (R Z7795 u31 31) u64 64) u111 111) u128 128),Z462⟩,⟨Z1224,Z4919,Z1224,Z1224⟩,⟨Z2176,(R (R Z6026 u64 64) u128 128),Z2176,Z2176⟩,⟨(R u121 Z2980 121),Z6920,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z657,Z4258,Z657,Z657⟩,⟨(R Z1472 u30 30),Z5086,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2423 u43 43) u48 48),Z6270,(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,⟨Z3351,(R Z7133 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3615,Z7411,(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,Z4689,Z966,Z966⟩,⟨(R u4 Z1834 4),Z5407,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z327,Z3829,(R (R Z7642 u64 64) u128 128),Z327⟩,⟨Z1124,(R Z4821 u78 78),Z1124,Z1124⟩,⟨(R (R Z2051 u38 38) u48 48),(R (R Z5791 u43 43) u109 109),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z2904,Z6780,Z2904,Z2904⟩⟩,⟨⟨(R Z540 u91 91),Z4058,(R (R Z7839 u64 64) u128 128),(R Z540 u91 91)⟩,⟨(R u121 Z1280 121),Z4951,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,(R Z6090 u111 111),Z2230,Z2230⟩,⟨(R u124 Z3092 124),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z712,(R Z4390 u109 109),Z712,Z712⟩,⟨Z1535,(R Z5159 u43 43),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6322,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3388,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3684,(R (R (R Z7460 u31 31) u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),Z4732,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),(R Z5558 u43 43),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),Z6646,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3878,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u4 Z353 4)⟩,⟨Z1158,(R Z4864 u78 78),Z1158,Z1158⟩,⟨(R u112 (R u102 Z2071 102) 112),(R Z5826 u109 109),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨(R u57 Z2928 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4120,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1328,(R Z5012 u43 43),Z1328,Z1328⟩,⟨(R u112 Z2273 112),Z6154,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z748,Z4545,Z748,Z748⟩,⟨(R (R Z1604 u91 91) u96 96),Z5192,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2610,Z6386,Z2610,Z2610⟩,⟨Z3445,(R (R Z7237 u64 64) u128 128),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R (R Z7306 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4600 u43 43),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1743 102),(R Z5280 u43 43),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2673,(R Z6459 u31 31),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z207 65),Z3742,(R (R Z7522 u30 30) u31 31),(R u65 Z207 65)⟩,⟨(R u117 Z1059 117),(R Z4764 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1971 102),(R (R Z5717 u43 43) u109 109),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u53 Z2817 53),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4007 u78 78),(R (R Z7760 u30 30) u111 111),(R u65 Z422 65)⟩,⟨(R u32 Z1193 32),(R Z4899 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2149,Z5974,Z2149,Z2149⟩,⟨(R u57 Z2952 57),Z6885,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z625,Z4214,Z625,Z625⟩,⟨(R u32 (R u27 Z1399 27) 32),Z5049,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2355,(R (R Z6230 u64 64) u128 128),Z2355,Z2355⟩,⟨(R Z3237 u31 31),Z7091,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z7384,Z35⟩,⟨Z911,(R Z4634 u109 109),Z911,Z911⟩,⟨Z1813,(R Z5364 u43 43),Z1813,Z1813⟩,⟨Z2715,(R Z6522 u111 111),Z2715,Z2715⟩⟩,⟨⟨(R Z275 u78 78),Z3787,(R Z7597 u31 31),(R Z275 u78 78)⟩,⟨Z1105,(R Z4789 u78 78),Z1105,Z1105⟩,⟨Z2009,(R Z5759 u43 43),Z2009,Z2009⟩,⟨Z2857,Z6757,Z2857,Z2857⟩⟩,⟨⟨Z482,(R Z4032 u78 78),Z7801,Z482⟩,⟨(R Z1232 u96 96),Z4926,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2181,Z6042,Z2181,Z2181⟩,⟨(R u57 Z3010 57),Z6935,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z665,(R Z4277 u43 43),Z665,Z665⟩,⟨Z1476,Z5110,Z1476,Z1476⟩,⟨(R u112 Z2493 112),(R Z6282 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3357,(R (R Z7142 u31 31) u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3619,Z7428,(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,Z4701,Z970,Z970⟩,⟨(R u68 Z1848 68),(R Z5533 u43 43),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),(R (R Z6592 u31 31) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z332,Z3835,(R (R (R Z7651 u30 30) u64 64) u128 128),Z332⟩,⟨Z1128,(R Z4849 u78 78),Z1128,Z1128⟩,⟨(R Z2055 u48 48),(R Z5802 u43 43),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2909 u128 128),Z6787,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z545 u91 91),Z4082,(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z545 u91 91)⟩,⟨Z1302,(R Z4971 u109 109),Z1302,Z1302⟩,⟨(R Z2238 u111 111),Z6106,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7010,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z720,Z4406,Z720,Z720⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5166 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2575,Z6336,Z2575,Z2575⟩,⟨Z3415,(R Z7178 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3692,(R Z7476 u111 111),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),(R Z4740 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),(R Z5564 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),Z6658,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3882,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1163,(R (R Z4870 u43 43) u78 78),Z1163,Z1163⟩,⟨Z2083,(R Z5831 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4134,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1336,Z5017,Z1336,Z1336⟩,⟨(R u124 Z2278 124),(R (R Z6166 u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7058 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4556 u43 43),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5207,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2634,(R (R Z6400 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3454,(R (R Z7248 u30 30) u31 31),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7339,(R u65 Z23 65)⟩,⟨Z882,(R Z4608 u43 43),Z882,Z882⟩,⟨Z1762,(R Z5286 u109 109),Z1762,Z1762⟩,⟨Z2693,Z6480,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z214 65),Z3753,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u65 Z214 65)⟩,⟨(R u117 Z1067 117),(R Z4770 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1975 102),(R Z5723 u43 43),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u53 Z2821 53),Z6715,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4011 u78 78),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u32 Z1202 32),Z4907,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2159,(R Z5990 u30 30),Z2159,Z2159⟩,⟨(R u57 Z2956 57),Z6904,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4230,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u124 Z1435 124),Z5056,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 (R u102 Z2385 102) 112),Z6242,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7108 u30 30),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R Z4648 u109 109),Z917,Z917⟩,⟨Z1817,(R (R Z5382 u43 43) u109 109),Z1817,Z1817⟩,⟨(R u53 Z2725 53),(R (R Z6534 u30 30) u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z302,Z3799,(R (R Z7611 u64 64) u128 128),Z302⟩,⟨Z1114,(R Z4795 u78 78),Z1114,Z1114⟩,⟨(R Z2024 u111 111),(R Z5764 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2881 u64 64),Z6767,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4042 u78 78),(R (R (R Z7816 u64 64) u111 111) u128 128),(R Z491 u78 78)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z4935,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2186,Z6058,Z2186,Z2186⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z6945 u64 64) u128 128),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z675 u30 30),Z4293,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1487,(R Z5140 u109 109),Z1487,Z1487⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6294,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3375,(R (R Z7151 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3637,Z7440,(R u4 Z152 4)⟩,⟨(R u4 Z980 4),Z4706,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R Z5543 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z6602,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3861,(R (R (R Z7659 u31 31) u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1136,(R Z4854 u78 78),Z1136,Z1136⟩,⟨(R u102 Z2060 102),(R Z5807 u43 43),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u57 Z2916 57),Z6800,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4101,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1313 u30 30),Z4977,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2242,Z6122,Z2242,Z2242⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7028 u111 111),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z733,Z4514,Z733,Z733⟩,⟨Z1593,Z5178,Z1593,Z1593⟩,⟨Z2583,(R (R Z6346 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3422,(R Z7192 u30 30),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3713,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R Z4745 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1955 102),Z5575,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2783 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3886,(R (R Z7722 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1172,(R (R Z4875 u43 43) u78 78),Z1172,Z1172⟩,⟨(R u121 Z2112 121),Z5856,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2936 121),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4154 u43 43),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1340,(R Z5025 u43 43),Z1340,Z1340⟩,⟨(R u124 Z2284 124),Z6178,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7068,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u32 Z764 32),Z4566,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u1 Z1663 1),(R Z5227 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R Z6414 u31 31),Z2646,Z2646⟩,⟨Z3467,(R (R (R Z7264 u31 31) u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3475,(R (R Z7292 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u112 Z791 112),Z4574,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u65 Z1703 65),(R Z5259 u43 43),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z6442,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z3732,(R (R Z7500 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u53 Z1036 53),(R Z4752 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z1963 102),Z5583,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2788 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3982 u78 78),(R (R (R Z7738 u30 30) u31 31) u111 111),(R u1 Z389 1)⟩,⟨Z1179,(R (R Z4882 u78 78) u109 109),Z1179,Z1179⟩,⟨(R Z2131 u109 109),Z5868,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2941 121),(R Z6871 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z609,Z4174,Z609,Z609⟩,⟨(R (R u27 Z1363 27) u31 31),(R Z5034 u109 109),(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨Z2316,(R Z6198 u31 31),Z2316,Z2316⟩,⟨(R Z3208 u128 128),(R Z7073 u31 31),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R (R Z7359 u30 30) u111 111),(R u65 Z28 65)⟩,⟨Z895,(R Z4617 u43 43),Z895,Z895⟩,⟨(R Z1790 u43 43),Z5303,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u124 Z2700 124),(R (R Z6492 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z242,Z3775,(R (R Z7577 u64 64) u128 128),Z242⟩,⟨(R Z1098 u30 30),(R Z4778 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1984,(R Z5730 u109 109),Z1984,Z1984⟩,⟨(R u117 Z2836 117),Z6736,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z456,(R (R Z4017 u78 78) u109 109),(R (R (R Z7786 u31 31) u64 64) u128 128),Z456⟩,⟨Z1215,Z4915,Z1215,Z1215⟩,⟨Z2167,Z6014,Z2167,Z2167⟩,⟨(R u121 Z2977 121),(R Z6914 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z653,Z4246,Z653,Z653⟩,⟨(R (R Z1469 u30 30) u31 31),Z5071,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2416,(R Z6258 u31 31),Z2416,Z2416⟩,⟨Z3337,(R (R Z7127 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,Z7405,(R u4 (R u1 Z89 1) 4)⟩,⟨Z950,Z4678,Z950,Z950⟩,⟨(R u4 Z1828 4),(R Z5391 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R (R Z6558 u30 30) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,Z3826,(R (R (R Z7631 u64 64) u111 111) u128 128),Z317⟩,⟨Z1119,(R (R Z4817 u43 43) u78 78),Z1119,Z1119⟩,⟨(R Z2029 u111 111),Z5785,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2895,(R Z6776 u111 111),Z2895,Z2895⟩⟩,⟨⟨Z523,Z4052,(R (R (R Z7831 u64 64) u111 111) u128 128),Z523⟩,⟨(R u121 Z1270 121),Z4946,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z6078,Z2223,Z2223⟩,⟨(R u124 Z3086 124),(R (R Z6981 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z707,Z4310,Z707,Z707⟩,⟨Z1499,Z5153,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6312 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R Z7164 u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3645,(R (R (R Z7452 u30 30) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),Z4729,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z5554 u43 43),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z6634,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3875,(R (R Z7677 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R Z1155 u31 31),(R (R Z4860 u78 78) u109 109),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u112 (R u102 Z2067 102) 112),(R Z5816 u43 43),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,⟨(R u57 Z2922 57),(R Z6819 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4115,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1320,Z5008,Z1320,Z1320⟩,⟨(R (R Z2268 u48 48) u60 60),Z6142,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7038,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z742,Z4532,Z742,Z742⟩,⟨(R (R Z1601 u91 91) u96 96),Z5186,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2607,(R Z6362 u30 30),Z2607,Z2607⟩,⟨Z3430,Z7223,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R Z7297 u30 30),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z4589 u43 43) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u38 38),Z5273,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2667,(R Z6454 u30 30),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),Z3738,Z7514,(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),(R (R Z4759 u43 43) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1968 102),Z5713,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2808 53),(R (R Z6700 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3988 u78 78),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u32 Z1184 32),(R Z4894 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2143,Z5962,Z2143,Z2143⟩,⟨(R u121 Z2945 121),(R (R Z6880 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z621,Z4190,Z621,Z621⟩,⟨Z1394,Z5045,Z1394,Z1394⟩,⟨Z2321,Z6218,Z2321,Z2321⟩,⟨(R (R Z3233 u31 31) u64 64),Z7084,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,Z7373,(R u65 Z32 65)⟩,⟨Z903,(R Z4625 u109 109),Z903,Z903⟩,⟨Z1803,Z5309,Z1803,Z1803⟩,⟨(R u124 Z2707 124),Z6510,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z254 u38 38),Z3782,(R (R Z7588 u30 30) u31 31),(R Z254 u38 38)⟩,⟨(R Z1102 u30 30),(R Z4783 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2001,Z5752,Z2001,Z2001⟩,⟨(R u117 Z2846 117),Z6744,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z464,(R Z4029 u78 78),(R (R (R Z7796 u31 31) u64 64) u128 128),Z464⟩,⟨(R Z1229 u96 96),Z4920,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2177,(R (R Z6028 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u121 Z2981 121),(R Z6929 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z659,Z4270,Z659,Z659⟩,⟨(R Z1473 u31 31),Z5087,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2424 u43 43) u48 48),Z6274,(R (R Z2424 u43 43) u48 48),(R (R Z2424 u43 43) u48 48)⟩,⟨Z3352,(R (R Z7134 u30 30) u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3616,Z7419,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z967 u91 91),Z4690,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),Z5411,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R Z6574 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z328,Z3830,(R (R Z7643 u30 30) u31 31),Z328⟩,⟨Z1125,(R Z4822 u78 78),Z1125,Z1125⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5792 u43 43) u109 109),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z2906 u128 128),Z6781,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z541,Z4060,(R (R (R Z7841 u64 64) u111 111) u128 128),Z541⟩,⟨(R Z1282 u91 91),Z4968,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,Z6094,Z2235,Z2235⟩,⟨(R u124 Z3093 124),(R (R Z7006 u31 31) u111 111),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z714,Z4398,Z714,Z714⟩,⟨Z1544,(R Z5161 u43 43),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6326,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,(R (R Z7172 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3689,Z7464,(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),(R Z4733 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5560 u109 109),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2757 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3879,(R (R Z7687 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1160,(R Z4866 u78 78),Z1160,Z1160⟩,⟨(R u102 Z2072 102),(R Z5827 u109 109),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2929 57),Z6831,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4122,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1330,(R Z5013 u109 109),Z1330,Z1330⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6156,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7053,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z753 u111 111),Z4546,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1623 32),(R Z5199 u43 43),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2611,(R Z6390 u111 111),Z2611,Z2611⟩,⟨Z3446,Z7244,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z7328,(R u65 Z20 65)⟩,⟨Z859,(R Z4601 u43 43),Z859,Z859⟩,⟨(R u102 Z1744 102),(R Z5281 u43 43),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2678,Z6466,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z208 65),Z3745,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u117 Z1062 117),(R Z4766 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1972 102),(R Z5719 u43 43),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u53 Z2818 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4008 u78 78),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u32 Z1196 32),(R Z4900 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨(R u57 Z2953 57),(R Z6898 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z637,(R Z4220 u43 43),Z637,Z637⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5050,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2358,(R (R Z6232 u64 64) u128 128),Z2358,Z2358⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3575,(R Z7385 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,(R Z4641 u109 109),Z913,Z913⟩,⟨Z1814,Z5372,Z1814,Z1814⟩,⟨(R u53 Z2721 53),Z6526,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3789,(R (R Z7602 u31 31) u111 111),Z281⟩,⟨Z1107,(R (R Z4790 u43 43) u78 78),Z1107,Z1107⟩,⟨Z2010,(R Z5760 u43 43),Z2010,Z2010⟩,⟨Z2859,(R Z6761 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R Z487 u78 78),(R Z4033 u78 78),(R (R Z7802 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R Z1233 u96 96),Z4927,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2183,Z6046,Z2183,Z2183⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6936 u30 30),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z667,(R Z4281 u109 109),Z667,Z667⟩,⟨Z1479,Z5113,Z1479,Z1479⟩,⟨(R u112 Z2495 112),Z6286,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3359,(R (R (R Z7144 u31 31) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3620,Z7430,(R u4 Z144 4)⟩,⟨(R u4 Z973 4),Z4702,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z5537,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),(R Z6594 u31 31),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z333,Z3837,(R Z7654 u31 31),Z333⟩,⟨Z1129,(R (R Z4850 u43 43) u78 78),Z1129,Z1129⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z5803 u43 43),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R Z2910 u128 128),(R Z6790 u111 111),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z546,(R Z4088 u43 43),(R (R (R Z7850 u64 64) u111 111) u128 128),Z546⟩,⟨(R Z1310 u30 30),Z4973,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2239,Z6110,Z2239,Z2239⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7013 u111 111),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z723,Z4413,Z723,Z723⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5167 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2576,(R Z6338 u111 111),Z2576,Z2576⟩,⟨Z3417,Z7184,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3694,(R (R Z7478 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),(R Z4741 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),(R Z5565 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2780 117),(R Z6662 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3883,(R (R Z7702 u31 31) u111 111),(R u68 Z371 68)⟩,⟨Z1164,(R (R Z4871 u43 43) u78 78),Z1164,Z1164⟩,⟨(R u57 Z2089 57),(R Z5833 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),(R (R Z6839 u30 30) u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4146,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1337,Z5019,Z1337,Z1337⟩,⟨(R u112 Z2279 112),(R (R Z6168 u64 64) u128 128),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7064,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4557 u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5224,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2635,Z6402,Z2635,Z2635⟩,⟨Z3455,(R (R Z7254 u30 30) u111 111),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,(R (R Z7342 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z885,(R Z4613 u43 43),Z885,Z885⟩,⟨Z1765,(R Z5288 u109 109),Z1765,Z1765⟩,⟨(R u124 Z2694 124),(R Z6481 u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3754,Z7567,(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),(R Z4773 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1976 102),(R Z5724 u43 43),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u53 Z2822 53),Z6716,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4012 u78 78),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1205,Z4910,Z1205,Z1205⟩,⟨Z2161,(R Z5994 u31 31),Z2161,Z2161⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6905,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4233,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u124 Z1436 124),Z5063,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 Z2386 112),Z6246,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3263 u111 111),(R Z7109 u31 31),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,(R Z7392 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u27 Z926 27),Z4673,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1818,(R Z5385 u43 43),Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z6542 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z303,Z3801,(R (R Z7617 u64 64) u128 128),Z303⟩,⟨Z1115,(R Z4797 u78 78),Z1115,Z1115⟩,⟨(R Z2025 u111 111),(R Z5766 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2883 u64 64),Z6768,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4045 u78 78),Z7821,(R Z492 u78 78)⟩,⟨(R u57 Z1242 57),Z4936,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,(R Z6062 u30 30),Z2187,Z2187⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6964,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z677 u30 30),Z4294,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1495,Z5142,Z1495,Z1495⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6298,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3376,(R Z7155 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3639,(R Z7441 u111 111),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),Z4708,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z5546,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z6614,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3866,Z7663,(R u4 Z340 4)⟩,⟨(R Z1150 u31 31),(R Z4855 u78 78),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2062,(R Z5809 u43 43),Z2062,Z2062⟩,⟨(R u57 Z2917 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4102,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1315,Z4978,Z1315,Z1315⟩,⟨(R (R (R Z2263 u43 43) u48 48) u60 60),Z6126,(R (R (R Z2263 u43 43) u48 48) u60 60),(R (R (R Z2263 u43 43) u48 48) u60 60)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7033 u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z734,(R Z4520 u43 43),Z734,Z734⟩,⟨Z1594,Z5179,Z1594,Z1594⟩,⟨Z2584,(R (R Z6348 u64 64) u128 128),Z2584,Z2584⟩,⟨Z3424,Z7198,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3725,(R (R Z7488 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1018,(R Z4746 u78 78),Z1018,Z1018⟩,⟨(R u102 Z1957 102),Z5577,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2784 117),Z6674,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3966,(R (R Z7729 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1175,(R (R Z4877 u78 78) u109 109),Z1175,Z1175⟩,⟨(R u121 Z2117 121),Z5859,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2937 121),(R Z6852 u31 31),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4158 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1343 27),(R Z5027 u43 43),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6182,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3204,Z7069,Z3204,Z3204⟩⟩,⟨⟨(R u32 Z766 32),Z4568,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1689 65),Z5230,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6418,Z2648,Z2648⟩,⟨Z3469,(R (R Z7282 u64 64) u128 128),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7293,(R u1 Z11 1)⟩,⟨(R u112 Z793 112),Z4581,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1706,Z5263,Z1706,Z1706⟩,⟨Z2663,(R (R Z6446 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z175,Z3733,(R Z7502 u30 30),Z175⟩,⟨(R u53 Z1038 53),(R Z4754 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1964 102),Z5586,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6690 u111 111),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3984 u78 78),(R (R (R (R Z7740 u30 30) u31 31) u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1180,(R Z4890 u78 78),Z1180,Z1180⟩,⟨Z2136,Z5871,Z2136,Z2136⟩,⟨(R u121 Z2942 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z615,Z4181,Z615,Z615⟩,⟨(R (R u27 Z1364 27) u31 31),(R Z5035 u109 109),(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨Z2318,(R Z6200 u31 31),Z2318,Z2318⟩,⟨Z3209,Z7078,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z897,(R Z4618 u43 43),Z897,Z897⟩,⟨Z1796,Z5305,Z1796,Z1796⟩,⟨(R u124 Z2701 124),(R Z6494 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z249,Z3776,Z7580,Z249⟩,⟨Z1099,(R Z4779 u78 78),Z1099,Z1099⟩,⟨Z1986,Z5746,Z1986,Z1986⟩,⟨(R u117 Z2843 117),Z6737,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z459,(R (R Z4018 u78 78) u109 109),(R (R (R Z7790 u31 31) u64 64) u128 128),Z459⟩,⟨Z1218,Z4916,Z1218,Z1218⟩,⟨Z2173,(R Z6018 u111 111),Z2173,Z2173⟩,⟨(R u121 Z2978 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z654,Z4250,Z654,Z654⟩,⟨(R (R Z1470 u30 30) u31 31),Z5072,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2417,(R Z6260 u31 31),Z2417,Z2417⟩,⟨Z3339,(R (R Z7128 u30 30) u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,Z7407,(R u4 (R u1 Z90 1) 4)⟩,⟨Z956,Z4685,Z956,Z956⟩,⟨(R u4 Z1831 4),(R Z5393 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R Z6562 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z321,Z3827,(R Z7634 u31 31),Z321⟩,⟨Z1120,(R (R Z4818 u78 78) u109 109),Z1120,Z1120⟩,⟨Z2030,Z5788,Z2030,Z2030⟩,⟨Z2898,(R (R Z6778 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z526,Z4054,(R (R Z7832 u64 64) u128 128),Z526⟩,⟨(R u121 Z1271 121),Z4948,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6082,Z2224,Z2224⟩,⟨(R u124 Z3087 124),(R Z6989 u111 111),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z709,Z4381,Z709,Z709⟩,⟨Z1531,Z5156,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6314 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,(R Z7167 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3647,(R Z7457 u31 31),(R u68 Z159 68)⟩,⟨(R u4 Z990 4),Z4730,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1865,(R Z5555 u43 43),Z1865,Z1865⟩,⟨Z2753,Z6638,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z3876,(R (R Z7681 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1156,(R Z4862 u78 78),Z1156,Z1156⟩,⟨(R u102 Z2068 102),(R Z5823 u109 109),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z2926 57),(R Z6820 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4116,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1325,Z5010,Z1325,Z1325⟩,⟨(R u112 Z2269 112),Z6146,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7042,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z743,Z4533,Z743,Z743⟩,⟨(R (R Z1602 u91 91) u96 96),Z5188,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2608,(R Z6366 u31 31),Z2608,Z2608⟩,⟨Z3441,(R Z7228 u30 30),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7303,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4597 u43 43),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u38 38),Z5276,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2670,(R Z6457 u31 31),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z202 65),Z3739,Z7518,(R u65 Z202 65)⟩,⟨(R u117 Z1056 117),(R (R Z4760 u78 78) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1969 102),Z5715,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2809 53),(R Z6702 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4005 u78 78),(R (R Z7756 u30 30) u111 111),(R u65 Z418 65)⟩,⟨Z1186,(R Z4896 u78 78),Z1186,Z1186⟩,⟨Z2145,Z5966,Z2145,Z2145⟩,⟨Z2946,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z622,Z4198,Z622,Z622⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5046,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2348,(R Z6222 u111 111),Z2348,Z2348⟩,⟨(R (R Z3234 u31 31) u64 64),Z7087,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,(R (R Z7376 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z905,(R Z4629 u109 109),Z905,Z905⟩,⟨Z1805,Z5312,Z1805,Z1805⟩,⟨(R u124 Z2709 124),Z6518,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u102 Z264 102),Z3784,(R Z7592 u30 30),(R u102 Z264 102)⟩,⟨Z1103,(R Z4785 u78 78),Z1103,Z1103⟩,⟨Z2004,(R (R Z5753 u43 43) u109 109),Z2004,Z2004⟩,⟨(R u117 Z2847 117),(R Z6745 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z466,(R Z4030 u78 78),Z7797,Z466⟩,⟨(R Z1230 u96 96),Z4921,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2178,Z6034,Z2178,Z2178⟩,⟨(R u121 Z2982 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z661,Z4273,Z661,Z661⟩,⟨Z1474,(R Z5107 u109 109),Z1474,Z1474⟩,⟨(R Z2425 u48 48),Z6278,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3353,(R (R (R Z7136 u30 30) u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3617,(R (R Z7422 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z968 u91 91),Z4692,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),Z5414,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z6578 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z329,Z3832,(R Z7648 u30 30),Z329⟩,⟨Z1126,(R Z4824 u78 78),Z1126,Z1126⟩,⟨(R Z2053 u38 38),(R (R Z5794 u43 43) u109 109),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2907 u128 128),(R Z6783 u30 30),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4068,(R (R Z7842 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1288,Z4969,Z1288,Z1288⟩,⟨(R Z2236 u111 111),(R (R Z6098 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3094 124),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z716,Z4402,Z716,Z716⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5163 u43 43),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,Z7173,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3690,Z7468,(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),(R Z4734 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5561 u109 109),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2758 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3880,(R (R Z7688 u30 30) u31 31),(R u68 Z365 68)⟩,⟨Z1161,(R Z4867 u78 78),Z1161,Z1161⟩,⟨(R u112 Z2073 112),(R Z5828 u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2930 121),Z6833,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4124,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1331,Z5015,Z1331,Z1331⟩,⟨(R u112 Z2275 112),(R Z6158 u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,Z7056,Z3158,Z3158⟩⟩,⟨⟨(R Z754 u111 111),Z4550,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),(R Z5200 u109 109),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨Z2613,Z6394,Z2613,Z2613⟩,⟨Z3451,(R Z7245 u111 111),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R (R Z7331 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z864,(R Z4603 u43 43),Z864,Z864⟩,⟨(R u102 Z1749 102),(R Z5283 u43 43),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2690 u60 60),Z6470,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z212 65),Z3749,(R (R (R Z7538 u31 31) u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u117 Z1064 117),(R Z4767 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1973 102),(R Z5720 u43 43),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2819 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4009 u78 78),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u32 Z1197 32),(R Z4903 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2154,Z5982,Z2154,Z2154⟩,⟨(R u57 Z2954 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z639,(R Z4222 u109 109),Z639,Z639⟩,⟨(R u32 Z1405 32),Z5052,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2367,Z6234,Z2367,Z2367⟩,⟨(R Z3259 u128 128),Z7095,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3577,(R (R Z7387 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,(R Z4642 u109 109),Z914,Z914⟩,⟨Z1815,(R Z5374 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2722 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z289,Z3792,(R (R (R Z7604 u31 31) u64 64) u128 128),Z289⟩,⟨Z1110,(R (R Z4791 u78 78) u109 109),Z1110,Z1110⟩,⟨Z2013,(R Z5762 u109 109),Z2013,Z2013⟩,⟨Z2878,(R (R Z6763 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z488 u78 78),(R Z4034 u78 78),(R Z7805 u111 111),(R Z488 u78 78)⟩,⟨(R Z1234 u96 96),(R Z4928 u43 43),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2184,Z6050,Z2184,Z2184⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6940,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z670,(R Z4282 u109 109),Z670,Z670⟩,⟨Z1481,Z5114,Z1481,Z1481⟩,⟨(R u112 Z2498 112),(R (R Z6290 u64 64) u128 128),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3372,Z7148,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3633,(R (R Z7433 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u4 Z976 4),Z4704,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z5538,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z3841,(R Z7655 u31 31),Z334⟩,⟨Z1130,(R (R Z4851 u78 78) u109 109),Z1130,Z1130⟩,⟨(R u112 (R u102 Z2058 102) 112),(R Z5805 u43 43),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨(R Z2911 u128 128),(R (R Z6792 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4092 u109 109),(R (R Z7851 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1311 u30 30),Z4974,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2240 u111 111),Z6114,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7021 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z729 u31 31),Z4414,(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R Z1551 u78 78),(R Z5168 u109 109),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2581,Z6342,Z2581,Z2581⟩,⟨Z3418,(R (R Z7187 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3696,(R Z7483 u111 111),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),(R (R Z4742 u43 43) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1952 102),Z5572,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u117 Z2781 117),Z6666,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3884,(R (R (R Z7704 u31 31) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1165,(R (R Z4872 u43 43) u78 78),Z1165,Z1165⟩,⟨(R u57 Z2100 57),(R Z5834 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),(R Z6844 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4149,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1338,Z5020,Z1338,Z1338⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6170,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7065 u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z758,(R Z4559 u109 109),Z758,Z758⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5225,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2639,Z6406,Z2639,Z2639⟩,⟨Z3456,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R (R Z7352 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z887,(R Z4614 u43 43),Z887,Z887⟩,⟨(R Z1787 u43 43),(R Z5290 u109 109),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2696,Z6486,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z219 65),Z3756,Z7574,(R u65 Z219 65)⟩,⟨Z1076,(R Z4774 u78 78),Z1076,Z1076⟩,⟨Z1977,(R Z5726 u109 109),Z1977,Z1977⟩,⟨(R u117 Z2833 117),Z6725,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z436,(R (R Z4013 u43 43) u78 78),(R (R Z7779 u31 31) u111 111),Z436⟩,⟨Z1209,Z4911,Z1209,Z1209⟩,⟨Z2162,Z6002,Z2162,Z2162⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6906,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4234,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5064 u43 43),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6250,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3319,Z7110,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,(R (R Z7394 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u27 Z935 27),Z4674,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1822 4),(R Z5386 u43 43),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z6546 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z304,Z3803,Z7619,Z304⟩,⟨Z1116,(R Z4798 u78 78),Z1116,Z1116⟩,⟨Z2026,(R Z5767 u109 109),Z2026,Z2026⟩,⟨(R Z2884 u64 64),(R Z6769 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z493,(R Z4046 u78 78),(R (R Z7822 u64 64) u128 128),Z493⟩,⟨(R u57 (R u27 Z1248 27) 57),Z4941,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2188,(R Z6066 u31 31),Z2188,Z2188⟩,⟨(R u121 Z3036 121),(R (R Z6970 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z678 u30 30),Z4298,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1496,Z5147,Z1496,Z1496⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z6302,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3378,(R (R Z7157 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R (R Z7443 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),Z4713,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z5547,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3868,(R (R Z7666 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R Z1151 u31 31),(R Z4857 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u112 Z2064 112),(R Z5810 u43 43),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2918 57),Z6806,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4108,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1316,Z5002,Z1316,Z1316⟩,⟨(R (R Z2264 u43 43) u48 48),(R Z6130 u30 30),(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨Z3105,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z736,(R Z4522 u109 109),Z736,Z736⟩,⟨Z1595,Z5181,Z1595,Z1595⟩,⟨Z2585,Z6350,Z2585,Z2585⟩,⟨Z3425,(R Z7199 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3726,Z7490,(R u68 Z171 68)⟩,⟨Z1023,(R Z4747 u78 78),Z1023,Z1023⟩,⟨(R u102 Z1959 102),Z5579,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z6678 u111 111),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3974 u78 78),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u68 Z379 68)⟩,⟨Z1176,(R (R Z4878 u78 78) u109 109),Z1176,Z1176⟩,⟨(R u121 Z2119 121),Z5862,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2938 121),(R (R Z6853 u31 31) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,Z4166,Z599,Z599⟩,⟨(R u27 Z1349 27),(R Z5028 u43 43),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6186,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R Z3205 u128 128),Z7070,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u32 Z770 32),Z4569,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1694 65),Z5231,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6422,Z2649,Z2649⟩,⟨Z3470,(R Z7287 u111 111),Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34784 ok34784)
