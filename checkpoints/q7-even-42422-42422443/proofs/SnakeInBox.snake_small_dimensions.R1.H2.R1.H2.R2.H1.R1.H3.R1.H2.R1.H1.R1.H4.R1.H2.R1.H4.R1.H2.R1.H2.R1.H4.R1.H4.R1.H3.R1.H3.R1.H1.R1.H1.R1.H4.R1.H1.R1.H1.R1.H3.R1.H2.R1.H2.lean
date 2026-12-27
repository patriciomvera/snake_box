import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s27882 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 94567060471852) (lf 155655) (lf 155655)) (node (lf 103915728511147) (lf 7896125296833490157620) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523155985) (lf 124807187578918) (lf 44535523155985) (lf 44535523155985)) (node (lf 1728691) (lf 120958896832604) (lf 1728691) (lf 1728691))) (node (node (lf 7453250302387237781643) (lf 131950321729620) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 8486466146488078221370) (lf 103916265447573) (lf 103916265447573)) (node (lf 103971162662587912732344344) (lf 936836692819181580) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902398014) (lf 972880885953790008) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256777027746147745798) (lf 1135006070465789980) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8523341883) (lf 113257751412814) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 1153042460416114702) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 140750776680518) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 1144052852273938460) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 126451891093600) (lf 14564335817) (lf 14564335817)) (node (lf 16175177933) (lf 990895282181603350) (lf 16175177933) (lf 16175177933)) (lf 3506533))) (node (node (node (lf 1597603) (lf 98965106884660) (lf 1597603) (lf 1597603)) (node (lf 11879669903) (lf 1135006070466052148) (lf 11879669903) (lf 11879669903)) (node (lf 1728595) (lf 1022438074040942648) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 118757993988184) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 131950321729632) (lf 13892722831) (lf 13892722831)) (node (lf 4228325399) (lf 8855473085556978401338) (lf 4228325399) (lf 4228325399)) (node (lf 53332555767885) (lf 1153022669072302092) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249042672) (lf 972878680890736696) (lf 17249042672) (lf 17249042672))) (node (node (lf 10805780629) (lf 112156629106716) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 1080977168320561230) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 140748226986004) (lf 66527500738633) (lf 66527500738633)) (lf 3506491)) (node (node (lf 1368103) (lf 7896125292435443646508) (lf 1368103) (lf 1368103)) (node (lf 51132727140421) (lf 9372026979807314968678) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114734831) (lf 8117306067439661121562) (lf 17114734831) (lf 17114734831)) (lf 3539313))) (node (node (node (lf 1368199) (lf 1026922978548154426) (lf 1368199) (lf 1368199)) (node (lf 3288702993) (lf 1080962874669400116) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 1022435875822960708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466164312) (lf 1153018272770555942) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879456909) (lf 1080990363466727526) (lf 11879456909) (lf 11879456909)) (node (lf 101716906541208) (lf 9371873843126332932172) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576312652513853518) (lf 7969930265536739541004) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3244303) (lf 108864268386374) (lf 3244303) (lf 3244303))) (node (node (lf 12550627467) (lf 125351037141020) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 138546787385428) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 103364025892884) (lf 892971) (lf 892971)) (lf 3457357)) (node (node (lf 11879653543) (lf 1026915279752036396) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1022407285298987028) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312604388730732592) (lf 855768597904474138) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3391869))) (node (node (node (lf 1646737) (lf 112158239719431) (lf 1646737) (lf 1646737)) (node (lf 12148170899) (lf 7896134307331279798330) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 140753059471464) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 990895283926433840) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013756563) (lf 963864884028997660) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221098) (lf 1080976068271931468) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1859779) (lf 140748226936846) (lf 1859779) (lf 1859779)) (node (lf 3277083) (lf 972881979425620030) (lf 3277083) (lf 3277083))) (node (node (lf 12819062935) (lf 138546787385372) (lf 12819062935) (lf 12819062935)) (node (lf 5436416071) (lf 1135024762163822678) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 747685509140365334) (lf 1859755) (lf 1859755)) (lf 3277145)) (node (node (lf 12550774955) (lf 9371972904725949218860) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784527) (lf 15235252384) (lf 52232238784527) (lf 52232238784527)) (node (lf 958515) (lf 855775199403425830) (lf 958515) (lf 958515)) (lf 102263641554972)))) (node (node (node (node (lf 548875) (lf 1080958477495304236) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 9298077846437966217268) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 1022418282294476848) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131109) (lf 990896382364319806) (lf 8121131109) (lf 8121131109))) (node (node (lf 81000833945388945089052676) (lf 138547391594580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025301) (lf 9371909862027747311674) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564376728) (lf 6789140486433576091660) (lf 14564376728) (lf 14564376728)) (node (lf 141304358953151) (lf 7969849224932702535736) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 963853893275631750) (lf 102260219002908) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325179) (lf 8855401038958056620110) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 8117243013746342936596) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391797) (lf 990906273539784784) (lf 3391797) (lf 3391797))) (node (node (lf 88253503491431971867082756) (lf 9371756731943835041836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231115) (lf 1144046255204073568) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 1153025968278323222) (lf 15906676909) (lf 15906676909)) (lf 3309929))) (node (node (node (lf 303109) (lf 1026919680013271092) (lf 303109) (lf 303109)) (node (lf 16040583345) (lf 8855401024664405458996) (lf 16040583345) (lf 16040583345)) (node (lf 14430134467) (lf 140752723574840) (lf 14430134467) (lf 14430134467)) (node (lf 991351) (lf 17181179998) (lf 991351) (lf 991351))) (node (node (lf 1695887) (lf 9060679776) (lf 1695887) (lf 1695887)) (node (lf 11437512784544570687510) (lf 1080966173204283450) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 53332555702301) (lf 990895281510514700) (lf 53332555702301) (lf 53332555702301)) (node (lf 3514795) (lf 1153042463234687032) (lf 3514795) (lf 3514795))) (node (node (lf 14563942553) (lf 1144026463994478620) (lf 14563942553) (lf 14563942553)) (node (lf 8338874188302428700867) (lf 1144027563506466894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404873) (lf 8117360107336654782484) (lf 132506789404873) (lf 132506789404873)) (lf 3408193)) (node (node (lf 1384489) (lf 918828890037256236) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 1135039055815180400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 846777895350632474) (lf 16040911055) (lf 16040911055)) (lf 3539315))) (node (node (node (lf 598033) (lf 1080966174210916410) (lf 598033) (lf 598033)) (node (lf 11216124826914660876304) (lf 9372080995515052818484) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775721043) (lf 1022435875957178438) (lf 52232775721043) (lf 52232775721043)) (node (lf 13872496542763149099064) (lf 1153022670817132582) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14027202705) (lf 131950456012912) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 1035940071327039564) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690051153) (lf 1153040261258608652) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195157) (lf 140751448539216) (lf 3195157) (lf 3195157))) (node (node (lf 51129237020685) (lf 138546787287068) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 1144039658134208596) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 8117423157731438084116) (lf 811051) (lf 811051)) (lf 3440975)) (node (node (lf 12416524453) (lf 8412679162496524402732) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 1044959918052671508) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347121) (lf 1153035864151556122) (lf 141303419347121) (lf 141303419347121)) (lf 3506557))) (node (node (node (lf 7379454317793767374980) (lf 113258623828046) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482805) (lf 927843785873408058) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 6789068428839538032652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664527069) (lf 1153029268558086192) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 46731190542357) (lf 1135001672419213340) (lf 46731190542357) (lf 46731190542357)) (node (lf 855786745484361882) (lf 9371972922318135263308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139018789) (lf 846777894545326094) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522845) (lf 140750239809598) (lf 3522845) (lf 3522845))) (node (node (lf 104464343318678) (lf 125352379449372) (lf 104464343318678) (lf 104464343318678)) (node (lf 5973286981) (lf 8855473100950141190230) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 990879889018814486) (lf 7584194661) (lf 7584194661)) (lf 3318163)) (node (node (lf 1400971) (lf 9372026947921477763116) (lf 1400971) (lf 1400971)) (node (lf 114912858300615) (lf 127558583844968) (lf 114912858300615) (lf 114912858300615)) (node (lf 811059) (lf 103365905481776) (lf 811059) (lf 811059)) (lf 125353251864604)))) (node (node (node (node (lf 1335429) (lf 1135001672419213319) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 8855364995867386429492) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178595529) (lf 124807187726392) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566549) (lf 140750643003460) (lf 8389566549) (lf 8389566549))) (node (node (lf 918813498284261508) (lf 117654187327495) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322458773) (lf 102262635233338) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832787611) (lf 846773496364531724) (lf 14832787611) (lf 14832787611)) (node (lf 140754603065534) (lf 8117450199120411656248) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 5972893719) (lf 1035930175722176540) (lf 5972893719) (lf 5972893719)) (node (lf 175926021652528) (lf 1026933971449806926) (lf 175926021652528) (lf 175926021652528)) (node (lf 9076870068535266394310) (lf 693635712783958036) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522869) (lf 1153049061915164752) (lf 3522869) (lf 3522869))) (node (node (lf 125905692565667) (lf 837764095133827116) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980235) (lf 8855473108646722584676) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 8560262110191096102934) (lf 1957999) (lf 1957999)) (lf 3506539))) (node (node (node (lf 1351813) (lf 1135006071070359604) (lf 1351813) (lf 1351813)) (node (lf 12819161231) (lf 1026919677798645812) (lf 12819161231) (lf 12819161231)) (node (lf 48933972369477) (lf 124809066807384) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 846777896021721124) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957263) (lf 139646433230855) (lf 5435957263) (lf 5435957263)) (node (lf 8120639541) (lf 1144016568390189114) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 7969849200743446724620) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 972881985733853246) (lf 3211529) (lf 3211529))) (node (node (lf 10404224881745549475850) (lf 1026933971449659420) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 97926681115941660810297348) (lf 1080981565829988436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8855486620552901755048) (lf 7231952420594004721684) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567)) (node (node (lf 7046766631) (lf 927836087681400876) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939107644646129676) (lf 124805308317708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958095) (lf 936852086921494554) (lf 1958095) (lf 1958095)) (lf 3424633))) (node (node (node (lf 1384583) (lf 1144016568860000314) (lf 1384583) (lf 1384583)) (node (lf 132503030833297) (lf 918836585008037946) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 140751448006736) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072701) (lf 140750106181670) (lf 2072701) (lf 2072701))) (node (node (lf 1812127763) (lf 138547391594616) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 1144026463994544204) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457348696) (lf 8117234003248553295886) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162391) (lf 140752253845596) (lf 3162391) (lf 3162391))) (node (node (lf 1279072873654419468) (lf 1035945568885194780) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 127008023109831) (lf 1135039055815114836) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 8117459186528457113620) (lf 1958125) (lf 1958125)) (lf 3391829)) (node (node (lf 15637881001) (lf 1026915279752134700) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 1022425977131155478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419117745) (lf 8560280126788628873242) (lf 141303419117745) (lf 141303419117745)) (lf 3408255))) (node (node (node (lf 1812062219) (lf 113258624122958) (lf 1812062219) (lf 1812062219)) (node (lf 11363716797751741530132) (lf 102261024522298) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287348821) (lf 720660612170072076) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609204256956) (lf 936845485825196080) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 83418980840614172431630340) (lf 927840484519739420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139100905971885) (lf 9371981929517390020684) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132933) (lf 1153029266276384782) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309863) (lf 1153042464039993412) (lf 3309863) (lf 3309863))) (node (node (lf 10805772432) (lf 126451891093532) (lf 10805772432) (lf 10805772432)) (node (lf 7047159881) (lf 9372026971011221946454) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 1153018271696814102) (lf 8389501029) (lf 8389501029)) (lf 3440993)) (node (node (lf 26941055131685) (lf 7527109350565335220276) (lf 26941055131685) (lf 26941055131685)) (node (lf 936862535504150670) (lf 124807187562532) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007267) (lf 936849888300892216) (lf 2007267) (lf 2007267)) (lf 139647037456412)))) (node (node (node (node (lf 1335435) (lf 918833288956182580) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 963869282075836468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 1022431476971077688) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852433461) (lf 990906277968969808) (lf 7852433461) (lf 7852433461))) (node (node (lf 1215980696489771014) (lf 117655797940231) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 9002839869819446395028) (lf 8855464078357723643962) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14765605018) (lf 846777894411108364) (lf 14765605018) (lf 14765605018)) (node (lf 141304291885296) (lf 936849883871707192) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10268893333) (lf 1144016568389681180) (lf 10268893333) (lf 10268893333)) (node (lf 21475295280) (lf 1026933972792016974) (lf 21475295280) (lf 21475295280)) (node (lf 62129454243941) (lf 882793497827508244) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359035) (lf 1153049062452035672) (lf 3359035) (lf 3359035))) (node (node (lf 6641602578041397330052) (lf 9297996777246626889772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 1144039658134372452) (lf 1663171) (lf 1663171)) (node (lf 8523735143) (lf 828750302701617178) (lf 8523735143) (lf 8523735143)) (lf 3441009))) (node (node (node (lf 319495) (lf 102263507550266) (lf 319495) (lf 319495)) (node (lf 1071961176731369614) (lf 1144013269855109172) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 51133264076821) (lf 17181728956) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114783959) (lf 140750106165284) (lf 17114783959) (lf 17114783959))) (node (node (lf 9731956877) (lf 1135032459349426276) (lf 9731956877) (lf 9731956877)) (node (lf 3825639449) (lf 927853679867445324) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001999) (lf 7969876222341210996748) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 936856487249707076) (lf 3195149) (lf 3195149))) (node (node (lf 12550627467) (lf 1135020364117164060) (lf 12550627467) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 125351037239380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 1153022669609173012) (lf 909421) (lf 909421)) (lf 3260743)) (node (node (lf 3825606697) (lf 927836089292013612) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 1022418280012775438) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992432) (lf 140750106083354) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539321))) (node (node (node (lf 1384581) (lf 1026932874152804428) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 918836586618650682) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 124809066037336) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065690716) (lf 140748629196838) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14161191059) (lf 837764092583575580) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 9298122895628379537484) (lf 103916399648923) (lf 103916399648923)) (node (lf 827491) (lf 8117261024846317568014) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 7969876249829001691198) (lf 3293463) (lf 3293463))) (node (node (lf 10805764239) (lf 1144031961552699420) (lf 10805764239) (lf 10805764239)) (node (lf 8486466157489772093574) (lf 1144052852273938516) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 1153040261795479572) (lf 1958115) (lf 1958115)) (lf 3539285)) (node (node (lf 3959775243) (lf 1144008871808598060) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898083468) (lf 1022408385213284378) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464107209818288) (lf 792723705108496420) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3539327))) (node (node (node (lf 13624254603) (lf 8926265428) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740181) (lf 1135009369000935482) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287332377) (lf 792721504743063564) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 140749300285488) (lf 2089087) (lf 2089087))) (node (node (lf 810731505810817156) (lf 1026919677798285340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1135011022429913260) (lf 1144026463994839116) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229124) (lf 1153035863346249742) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440941) (lf 1153035867104346182) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 1135039055815114780) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 125352379449440) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 1153022669743390742) (lf 8389500973) (lf 8389500973)) (lf 3375461)) (node (node (lf 11068532859376786292772) (lf 8855274923874838855732) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1071970524325265550) (lf 1022438072698765348) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023635) (lf 140749837697080) (lf 2023635) (lf 2023635)) (lf 927836090164428844))))) (node (node (node (node (node (lf 548871) (lf 1026915281966759980) (lf 548871) (lf 548871)) (node (lf 97318390292621) (lf 918833286473154612) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 1022424878693253158) (lf 53331750412361) (lf 53331750412361)) (node (lf 1108019663920054450) (lf 12617777246) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1155085) (lf 8926462036) (lf 1155085) (lf 1155085)) (node (lf 134702859493557) (lf 8855401027962940342330) (lf 134702859493557) (lf 134702859493557)) (node (lf 103972048137830297584074776) (lf 990879888347725836) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14093884496544365527102) (lf 990895284463304760) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118207768879251) (lf 1144013269854748700) (lf 118207768879251) (lf 118207768879251)) (node (lf 1040447) (lf 1135020364117213262) (lf 1040447) (lf 1040447)) (node (lf 108203214782563847118798918) (lf 140747018584078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 8117540284307098763344) (lf 3244337) (lf 3244337))) (node (node (lf 8338730055520019054755) (lf 7896017206044386557996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 1144040757645852768) (lf 15638077641) (lf 15638077641)) (node (lf 16175177901) (lf 103364160110614) (lf 16175177901) (lf 16175177901)) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 963869285364187188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637135) (lf 1144013269855010868) (lf 11879637135) (lf 11879637135)) (node (lf 5839167571) (lf 990893081346408504) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 140751985180760) (lf 8523817079) (lf 8523817079))) (node (node (lf 1171595) (lf 131950455947360) (lf 1171595) (lf 1171595)) (node (lf 3825524759) (lf 1035930176930496570) (lf 3825524759) (lf 3825524759)) (node (lf 68725987057749) (lf 855787292689154060) (lf 68725987057749) (lf 68725987057749)) (node (lf 3260675) (lf 8560262128882793775160) (lf 3260675) (lf 3260675))) (node (node (lf 12416393365) (lf 1080976068271767580) (lf 12416393365) (lf 12416393365)) (node (lf 14161584323) (lf 9298239990318203011150) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738601) (lf 6789140490831622602772) (lf 66527500738601) (lf 66527500738601)) (lf 3522875)) (node (node (lf 10847144904496058220550) (lf 918828888426643500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 1135033558257041510) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 8117315074638915878938) (lf 16175194319) (lf 16175194319)) (lf 3359091))) (node (node (node (lf 1630343) (lf 1035930177802911802) (lf 1630343) (lf 1630343)) (node (lf 7583703085) (lf 9372026952319524274228) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726246480931749908) (lf 1022438074846249028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13872496543863466164280) (lf 846777896155938854) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14026940557) (lf 131949449314309) (lf 14026940557) (lf 14026940557)) (node (lf 12416516248) (lf 963882476215369804) (lf 12416516248) (lf 12416516248)) (node (lf 1576329145255452758) (lf 8117504218126684389388) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3260687) (lf 140750777450566) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 126450682986524) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 139646433230932) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 140750106034196) (lf 909411) (lf 909411)) (lf 3490125)) (node (node (lf 12416524455) (lf 94566053740588) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1022418280415428628) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419363537) (lf 1153025968546758682) (lf 141303419363537) (lf 141303419363537)) (lf 3416479))) (node (node (node (lf 1384601) (lf 1135019265209892940) (lf 1384601) (lf 1384601)) (node (lf 12550824099) (lf 927843784262795322) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068102) (lf 720654015100207116) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224653533) (lf 140750106263600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161240211) (lf 94564442800156) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221082) (lf 112158239883340) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859747) (lf 1153011674090078222) (lf 1859747) (lf 1859747)) (node (lf 3375389) (lf 8560262132181328658494) (lf 3375389) (lf 3375389))) (node (node (lf 12819062927) (lf 139646433230876) (lf 12819062927) (lf 12819062927)) (node (lf 5973286983) (lf 1144031961552781398) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 828750302433181718) (lf 1663147) (lf 1663147)) (lf 3342681)) (node (node (lf 11611234443) (lf 8855473077860397006892) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 124807724400708) (lf 52232104501263) (lf 52232104501263)) (node (lf 974947) (lf 972868789715271718) (lf 974947) (lf 974947)) (lf 8926167068)))) (node (node (node (node (lf 548883) (lf 94566926450732) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 9371864822732938641460) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 1044959919931719728) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131093) (lf 104464342827070) (lf 8121131093) (lf 8121131093))) (node (node (lf 81000834017446539126980612) (lf 138546787287047) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915996881045) (lf 1026922976333529146) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311374549144) (lf 7231862344203410636812) (lf 119311374549144) (lf 119311374549144)) (node (lf 140754603131118) (lf 8117423177522647384120) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1253401) (lf 963872580610506780) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 963883578008715342) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 720660612706942996) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 1153042464845299792) (lf 3424565) (lf 3424565))) (node (node (lf 88255274378863047984037892) (lf 7527109346167288709164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 138546787582048) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 7969876227838769135638) (lf 16980484301) (lf 16980484301)) (lf 3359083))) (node (node (node (lf 565253) (lf 1080962875541815348) (lf 565253) (lf 565253)) (node (lf 16040468623) (lf 963869284357554228) (lf 16040468623) (lf 16040468623)) (node (lf 14430134419) (lf 140749837393976) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 140753058922600) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 138547391594592) (lf 1187857) (lf 1187857)) (node (lf 11437512784544570589206) (lf 9298239979323086733370) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 68725987057693) (lf 103363489021964) (lf 68725987057693) (lf 68725987057693)) (node (lf 3547567) (lf 140749837156408) (lf 3547567) (lf 3547567))) (node (node (lf 14564139161) (lf 113255335444508) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 9372081009808703979598) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 1153018271562596372) (lf 132506789388489) (lf 132506789388489)) (lf 3440961)) (node (node (lf 2751782949) (lf 9298077842039919706156) (lf 2751782949) (lf 2751782949)) (node (lf 100344237589254090412032012) (lf 1144046255204139120) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958119) (lf 7010591495007622332442) (lf 1958119) (lf 1958119)) (lf 3252619))) (node (node (node (lf 79791760605869320014184452) (lf 102263507845178) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686313) (lf 7600977394952135344186) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587159) (lf 124807858077766) (lf 48934106587159) (lf 48934106587159)) (node (lf 1024123) (lf 936852087726800934) (lf 1024123) (lf 1024123))) (node (node (lf 1204243) (lf 1135039056419192944) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 1080976068271833164) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018385) (lf 990868890144440332) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 990910677894529112) (lf 3227925) (lf 3227925))) (node (node (lf 1279072873654468628) (lf 139646433132572) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 118211393151171) (lf 1080990361923141716) (lf 118211393151171) (lf 118211393151171)) (node (lf 1007659) (lf 855765299369590804) (lf 1007659) (lf 1007659)) (lf 3457359)) (node (node (lf 15637749925) (lf 963864886311043116) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 140752723279892) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419314385) (lf 8117540254620284813338) (lf 141303419314385) (lf 141303419314385)) (lf 3539325))) (node (node (node (lf 1006739467) (lf 963883579015348302) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 9298086856935755857978) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004270018969750) (lf 666609716973174796) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104664395965) (lf 1153030368069730352) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 46732801187861) (lf 1144008871808172060) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399665325) (lf 8855473095452583051340) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280644) (lf 1153022669206519822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 1153049060707205182) (lf 3195173) (lf 3195173))) (node (node (lf 104464343318670) (lf 1135032458745249820) (lf 104464343318670) (lf 104464343318670)) (node (lf 7047028805) (lf 9371981935014948159574) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 140748227002390) (lf 8389533805) (lf 8389533805)) (lf 3342687)) (node (node (lf 12550758563) (lf 1135001672419835948) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967751) (lf 17181728928) (lf 131405666967751) (lf 131405666967751)) (node (lf 679987) (lf 140749300826160) (lf 679987) (lf 679987)) (lf 8926461980)))) (node (node (node (node (lf 1597573) (lf 1144008872278605868) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 927840487338524724) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178595473) (lf 1022421581366280248) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566517) (lf 990900780410830918) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891447050372) (lf 1035945571099918422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 1135009369001033786) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832722075) (lf 7231916387398939181068) (lf 14832722075) (lf 14832722075)) (node (lf 140204243271870) (lf 1153029269094957112) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3825410069) (lf 1080966172666970140) (lf 3825410069) (lf 3825410069)) (node (lf 21475344440) (lf 113257751511118) (lf 21475344440) (lf 21475344440)) (node (lf 9076870068535266394278) (lf 828750302298963988) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359031) (lf 990910671586295896) (lf 3359031) (lf 3359031))) (node (node (lf 125906229436579) (lf 8412553061706957799468) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893198019) (lf 9371981942711529554020) (lf 13893198019) (lf 13893198019)) (node (lf 7584211047) (lf 1153040261929697302) (lf 7584211047) (lf 7584211047)) (lf 3285391))) (node (node (node (lf 1613957) (lf 1144013270325116980) (lf 1613957) (lf 1613957)) (node (lf 855780697633505422) (lf 1080962874132398132) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 48933972369429) (lf 118759873273944) (lf 48933972369429) (lf 48933972369429)) (node (lf 974951) (lf 7231952429390097743908) (lf 974951) (lf 974951))) (node (node (lf 3288473613) (lf 1080989263820882020) (lf 3288473613) (lf 3288473613)) (node (lf 466969) (lf 9372080998813587701818) (lf 466969) (lf 466969)) (node (lf 68725718491165) (lf 8117423153333391573004) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227913) (lf 990896384243367998) (lf 3227913) (lf 3227913))) (node (node (lf 1270030489893355530) (lf 1035941170838618140) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 125907840311491) (lf 117655797940308) (lf 125907840311491) (lf 125907840311491)) (node (lf 1049465172316979368) (lf 7969822183543728963604) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260741)) (node (node (lf 3288670245) (lf 8412643133699505373228) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114897932) (lf 1022418279878557708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974385) (lf 972880883940524058) (lf 1974385) (lf 1974385)) (lf 3449251))) (node (node (node (lf 1646727) (lf 1144016568994218042) (lf 1646727) (lf 1646727)) (node (lf 1080961228892078224) (lf 8412634134196832010298) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106488855) (lf 990910671921840216) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347548) (lf 8117423167627042734118) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10134659219) (lf 138547525812344) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124557991190806554) (lf 963882476886474828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457348688) (lf 1153002877996924942) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211543) (lf 17181409374) (lf 3211543) (lf 3211543))) (node (node (lf 10805797015) (lf 1080981565829988380) (lf 10805797015) (lf 10805797015)) (node (lf 7896134315035445444742) (lf 1144046255204073556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 8117504222524730900500) (lf 1941731) (lf 1941731)) (lf 3424597)) (node (node (lf 1400875) (lf 1080958476085887020) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1022435872735952918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014928) (lf 140747823890458) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3441023))) (node (node (node (lf 9597722763) (lf 117653516222469) (lf 9597722763) (lf 9597722763)) (node (lf 11363716796102272647188) (lf 1035930175722389562) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882133) (lf 6789095450437302304780) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153060609204125884) (lf 1153035865627951152) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 99516071190675) (lf 98961684070428) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916332548268) (lf 1080976068808933452) (lf 103916332548268) (lf 103916332548268)) (node (lf 134705812644037) (lf 8117459183229922230286) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326247) (lf 140750642462788) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 1135033558256893980) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1135024762164019286) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 846777895082197014) (lf 7315693645) (lf 7315693645)) (lf 3473761)) (node (node (lf 26941055131661) (lf 7600896326860307644468) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781587041621250719886) (lf 1022424878559035428) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 972878685319921720) (lf 2007251) (lf 2007251)) (lf 810742499852582956)))) (node (node (node (node (lf 1597579) (lf 927840488210939956) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 98962489638964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080978823360118928) (lf 972878681226281016) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980549861) (lf 114359947477072) (lf 16980549861) (lf 16980549861))) (node (node (lf 9961593089371192508422) (lf 117656804851798) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857884217955877012) (lf 1026922977675739194) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120960373571738) (lf 7010591487311040937996) (lf 120960373571738) (lf 120960373571738)) (node (lf 17249059068) (lf 8560226100085774745656) (lf 17249059068) (lf 17249059068))) (node (node (lf 10805780631) (lf 927853678659469340) (lf 10805780631) (lf 10805780631)) (node (lf 1597507) (lf 8855473096552094679118) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 972865490375082004) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391803) (lf 140752253075548) (lf 3391803) (lf 3391803))) (node (node (lf 8412490009117514285188) (lf 9371783753541599313964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663115) (lf 9372081021903331885156) (lf 1663115) (lf 1663115)) (node (lf 7449927759) (lf 103364831690778) (lf 7449927759) (lf 7449927759)) (lf 3457393))) (node (node (node (lf 581639) (lf 963872583764852794) (lf 581639) (lf 581639)) (node (lf 1071961176731336846) (lf 9371972909123995729972) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 48933972254741) (lf 1044959920871243838) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 7969876235535350530084) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715087) (lf 1144039658604183652) (lf 10805715087) (lf 10805715087)) (node (lf 8120639541) (lf 8412643151291691417676) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 8117450174931155845132) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 107764756758596) (lf 3260685) (lf 3260685))) (node (node (lf 1269899) (lf 1144027563506122780) (lf 1269899) (lf 1269899)) (node (lf 1026930679425286276) (lf 126450683084884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893027) (lf 936852086518841364) (lf 893027) (lf 893027)) (lf 3342663)) (node (node (lf 7046832169) (lf 9371873825534146887724) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 1044959917650018318) (lf 112713566560397) (lf 112713566560397)) (node (lf 111225344864161882050265136) (lf 7674701303260138422298) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3187075))) (node (node (node (lf 1646725) (lf 1080976069681348684) (lf 1646725) (lf 1646725)) (node (lf 483379) (lf 9298077849736501100602) (lf 483379) (lf 483379)) (node (lf 135804250415303) (lf 1044959922616074328) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347548) (lf 846777896827027504) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403111059) (lf 918828887084204060) (lf 10403111059) (lf 10403111059)) (node (lf 103916399583387) (lf 9371909871923351961676) (lf 103916399583387) (lf 103916399583387)) (node (lf 843875) (lf 792721504877281294) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 7674737351848366751806) (lf 3326231) (lf 3326231))) (node (node (lf 12819112087) (lf 125351037239324) (lf 12819112087) (lf 12819112087)) (node (lf 8486466157489704943750) (lf 1026938369496318038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 990873288190951444) (lf 1958091) (lf 1958091)) (lf 3359063)) (node (node (lf 10994520700901422022666) (lf 8486529189186280128556) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1695823) (lf 1022418280818081818) (lf 1695823) (lf 1695823)) (node (lf 9445818464106941382832) (lf 140748495519780) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 8926167047))) (node (node (node (lf 10403045515) (lf 9060483156) (lf 10403045515) (lf 10403045515)) (node (lf 103915996995749) (lf 1144016568389894202) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426865737) (lf 828750301762093068) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826438225983) (lf 855787295641944120) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 98966046916740) (lf 1035926877187244060) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551150149804) (lf 9372081008709192351820) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074085041039229092) (lf 972855591146553358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 972886377472131142) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 1144046255204073500) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 1135032458745249888) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 891816090379272214) (lf 7315497005) (lf 7315497005)) (lf 3391845)) (node (node (lf 11068532859376786292748) (lf 9371783757939645825076) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 1044959919126413348) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 104466222415934) (lf 2023603) (lf 2023603)) (lf 94566926155820))))) (node (node (node (node (node (lf 155659) (lf 1026915282100977708) (lf 155659) (lf 155659)) (node (lf 103915460059301) (lf 8855355988668131672116) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192783) (lf 1044959919260631078) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 127555966599272) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 8053751815) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 963872582892437562) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564376776) (lf 87970326233100) (lf 14564376776) (lf 14564376776)) (node (lf 115457101795695841518534718) (lf 103366441812024) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429659287) (lf 918836583665713180) (lf 14429659287) (lf 14429659287)) (node (lf 8523341883) (lf 1144027563506171982) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 1153049057485979662) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 972891875030270032) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 810742497369554988) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 131949449314400) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 140750106050582) (lf 16980484325) (lf 16980484325)) (lf 3424615))) (node (node (node (lf 106501) (lf 98964972765236) (lf 106501) (lf 106501)) (node (lf 16040468647) (lf 963869282746941492) (lf 16040468647) (lf 16040468647)) (node (lf 5704933443) (lf 1044959920468590648) (lf 5704933443) (lf 5704933443)) (node (lf 8121147495) (lf 120957017243740) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706443) (lf 8926462048) (lf 13892706443) (lf 13892706443)) (node (lf 4228177943) (lf 9298194943326812946490) (lf 4228177943) (lf 4228177943)) (node (lf 53332555767837) (lf 936852085981970444) (lf 53332555767837) (lf 53332555767837)) (node (lf 3416479) (lf 1153040264211398712) (lf 3416479) (lf 3416479))) (node (node (lf 14563877013) (lf 112158239719452) (lf 14563877013) (lf 14563877013)) (node (lf 13624729795) (lf 9372026966613175435342) (lf 13624729795) (lf 13624729795)) (node (lf 108807751488355205353373736) (lf 8117315071340380995604) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3350935)) (node (node (lf 15503515811) (lf 8412634126500250615852) (lf 15503515811) (lf 15503515811)) (node (lf 51132727140365) (lf 1144040757646000230) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974511) (lf 8117360110635189665818) (lf 1974511) (lf 1974511)) (lf 3391859))) (node (node (node (lf 204807) (lf 1035930177937129530) (lf 204807) (lf 204807)) (node (lf 7583703081) (lf 1135006070466347060) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400518164) (lf 1044959921273897028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872496543863466033208) (lf 7969822193439333613606) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11879587985) (lf 131950321795184) (lf 11879587985) (lf 11879587985)) (node (lf 101716906541208) (lf 112156629172300) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576329145188270158) (lf 1153035863212032012) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3326223) (lf 972891881338503248) (lf 3326223) (lf 3326223))) (node (node (lf 51129237069845) (lf 131948912214044) (lf 51129237069845) (lf 51129237069845)) (node (lf 98530627489893313900199942) (lf 125352379449428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 7674701299961603538964) (lf 909387) (lf 909387)) (lf 3539277)) (node (node (lf 15637749927) (lf 1144008871808499756) (lf 15637749927) (lf 15637749927)) (node (lf 130306960662733) (lf 1022424877485293588) (lf 130306960662733) (lf 130306960662733)) (node (lf 141303419363505) (lf 8117459189826991996954) (lf 141303419363505) (lf 141303419363505)) (lf 3441021))) (node (node (node (lf 1646745) (lf 1144026464464650316) (lf 1646745) (lf 1646745)) (node (lf 12550824083) (lf 8486430117691059191866) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 8117206980551277395980) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224653501) (lf 1153025970023153712) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7748434236364146507923) (lf 1026915279751708700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844155546) (lf 1135019264605683788) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1876069) (lf 1153012773601722382) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 1153040264614051902) (lf 3473693) (lf 3473693))) (node (node (lf 12819030159) (lf 1035953265466703900) (lf 12819030159) (lf 12819030159)) (node (lf 7047028807) (lf 1026938370838528086) (lf 7047028807) (lf 7047028807)) (node (lf 1071986468854513834) (lf 855771900197453846) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3244383)) (node (node (lf 1400995) (lf 9371981911925203976236) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465414) (lf 124807858618438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974931) (lf 990883188224786470) (lf 974931) (lf 974931)) (lf 8926265372)))) (node (node (node (node (lf 548899) (lf 1135001672419213317) (lf 548899) (lf 548899)) (node (lf 103915728511117) (lf 7896134304032744914996) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 140752723509296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131061) (lf 140750240350270) (lf 8121131061) (lf 8121131061))) (node (node (lf 112711552835723) (lf 139646903238740) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460773) (lf 1035930175722487866) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311374549144) (lf 846767998806310924) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061708850118846) (lf 1153025970560024632) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1677910037) (lf 102261024309276) (lf 1677910037) (lf 1677910037)) (node (lf 2089151) (lf 9298122896727891165262) (lf 2089151) (lf 2089151)) (node (lf 131407143297191) (lf 6789095454835348815892) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 1044949469739335760) (lf 3473717) (lf 3473717))) (node (node (lf 88255274414891845003001860) (lf 7600896322462261133356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 139646433427552) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 1153030366324899862) (lf 16980484269) (lf 16980484269)) (lf 3391851))) (node (node (node (lf 1155205) (lf 98964972961844) (lf 1155205) (lf 1155205)) (node (lf 12819194023) (lf 9298122882434240004148) (lf 12819194023) (lf 12819194023)) (node (lf 1728707) (lf 124807321976894) (lf 1728707) (lf 1728707)) (node (lf 8523800663) (lf 8560036937906308562980) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140973581) (lf 138547525812320) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 9372026955618059157562) (lf 1515577) (lf 1515577)) (node (lf 68725718556749) (lf 140750105968652) (lf 68725718556749) (lf 68725718556749)) (node (lf 3383707) (lf 891817192441036862) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 963883575726948380) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 117654187327572) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080992019110461640) (lf 846777894947979284) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473729)) (node (node (lf 3288670247) (lf 9371864818334892130348) (lf 3288670247) (lf 3288670247)) (node (lf 100344827885064449117683724) (lf 9372081028500401651824) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718415) (lf 8117396139432208695322) (lf 17114718415) (lf 17114718415)) (lf 3375481))) (node (node (node (lf 1187975) (lf 102263642062906) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 918836584202731578) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 140751447810128) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040507) (lf 972880884745830438) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 1144046255673950320) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 112158239785036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555800657) (lf 1153042460281896972) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 118759873036376) (lf 3277077) (lf 3277077))) (node (node (lf 1279072873654468620) (lf 117654187327516) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 127007486173379) (lf 1144040757645852756) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 1153025968144105492) (lf 614443) (lf 614443)) (lf 3244369)) (node (node (lf 12416589993) (lf 9298122878036193493036) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629901) (lf 1022401787874983958) (lf 130306960629901) (lf 130306960629901)) (node (lf 141303419314353) (lf 1153040262198132762) (lf 141303419314353) (lf 141303419314353)) (lf 3359103))) (node (node (node (lf 1812045835) (lf 1080977169192976462) (lf 1812045835) (lf 1812045835)) (node (lf 31339638464533) (lf 9371873833230728282170) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 846759202713157644) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104127525053) (lf 7969930285327948841008) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 83417800140907063963435012) (lf 837768490630152220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139100906021045) (lf 1035940072535146572) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 140750105985038) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 1153035866970128452) (lf 3227941) (lf 3227941))) (node (node (lf 104464343285902) (lf 1144039658134208540) (lf 104464343285902) (lf 104464343285902)) (node (lf 5973352521) (lf 1080981566367072342) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 8117315072439892623382) (lf 7584194637) (lf 7584194637)) (lf 3375457)) (node (node (lf 12550758539) (lf 1144008871808794668) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 1022408385884373028) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 103366442352696) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9060679708)))) (node (node (node (node (lf 1138823) (lf 1144008872412823596) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 9298086853637220974644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178579145) (lf 1022424879901212728) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852564565) (lf 140750777221190) (lf 7852564565) (lf 7852564565))) (node (node (lf 918828891648401540) (lf 1080981567239487574) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424759972) (lf 1144016568389992506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14765670602) (lf 8117360102938608271372) (lf 14765670602) (lf 14765670602)) (node (lf 141304359002353) (lf 7969930289725995352120) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 5972893717) (lf 102262634922012) (lf 5972893717) (lf 5972893717)) (node (lf 21475344432) (lf 1135020364117311566) (lf 21475344432) (lf 21475344432)) (node (lf 9076870067985174806694) (lf 103364831641620) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408183) (lf 1153042465382170712) (lf 3408183) (lf 3408183))) (node (node (lf 99517413531813) (lf 8486340038001930223660) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695947) (lf 9372026978707803340900) (lf 1695947) (lf 1695947)) (node (lf 8523751535) (lf 140747555454998) (lf 8523751535) (lf 8523751535)) (lf 3375473))) (node (node (node (lf 122887) (lf 1144013270459334708) (lf 122887) (lf 122887)) (node (lf 1071961176731369638) (lf 98964100350004) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 46734814781461) (lf 127558584074344) (lf 46734814781461) (lf 46734814781461)) (node (lf 974935) (lf 8117396144929766834212) (lf 974935) (lf 974935))) (node (node (lf 5435957261) (lf 125353252028516) (lf 5435957261) (lf 5435957261)) (node (lf 991289) (lf 927853679062138956) (lf 991289) (lf 991289)) (node (lf 16980353229) (lf 855760901323079692) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 104466221875262) (lf 3260681) (lf 3260681))) (node (node (lf 12550627475) (lf 1080977167783411740) (lf 12550627475) (lf 12550627475)) (node (lf 125907840344261) (lf 1135024762163740756) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992019110232232) (lf 8117396136133673811988) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3211591)) (node (node (lf 3825541157) (lf 8486430109994477797420) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082885) (lf 1044959917515800588) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 990895282450038810) (lf 62129454063665) (lf 62129454063665)) (lf 3473785))) (node (node (node (lf 1187973) (lf 112159112298572) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 8486421110491804434490) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1022438076188426328) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065756268) (lf 1153025969352065062) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403094675) (lf 139646433427461) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 8855401037858544992332) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401457315920) (lf 6124994650483552600078) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227927) (lf 140753059151976) (lf 3227927) (lf 3227927))) (node (node (lf 10805797007) (lf 117655797940252) (lf 10805797007) (lf 10805797007)) (node (lf 8486430125394151096454) (lf 138546787582036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 1153035863748902932) (lf 1941707) (lf 1941707)) (lf 3473749)) (node (node (lf 3959791659) (lf 94566053838892) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132620) (lf 124804636852246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464107210014896) (lf 1153049058291286042) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3473791))) (node (node (node (lf 10403029131) (lf 117653516222471) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447603) (lf 1080966172667183162) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769431) (lf 8117261023746805940236) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060608667254972) (lf 1153040263674527792) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 810731505810817156) (lf 963869282075574300) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138551150198964) (lf 9372026965513663807564) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108474179749) (lf 1153030365788028942) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244331) (lf 8117504250012521594950) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 1144040757645852700) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 1144031961552978006) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 7969822184643240591382) (lf 7315693613) (lf 7315693613)) (lf 3490145)) (node (node (lf 24741897609229) (lf 7896044232040197341236) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074416656526) (lf 1022425978070679588) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007219) (lf 990893083829436472) (lf 2007219) (lf 2007219)) (lf 837764097616855084)))) (node (node (node (node (lf 1335443) (lf 98964972666932) (lf 1335443) (lf 1335443)) (node (lf 11879669927) (lf 1080962874132299828) (lf 11879669927) (lf 11879669927)) (node (lf 1080978823360086160) (lf 972878682836893752) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16980549813) (lf 140751448309840) (lf 16980549813) (lf 16980549813))) (node (node (lf 1216014781417381894) (lf 125351037239303) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 9002857885867424645268) (lf 9298185936127558189114) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14094516378) (lf 7231952416195958210572) (lf 14094516378) (lf 14094516378)) (node (lf 141304291885296) (lf 1153035866164822072) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12416393367) (lf 112155823800348) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 1035941172046774350) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 990879888884596756) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 140753058463838) (lf 3440955) (lf 3440955))) (node (node (lf 8412526037914533249156) (lf 7600977387255553949740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 1080990362460094566) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 990879889287249946) (lf 8523735119) (lf 8523735119)) (lf 3482023))) (node (node (node (lf 1171591) (lf 102263507648570) (lf 1171591) (lf 1171591)) (node (lf 1071961176328683662) (lf 8855473082258443518004) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 51132995510293) (lf 140752723623998) (lf 51132995510293) (lf 51132995510293)) (node (lf 139654554501334) (lf 1153040262869221412) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14026940559) (lf 1144039658134208519) (lf 14026940559) (lf 14026940559)) (node (lf 12416614568) (lf 927853681478058060) (lf 12416614568) (lf 12416614568)) (node (lf 69825498701903) (lf 1153029266142167052) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 140750643232836) (lf 3162383) (lf 3162383))) (node (node (lf 1532059) (lf 117653516222492) (lf 1532059) (lf 1532059)) (node (lf 1026932878448541828) (lf 131948912312404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1007725) (lf 972880883537870868) (lf 1007725) (lf 1007725)) (lf 3375437)) (node (node (lf 7046897705) (lf 963864884029325356) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 140752723230734) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510795824) (lf 7969849208440028119066) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3219847))) (node (node (node (lf 1253521) (lf 112158239719429) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 9371864826031473524794) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 140751984681048) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585663037532) (lf 7231952435987167510576) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12013723795) (lf 927836086473162780) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 1026932871938179148) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 103364831592462) (lf 1876195) (lf 1876195)) (node (lf 3162395) (lf 7969930293024530235454) (lf 3162395) (lf 3162395))) (node (node (lf 12819112079) (lf 131948912312348) (lf 12819112079) (lf 12819112079)) (node (lf 1646665) (lf 1080981565830070358) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 140747421237268) (lf 1958059) (lf 1958059)) (lf 3424599)) (node (node (lf 1417387) (lf 1026915281094344748) (lf 1417387) (lf 1417387)) (node (lf 52232238784583) (lf 124805576917028) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818463007429755056) (lf 792724804620124198) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 8926461959))) (node (node (node (lf 11476885643) (lf 125353251864660) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995733) (lf 963872581281824826) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426865689) (lf 103364831576076) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902529118) (lf 882808893406216248) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 98966248267908) (lf 1080962874132037660) (lf 98966248267908) (lf 98966248267908)) (node (lf 1564735) (lf 963883575726997582) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 1153040261392826382) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506477) (lf 1153040265150922822) (lf 3506477) (lf 3506477))) (node (node (lf 11476983971) (lf 138546787581980) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 1144039658134208608) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 936852086653059094) (lf 16175177957) (lf 16175177957)) (lf 3424613)) (node (node (lf 11068532857727317475340) (lf 7600977391653600460852) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412365) (lf 140752723410980) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 114361827065936) (lf 1859795) (lf 1859795)) (lf 963864887183458348))))) (node (node (node (node (node (lf 286731) (lf 1035922481221517356) (lf 286731) (lf 286731)) (node (lf 103915728511141) (lf 918833288083767348) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412305) (lf 140752723427366) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389599349) (lf 17181409440) (lf 8389599349) (lf 8389599349))) (node (node (lf 80999653353768227677749252) (lf 9060679764) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702591025317) (lf 9298122885732774887482) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311374549144) (lf 140748226920460) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953199) (lf 140750106329144) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14429642899) (lf 927843783054671900) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 8412679181188222074958) (lf 1564859) (lf 1564859)) (node (lf 108203214782563297027211302) (lf 720658413683654676) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 1153040265822011472) (lf 3375413) (lf 3375413))) (node (node (lf 55528894341157) (lf 8412526040109193527340) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1135039055815114848) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 8117423158830949711894) (lf 15906676941) (lf 15906676941)) (lf 3457383))) (node (node (node (lf 172037) (lf 98965106982964) (lf 172037) (lf 172037)) (node (lf 12819243151) (lf 8412679166894570913844) (lf 12819243151) (lf 12819243151)) (node (lf 1761491) (lf 140749837197368) (lf 1761491) (lf 1761491)) (node (lf 8121147479) (lf 140752253616220) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 8053850119) (lf 13892706443) (lf 13892706443)) (node (lf 11437512784544570687526) (lf 9371981919621785370682) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 68725987057741) (lf 972880883000999948) (lf 68725987057741) (lf 68725987057741)) (node (lf 3449251) (lf 990893079400251448) (lf 3449251) (lf 3449251))) (node (node (lf 12416458905) (lf 1135019264605519900) (lf 12416458905) (lf 12416458905)) (node (lf 14161600707) (lf 1135020364117508174) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404901) (lf 6789194534027151147028) (lf 132506789404901) (lf 132506789404901)) (lf 3375425)) (node (node (lf 1035920284480454790) (lf 8855355984270085161004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132458639373) (lf 9372081023002843512934) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718439) (lf 1153018271965249562) (lf 17114718439) (lf 17114718439)) (lf 3424627))) (node (node (node (lf 598023) (lf 1080966174076698682) (lf 598023) (lf 598023)) (node (lf 7583703057) (lf 1144013269855305780) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 140752723673156) (lf 1761367) (lf 1761367)) (node (lf 13872496543862660726840) (lf 8117396146029278461990) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14027071633) (lf 131949449314311) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 1026932871938080844) (lf 1531963) (lf 1531963)) (node (lf 53332690051161) (lf 8117540246923703418892) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178773) (lf 1044949475376562256) (lf 3178773) (lf 3178773))) (node (node (lf 51129237069837) (lf 8053751836) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821735768226848774) (lf 1135032458745249876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909355) (lf 7969849205141493235732) (lf 909355) (lf 909355)) (lf 3359055)) (node (node (lf 11879653541) (lf 963864884700430380) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 1022435872601735188) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419347153) (lf 8117504225823265783834) (lf 141303419347153) (lf 141303419347153)) (lf 3473789))) (node (node (node (lf 1646761) (lf 1144026464598868044) (lf 1646761) (lf 1646761)) (node (lf 837768498751226002) (lf 8855364999165921312826) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068054) (lf 720657313635139596) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224522429) (lf 7969876242132420296752) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1220629) (lf 94566053412892) (lf 1220629) (lf 1220629)) (node (lf 846779546229620890) (lf 1144026463994642508) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 64328477483045) (lf 1153018271159943182) (lf 64328477483045) (lf 64328477483045)) (node (lf 3490077) (lf 990896377935134782) (lf 3490077) (lf 3490077))) (node (node (lf 87971266216078) (lf 1080989262411497500) (lf 87971266216078) (lf 87971266216078)) (node (lf 5436416069) (lf 9371972927815693402198) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 972865490509299734) (lf 1941613) (lf 1941613)) (lf 3277151)) (node (node (lf 1532075) (lf 1080958476622889004) (lf 1532075) (lf 1532075)) (node (lf 100949364644900102929465358) (lf 124809335013468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974899) (lf 140748629737510) (lf 974899) (lf 974899)) (lf 9060483100)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135001673023848492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812916909) (lf 927840485727911988) (lf 130304812916909) (lf 130304812916909)) (node (lf 132505178595533) (lf 103366441852984) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389566565) (lf 972885282389688388) (lf 8389566565) (lf 8389566565))) (node (node (lf 774698310208405636) (lf 117654187327493) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460757) (lf 1080966172667281466) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564262040) (lf 8117315066942334484492) (lf 14564262040) (lf 14564262040)) (node (lf 140754603131070) (lf 7969876246530466807864) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 3825410071) (lf 1026922976333217820) (lf 3825410071) (lf 3825410071)) (node (lf 4228325425) (lf 9371909873022863589454) (lf 4228325425) (lf 4228325425)) (node (lf 135805189808295) (lf 8117261028144852451348) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506485) (lf 140751447769168) (lf 3506485) (lf 3506485))) (node (node (lf 99517413499043) (lf 7896044227642150830124) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679563) (lf 1144052852273938528) (lf 1679563) (lf 1679563)) (node (lf 15906480301) (lf 1153035863883120662) (lf 15906480301) (lf 15906480301)) (lf 3457387))) (node (node (node (lf 1220741) (lf 98964099989511) (lf 1220741) (lf 1220741)) (node (lf 12819193999) (lf 9371909858729212428340) (lf 12819193999) (lf 12819193999)) (node (lf 1728659) (lf 118759873077336) (lf 1728659) (lf 1728659)) (node (lf 1040503) (lf 1153018272636338212) (lf 1040503) (lf 1040503))) (node (node (lf 3288473615) (lf 139646433230853) (lf 3288473615) (lf 3288473615)) (node (lf 466997) (lf 1135009369001230394) (lf 466997) (lf 466997)) (node (lf 51132995575837) (lf 7674701295563557027852) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178761) (lf 936853188714823742) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 113256140750876) (lf 32437539397651) (lf 32437539397651)) (node (lf 97926090784102505085681668) (lf 1035945568885194836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992019110461608) (lf 7010591491709087449108) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522881)) (node (node (lf 3825541159) (lf 7896134299634698403884) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947084) (lf 1144052852273938552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2089199) (lf 1153022670011826202) (lf 2089199) (lf 2089199)) (lf 3408249))) (node (node (node (lf 1253511) (lf 1135009369605242938) (lf 1253511) (lf 1253511)) (node (lf 16174686381) (lf 7896125300132025040954) (lf 16174686381) (lf 16174686381)) (node (lf 65427317923927) (lf 140752723771472) (lf 65427317923927) (lf 65427317923927)) (node (lf 1007675) (lf 103365233852454) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 1144046255808168048) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 1135019264605585484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600517712) (lf 140746884366348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326229) (lf 140751985410136) (lf 3326229) (lf 3326229))) (node (node (lf 10478164980977407000588) (lf 1026938369496236060) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127008023044291) (lf 131949449314388) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 1153029266679037972) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375445)) (node (node (lf 15637815465) (lf 9371909854331165917228) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 124807187447830) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789224625) (lf 990876586725834778) (lf 132506789224625) (lf 132506789224625)) (lf 3383707))) (node (node (node (lf 2885787659) (lf 1080977169327194190) (lf 2885787659) (lf 2885787659)) (node (lf 11363716797751741530148) (lf 963872580610719802) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777753) (lf 8117243009348296425484) (lf 1777753) (lf 1777753)) (node (lf 1153060609204256988) (lf 8117504237917893689392) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 83418980732527781374738436) (lf 918833285130780700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139100906021037) (lf 9298194953222417596492) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 1153025967741452302) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 1153040265016705092) (lf 3309861) (lf 3309861))) (node (node (lf 104463940632718) (lf 1080990361923141660) (lf 104463940632718) (lf 104463940632718)) (node (lf 7047094345) (lf 9298239994716249522262) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 1153012774138593302) (lf 7584194605) (lf 7584194605)) (lf 3408225)) (node (node (lf 1417261) (lf 9372080991117006307372) (lf 1417261) (lf 1417261)) (node (lf 1071971074416656582) (lf 1022418281489170468) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023669) (lf 855785095008075832) (lf 2023669) (lf 2023669)) (lf 139646903238684)))) (node (node (node (node (lf 1204363) (lf 837768495663366196) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 9371873829932193398836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080978823360118984) (lf 1022425979412856888) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852564533) (lf 972891879459455056) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171471) (lf 1080981567373705302) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 8486529196882861523002) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14765670554) (lf 1153018271025725452) (lf 14765670554) (lf 14765670554)) (node (lf 141304291885296) (lf 8117504242315940200504) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 5973155865) (lf 1135009369000722460) (lf 5973155865) (lf 5973155865)) (node (lf 175926021652528) (lf 1144027563506270286) (lf 175926021652528) (lf 175926021652528)) (node (lf 1908841) (lf 855771900063236116) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 140751984640088) (lf 3424567) (lf 3424567))) (node (node (lf 125906229502117) (lf 837764096744439852) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 1135032458745413732) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 1153049058022850582) (lf 7584211023) (lf 7584211023)) (lf 3408241))) (node (node (node (lf 188423) (lf 927843786745823290) (lf 188423) (lf 188423)) (node (lf 1071953479747289230) (lf 1135006070466150452) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 51133264076869) (lf 17181409379) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114783975) (lf 1153022670682914852) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219409) (lf 125352379449351) (lf 5436219409) (lf 5436219409)) (node (lf 3825639465) (lf 7896134317226884448332) (lf 3825639465) (lf 3825639465)) (node (lf 16913244364) (lf 1153025967607234572) (lf 16913244364) (lf 16913244364)) (node (lf 3293449) (lf 140750240579646) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 113257751363612) (lf 1269907) (lf 1269907)) (node (lf 918844288368394372) (lf 1144031961552699476) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992018976014504) (lf 8560117993903508357140) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3227975)) (node (node (lf 7046766629) (lf 8855364991469339918380) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301387) (lf 140752723214348) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488510992464) (lf 103364428546074) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506553))) (node (node (node (lf 1253509) (lf 112159246516300) (lf 1253509) (lf 1253509)) (node (lf 434227) (lf 8855355991966666555450) (lf 434227) (lf 434227)) (node (lf 103367511432038939215151174) (lf 118753900347480) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065756252) (lf 8560262118987189125158) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12013707411) (lf 139646903238776) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559963) (lf 963882478497087564) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401323098192) (lf 1153003977508569102) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277079) (lf 7674728344649111994430) (lf 3277079) (lf 3277079))) (node (node (lf 12819112091) (lf 1135024762163740700) (lf 12819112091) (lf 12819112091)) (node (lf 8486466154191170060422) (lf 139646433427540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 8117540251321749930004) (lf 1941675) (lf 1941675)) (lf 3490133)) (node (node (lf 3959775267) (lf 1135001672419639340) (lf 3959775267) (lf 3959775267)) (node (lf 8707854107422429315212) (lf 140752723296278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8892402629997261095088) (lf 747687708834709540) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3506559))) (node (node (node (lf 11476770955) (lf 117656804573268) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 102262635135034) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769429) (lf 693631314737446924) (lf 66526963769429) (lf 66526963769429)) (node (lf 1139544861982818492) (lf 1153042462697816112) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 83572884127876) (lf 98962489376796) (lf 83572884127876) (lf 83572884127876)) (node (lf 138551150198956) (lf 1135019264605880396) (lf 138551150198956) (lf 138551150198956)) (node (lf 134705543946405) (lf 8117504219226196017166) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375405) (lf 936857580453101638) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 131949449314332) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 9372081014206750490710) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 8117396137233185439766) (lf 8389501005) (lf 8389501005)) (lf 3514795)) (node (node (lf 26941055082509) (lf 837768493180338228) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416623758) (lf 1022435873675477028) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023651) (lf 101165807943736) (lf 2023651) (lf 2023651)) (lf 918828890909671468)))) (node (node (node (node (lf 1597587) (lf 98961684070407) (lf 1597587) (lf 1597587)) (node (lf 12819243179) (lf 98964100251700) (lf 12819243179) (lf 12819243179)) (node (lf 1080978823225868432) (lf 990893079735795768) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16443547829) (lf 990910676015480920) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187983) (lf 125353386082400) (lf 1187983) (lf 1187983)) (node (lf 4228325415) (lf 9371972912422530613306) (lf 4228325415) (lf 4228325415)) (node (lf 1810525) (lf 8117396131735627300876) (lf 1810525) (lf 1810525)) (node (lf 17249059056) (lf 8117540271112959230008) (lf 17249059056) (lf 17249059056))) (node (node (lf 14563877015) (lf 963882476215304220) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 9371981930616901648462) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 87970863104020) (lf 66528037642341) (lf 66528037642341)) (lf 3473723)) (node (node (lf 8412526040113556504708) (lf 918828887621337132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 9298240003512342544486) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 140748227035162) (lf 16175194343) (lf 16175194343)) (lf 3506545))) (node (node (node (lf 1237127) (lf 102263641866298) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 9371981916323250487348) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 1022425980218163268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66527500640313) (lf 1153042461892509732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715085) (lf 1080990363332509798) (lf 10805715085) (lf 10805715085)) (node (lf 12416614552) (lf 9298086866831360507980) (lf 12416614552) (lf 12416614552)) (node (lf 69825364418639) (lf 8117459182130410602508) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 972886383780364358) (lf 3211535) (lf 3211535))) (node (node (lf 12550627475) (lf 6443139100) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878649892996) (lf 8053850196) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893003) (lf 990895282047385620) (lf 893003) (lf 893003)) (lf 3440973)) (node (node (lf 11342766245) (lf 94564443127852) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 124805308383252) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488242360368) (lf 8117423161029972967450) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3375485))) (node (node (node (lf 1384593) (lf 112159112495180) (lf 1384593) (lf 1384593)) (node (lf 12148170915) (lf 927843783457488954) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 140752723837016) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 1153022671488221232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161207443) (lf 94563637493788) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 1035940071327137868) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 990879888481943566) (lf 1892579) (lf 1892579)) (node (lf 3244315) (lf 1153035866567475262) (lf 3244315) (lf 3244315))) (node (node (lf 10403111055) (lf 8053850140) (lf 10403111055) (lf 10403111055)) (node (lf 4899528773) (lf 117655798022230) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 8117261029244364079126) (lf 1859787) (lf 1859787)) (lf 3178841)) (node (node (lf 11611234467) (lf 9298185928430976794668) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 124805711134758) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 828753601639153702) (lf 974965) (lf 974965)) (lf 102263507337244))) (node (node (node (lf 13624369291) (lf 125351037140999) (lf 13624369291) (lf 13624369291)) (node (lf 103916265447589) (lf 8412679170193105797178) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769369) (lf 855771899526365196) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902529086) (lf 936852088934760504) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237015) (lf 98964099989532) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 113256140800078) (lf 516155) (lf 516155)) (node (lf 9003074083391570215076) (lf 990869989656068110) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 990900775981645894) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 139646433427484) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1080990361923141728) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 972880883672088598) (lf 16980517101) (lf 16980517101)) (lf 3457381)) (node (node (lf 97318390292645) (lf 918833285667848244) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 1022418281623388198) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 118759873577048) (lf 1859763) (lf 1859763)) (lf 94566926254124))))))
set_option maxRecDepth 524288 in
private def p27882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119623585f908c93f562d185649fa70e5c1c980228ca719343298fd19f3a3f3e326862b0b3219fa283c4db0a0d3f361c58fac8cbb184432e4fcb838a06fc27d478b8d5a1e2c2a74fc787363f1a7e4c07f027e3f1e1cc80229f8b0e441c680229f87124c1734fc1848616e27dfcf990fa53ef627084e300453eee31684bf0cf93ee63e387418f3a1d027dbc62f0cf93ed62b783ff071202141d74fb38b723ec63e087c30f2d3ebe64687949f5b163c6eb4fab8b2a3ea6326867e9f4f090c2de4fa589ba186c2c284fa9f471934181867e9f4313742c48dd69f3f04f43c64f9d9f261f327cdc6ad0f7e19527ccc7b30f093e5e2b58f958c96195233ec64d0cf93e4e3e787be9f2316ac0d34f8f8b562baa07ac02d01b203d235ac7930d693e3618f8354853b00c40df817703390a4e14985f505393e2e06281709f13109c24b40d981b2035c3014f8784ba0b827c2c07903d215927c1c50b06f2382a286c4df0a1a15927c0c17703350c96021832507160d4a7bfc1c1037e08526ebc1e10ac92d2e0ee8b4a835b06b40d98dd69c1701047054f7d8082070c0344f7981aa03d27bbc08f01223d7e0ee858f1e5b0e3c2b24e0b834e00841ab4b698b96107a5a5c5ab046d2c6e71585b51c39023e016808e8dd71ef4375401180820042575c1bf008205dc0d34011834e00440344a3d83c2086c10a82e700ea030404848c18b0a186c33848bf8a76196c3c8c7bf0d5a1c643d182cb0a9217b229dc53b0a8217b4165873f8f4e1ecc38e471b81a603ea353c4af065a185404284d909de1df435386f90e7e07f4371c54d0761121e02e84868ccb1d0c2a786a90f211116211847108ad106e4b78ba10cca0bf4317841b16d2193425d86810f9a1ab47bb876d169611c4268441b974225bc332862f05fa193446088bf084e3de47af8f61025a04dc09d813d08362a8424a825b093e0b3438c871b0d5a1a9437187270f7e11143e8814b06263cb434080e7055a0abc5cf84bd147a12d458d8b4b15d60d2c705802304be0a5a7afc96f1742199431782fd0c9a3d7c34087cd0d5a1db47be869f1c513df6213815b08ca3ddc23784d09ebf2e84332896f097a3d7c58d816308363dee2d883f89ef30184032806702e22e7434f82c3056a37e27b8c1370276008a7b0c4271e7612747a3c39906a93d163e787189e83193412d862f05a63d3433f4f3f8f9e1db220dc38f072a124c5758b1b095212f41fe8f09082f105c030841a97230ff41c483ae888b19343df8f2d173e1eb43a787070c0a187430d8b9d147a2e445a5862308ee09640758641088a13a41394f2d8956195c3088b4a9e43180424e4b7f83d607b44f1cf21093919965d086650e4e1ab438c87cd13c63d047af8b7f1541278e326812d027a2a841808f61059a151c2f3867e8ccb2e847b88aa10602199425e8b1b072a3cb424f8f3f173e278c5ce4f3f8cca2e8425e8b1b072a3cb424f896f1ee22a847a0812d0602193425a8b4b15d6382c34f8eb69c173d1c38c86ad0dc6052c0a680eb010a3d12332cba11ee22a847a0812d06020c5411f864d1e7e2e7c3328eb51e8e1c6c35287d10d06382c2c88f7582aa08e27a0cba106023d047ba4f7387fa134a7a0cf411ee63d7c75a86671dcd3dde2528b4a9eeb2e8434e8f739ebe3ba24f1c64d0c46181c32b87bf0d5a1c643e68f610a8e19fa332cba11ee22a84180831303ba199434e82f71d6d1996332861d173a0aec51e466583ba278c0f485630ac215742ab896f117e199433784b515d6024c0428cb69ee304f47b88f7296ff19345bf82fd1e912dfe3268b7f1ee7079c17441fd8af607f27b8c25d147a0c0c7b7c2af06253db612e829a9ed705a411381669ed311c426744f989ba13e27b3c6d50f561b027b2c185047e07e27a0c49f09320e3c7a04f63871e126a7b0c64d05960b3c2f3812d0d023d7e25e84bb16363cec5b44f5d8b160e3c33b8f5b8be6126a397c1d5059d1aae355872e9eb332343b64f578cb215041654f55884e3d4e1ca84949ea30e5424e4f4f8c2615e432a4f498c5e1a0279fc64d1e921ab43df8f3f0e361a943e886810d06177c29c86549e7f0b342f08f3e9e9b1f447a5c7c30e353d2632687190f9a0b342f3868083fb02140fe4f47859e0b340ea82591e8b278c1788a3c9e870ff42674f4195d612a44b74f3f859e150432a4f3d827a3cee1ca878d884e127215fc54f0fa21f0c3c642bd857e018c15e4f398c0e15dc32a4f3784b60b4279ac4750c4e3cce3068f3185761912793c727191b1f3c3e64b7f8c5e098c46086810cfa0bf42c8859d1636079c054823d047207040d3466596fe2a840f385650cc6199409e8c8c9e4b021463e4c8d893618041734c6d810a05325bfc64d16fe230445f830118da1a9438d8f251e4e2baa636c3010c9a2dfc39487d118da3cb4340862d19193cbe21384949e5b12ec646c495084e2da2636c8bf0cce198c25a856512de2bac0ee81e913c6024c189808518fa328c116815b191a0a8c6364f258e363c94331856503a63cae12d82ca9e4b1d4438d88c1117e3c942c2858d1722278c0ea82cf059604b42f085eb0936109c5a58b6908e20cb4794c4a1087d3c9e2c584b51e4b15940e981e503d20b3c791c12d09363c86216842f00450d6e192835a9e3f12e41c4834307c914be02e806304a514b629680670a5d) (q (ReplayFast.packedGroup 6 0x1554337507d8b5e3fca83ac5af0d2141be2759047887e1d5c3c05031894e401e2bb865a9eef162c25a866e8f270ff43c94f698b5a3fca7b0c4a31ed13d5e0e785309e83182c23b86409e6f0cb42754f1f88ea190245fc1cf0a690fc62ad83f08f9f0c7c1ab47c38b5a1a2a3dec4730c811ece32588be8f63192c7ab47ab849a41d23d4c4dd20dd03d609080f48a7b00b47bb453b8a7a14ea3d1c631200d1e760218f608d4f15ec353479b860a3d023c9c59b1e3d141626d85048f1300dc823478389b61ef2397c64f0e5d1df601490308cb3192c32c42cf8c9e0b3a275c4d909d503b601380ec8a07136c281418b8052062a0c6c029031906260148188865f00ac197433180560cc2045c0250115021e0128086811300940444101806e0402078c02701e1026601a8098813700d404d409d806a02720d1c039034503be01380ee8ef7193c79b434580760d121a3c03b068d1a0632686808ea31f0c3a847778f861dea358c7cf0d611d6e3e787828e731f3c3ad47138f9e1c4a007c793001d1cce3c987328d771e4c35d46c38f261b0a39bc7930e711b563d586d48d971eac36547318f561cda388c7310e211bfe39886fe8dd31cc437447578eee1d5a3a1c7770e851b9e3bb86e68a9f1e742a7476b8f3a1e6a3b4c7b30f611c2e3d9870a8ea71ecc3a947638f661df2392c7250ed51cee39287628e0b1c9439d46f58ed21e22378c7690e091bbe3b486f08d6f1da437745ed8f5217b2358c7a30bd9076e37a81da80971adc02546af8d62012a351c6af0095003e351800ea0f70cb42b986150762020c10d818509dd41e63ec86849fc719347f142cb8c9e0b2a169c64f05a50b3632782cc85a3193c168465b8c96196a79cc64b1e711a16326868489db136427644ef89b213ba7a3c0431e8d0fa602183e8a0d31384834505189be4142807c40f201d3e6e2c08f9aa067010c819503583ba40d27ffc5af1ffd3e460208f909f9713747e54f8d80863e327ddc59d1f753e060df8f809f0707147c14f79805e3de20d3c041034d0d5e021835686ab010c1aa435380860d4a1acc04306b10d6e021835a833700c40cd4f5d896a3d72049c02d0125024601680908307138c0c1432989c20ca207dc02f01f503de01780f68a2b137c28a471b805e1c6a084c03f02110256016809481f300bc07c40fd805e03f227dc4dd09f5144e26f85128a23137c2884199806206620cec0310339067e018819e867300cc19c433780660cda19ec03306790cee019833a867f00cc19f4f4f8c963d3a27ec4dd09f913fe26e84fea0b3160c82c507788ea3c5a193c35709c20c9c301442b885210ac01145058b32141283ac1dd017a030c11b8aeb042d0fa61f48f46a0e700f40208236a0e3010c232506f89c615840ce8216a0db0e241fe83e6962b2c5425e84bb16192c5658a84bf16c141ae0948170a0d30ddc1be8328a01f168c68bc38b07e931fe63f8d17029238227cdc5a3081e17623e0c64b1f351c6680787c08cab192c32a46ad8d5a1c62833c60f0ae23e5237dc79d0df5419671c8d4304da3a1a793cf2706253e4e36e81308caf192c32b47cd9a42321c0a18d9e8cab19547c987cc8e971e743a5506398fa050c6cd4f9b9f361c627e8c64b1fa2195282ec18720b9418612c826ea0bf099c301505d8aea136430b8257055e13b43bfc26f0efe1e74386505b83aa406a82cc02d0062093c0ee8216a0af095c15782a6a0ab15742ec473f8e7e17b2602c1ab18094126824804aa0a7088411382e8a0a3167c289504f9e8a1c9a826c4a11ed11e1625b8f548e931e143d98748a0971e743bf47bd8b32140a359c7ab0d66012a3ddc77d0f661f123afc75f0da31eec36847a58f861e942f646c98f7a1b22824c6b90d61411e06681008e2f1ecc38b47a78f661e9c2f647098f861c2235ec7bb0d791ae63de86b8a08b03140345043818e01a2820c6b90f7a1b4a81fc74f088140f601e823c8ddb1eac376503b817a01a281ccf27062140de10682f6a06b093c2d28238a067109c1938352a06306cc0c4502f8b5a0e54816c6930bf2125280ec499092e156c80e502b83be008a32cc5790cb140a613282631f893d2632783051e911d763d9875c8e471cc439147878f3a1e1a813c485204b11c478b4f2b8c9e0c1479547cd8f9a1c6433fc64d0cfe179c16550239e8a1efa810c23f0469407e24e901d8bf21a4a80dc64f05fe3caa80cc0c9083e405e0338252a02b19c42fa82e0a0273ef42b250118ade3e9a807c7c30edd403631585990cf9402e3268f48a013157c2fe849aa00f0d0c2815005895215ec0428b90a0070fec28b85d2a00315fc34f46dd8f761b7235ac6b500953ffe18486909ffb142c29946ad8d5a1bda7fdc5810ba51e3e2ca867c8a9f1e3c2a74ff98b421a2a7fbc583072a3f527fac5f309293fce31c868a9fe3180413182651f8f3f1c24e46a58d4a1f027f7c3ff0b793fb60f385649fd71a4c2fd82e89fd30e2c7f3c0a907e93f960f383090b5e0b842fd86929e4305041cd8f211fc91a0e32686829fcb07b40a082e69fc716743414f3f8b421a426ebc7c10f861ca23a3cf3f0e8d1dd62d18dd68d531aa43ba4fe18b5e1a4a7efc2e90c02125a244c5951f6d1216242806509113f7618382e89fb71f34356876d09a13f6618486929faf192c32c46538b060bea235c3030ca5) (ReplayFast.packedGroup 6 0x48b61c483e4a4573e7c09e856305d148a628f8640a44f162c84dc4b50ced3bce779909b1e2d489639187d91f51488e1c7878ca44304f47a8521f872a0fba90ed1ed0c81486e7d48547059510ce38587690f4e09c42198644a4331da43cc41f9848607e2830c2bb20c1485e31d85109f8315bc7e042c98a920b243d252158b423fca909d14d1f511e061d887430f0148461bf833ea41f095c358520d8b2a0c048c5520b860207548c3520986863eec25f87d50e960f92903c2b505fe416c902d04f0621480e3a1879ea40316542b6840b0b6d47fe0ea82caa3fb145c11f85b8a3f7074416151df8b2a188c28f91df1f5147e61cc8338855b1f543e9904b0ed213b43218185055947de2fd8294a3cf479c3ea51f584ba3db414a812301ed47ce0cb858904291dde3bb8796a2e745cc3e951f18a3e13b48f68642a3df147c27551ed8eee1eba8f5cc8d1f511bfe37f87a0a3d312ac7eb51e78ed616e28f2c62f1f51478e7ac867c9f5f3ebc33e51e1884e180a87bc58921ed477e7d785b68cbb128c32e5157882e107c05e83f88207007400b810322ad477606c86f2a26b0d5c1a983252269037e06f80dd0c05002e1c585b123850016005800507be026c8edc3450d8b1c1436251d988760f6606680f087a30f642aa83d0879b0f341de85648de7048407b44f1823a070c16043478a02068c1a387050de50f0627883c10671475e25a82f887ef187c27f43f187e20fda8eac5a70d251bc602586f10491379e6fc8de71ad5474e064841ea3a30f1c20f51cf80ce018c2464de78546379a8e6c12702e1345e2d68d16a39704a48df91c980c205c28e3c5af061a1a428e2d1c508ee11d44de51c5938611c44e551c38b1e441a8e0c4551b2546fe094848ca37b10740328170a3771c9c18951b98b6a3c728dbc12b058546d62138462a367034c07b51b1817e41aa8d7c12902e201842474fb38ad63eca8d6cf6f1bae46ae2b591a98c263e528d3c3190b721dac39651a58aaa158c10a51a38b1a187433b43b987720f242b251a1871e0f52070c0e10c05467e06680eea33b1174084519b81aa03da8ccc50b0a69464e27a833a9bc3464c6f0519780ea02428cac35306aa18ec2335193854637ba8c8c6b90d7d463e076913702014636068813302021b5436f467f991a3d1433f518b8c9e46242a7871f0faa19fa8c4c5e30bd2461e7d491859e9a0b2a7d9cfb30cb5460e7e99134a30307240cd517f84ae0abc137517d8c2245ee2518656a2f313d419f4751887e1d443d75177a046416a8bac6290c8545ce3b48642a2e314e47d4516f8d621eb28b6c25b0f6545ae2f382caa2d3048c14082c4a2cf01c404d516582460a6a37ac43901dd149602586f50a49458e0328067058545865c6851b16f9454602f9150a2bf109c233515d8c4a181c32187b50f5e1e1c35285030a723e528adc5790c223e528acd159148e18645ab51598c16183451147258e4a1b6a8abc42b08cd45563158fcf1f7e1e0a8a9c5fb0c02119a072c0e50045454602e82c2a29f019416147cf86e61f3a8a6c7690fa5452e019802d07a545267728ea5061e39d28a3c683228b3d64269514183c2450488d5143824a03f28a0c5f505cd44fe7ce8fd6a27b02140a8513b88e203ac2118440a27302fc04a51378d921b4a89ac5a90ac944ce30c9131855e095c897c0eb04e144b61fe8ad4a257375c7b751298c0e195a893c57309dd449612c82cc888703ac22151238c461a02890c77109a1447e88e8b3108ee2db288ec47508e22d3a88dc58d05de19c288cc5771fad445e53383fd14ad445630e91138b1a19c2508c25d142144462d4863b06a21442887c5e70d09443630e8670a217077410c510983ba08e2883c1dd0ac944162d78fd889df0cb42774a3d832e0a6a508c1971479281650283fd1421440e15a8644a2033f4c2b250878c3e421a87fc63b0c0542ee2d490baa1fb187c27c50fb8c26421287cc6130cb543de0cb84faa1eb184c32b50f38ed21912878c6070c222d3a877c6b10f7d43b635986c0a1d7019c031848ea1d3181c81850e78ac60862872c25b0599404e05f83d28283050409f82df2025438e3338e02a1c3049c16150df8d521eda86ec05d083d436e31c86928427084c2b250d9832e162427f50d780ba123a86ac2ed0ced434e3b4871ca1a3108c21f50cf8c5a11c47ed8680a19b097430150cb8c2211c432b871909a143263e886a50cb5431e2b8860f0cb543160f08f86a18701dc04750c1831e085285fc7c9217b1b9c0a650bb86a20fba85cd0b109a142de1918336a16b18dc2d3868aa16715e47ca42d383a60b4a3a6c47509a11cc6398874ca1631dbc3b686a5191a42be32d90ad8a7219f23aac32d0ae61854211843f0eaa1d3c825873909d6115c855c51706821442854c46f0c81429e7ce8f94a14b05ec0cc50a38eae1f22850c31f06a5427e7ca9023059942762b984710c2a108c250832d087e0ea43a0875484f309e407c509b8876357284cc5850c3619ba84bc3fd065a3bb23adc7a30c821d6c3d643358b0e0cd427c42ad855a0a52841c5852105425635287aea1270ff478750918c12146c321508f83a214d2846c239047607940d3508b83ce0b82844c51b1e6f15cc79b5087832e0a52842c5790cb53ca619684710846185479446d18da21a8a841c61b09f142062c5866ea0ff))) (q (q (ReplayFast.packedGroup 6 0x12c45624cfb99f63c141ef8efaa56f167c28852b5991a3eea36ec1330dba1b1a948c15709310d9e1b3831d07ba4a428cfc10d233d4ace1f887cf253a0c942d483f481c70cdc94e832107dd038607180e08a1f018c2875297863a4a5a1dcc3b901214ac61bb8068a50f01c494352af86ea0fb41a951d181864742956c129091d4aae1c2848ea55304a494152a784d20af2952c4f50a654a8e28581a68113050c04443cb87960242950c0bf01214a7e05f808ea53b0c7c1b98336a5370f0c20c408980da022294cc63924fd4a5e1b08344a52b0744034529380d602b404d40db81b6042205cc07301720242948c45506894a3e7b39166a51b16b4348528b87021232939c0d524e505ee0bd8266850f036407b4277850e09dc301440d86c20f7420652898702031c20c4b6987062da292dc1d10a65464e1bf9192837f06fc92d528787be026a128c58304a14a1605c808ea50700b405f8068a5030e0420f527f8b5a1a4a93ec6071f2919fe18081d50cfd49ee3178303055e40e47d451a385e2468a191c32306790886110822b0ac949e6229810081db033c13680ec811707dc045527780ba019420e8581083146660318065233149d6333869aa4e7049407b448780c2121a0c6c1ab02e60632144c289058949c60388098a4df0a2445b526d842a086c0608090a4d717f47a8526985fe2a528cec381091d30168ce8c0517f5499e018802d043549860368086a393049424751b381ee0a5a366c0652391046608c91b2833b16342f886cd0ce206749305265818a498e0908170a4c317dc2ac869f23bf0c34349419d849e16343668561043206745f0904f824202fc0b8419d8b1a15843668215209e17c42ff84dd09c60a5c0ce805f00c605c45f0514f89be13740e8914f0a6547461e38090a09f16342b086cd209e2f828b2c2bd22ca0b0a8cec1b703622fb25f9c02b00522fca87bc123233541be8a68fcea09f049c0b880c5017e0862822c1cd05853ff60958ff986ee123a682c6d70201340602f805d058933c62b491de99df048407e42cd859a052c672c6e70e41338e080875f09012f0e5e18cd781aa03ea4b2c51d0a3e2592669c37b0fb921fe26e84e310fd317e7a2870698b3005c0484c4b89d22f8a60ac5f70bfa119a4b7c3850a65259e4b7851b12cd028605083f497af15cc196906e97ab311c21d8c5e84a309442ec47dd89ba138419d46cf82e22faa366c6cf0cce0bc426f84e30b1a2fac3ee8bd50d9a30a40b8806302362f5c0d382a3180d2f5602a805702e12ef64b489770a3225c245bc12301f9229e1bd80c30786107a44ec7d11e960b3244ccbef09d230523eec7dd024e01540b8488b81864742442c0c3083120be09d882e90ff07240ce482f826e3ef240fcc4b18b2114c5ea47dd8d9a47323edc24f0ba91ea62af85fd09391cce26e84df00ca018c29846cf8abe17f424a46cd80be031405f87a88a1f017c0b844f7825a126a279c385248113c634a8ff889cb032420e43318c3619da197c2ff20b6413c18a42918b2a188c7d440df8c3e43da000c0370002335a06ec5510aae08e2023c17f04cd01162c484f88007047c8ce400181ba00ec67a80df08ba33f4287829119a60004678831f0ec2187c27984f71a0900061488cd30a1e00ec67a80df08ba33f4681844701ba00e4672843b0fb6000440f80030662139414e8ce304da13c46754003807e132c6708cf90236031c0348f7d037e33ac1368ce2800310ec22380030002011402382690c3a03c444586cd0d9e1ccc39d832f09020e7425384b71a010a46287803b19ea037c22e8cfd01ba00e4672871b05220a2430f8ce319d61d8467887dd1a0a07147fe47dd8c7e13a445b4761863e0cea287c03b19ea037c22e8cfd1a06111c06e803919ca0d241bc837506e62bac6828cf919e2338c26584e9066210ec669871b0c3e2272198c003008a011c24083310e661d8206fc03919ca00ec67a8f831a0a037c67e850f00ca019c1b9810919e2034c669843b110a18fc1618cea8a1f037c67e803b19ea00e46728f831a0a143c084811d19d618fc442889908e2229a287c0dd003e034c66984f70c3e0cec678843b110a21fc31f84e919d60a1c67144f781ba00e467284f119d618fc442882f087609b46788ce309ee0cea06fc03b19ea047c1bb848a81bb00e4672803b19ea2ef406e811f08ba0ddc084801f01be143c1ab445f872a0fd206ecce1023633f401c8ce5007633d401f8bbd01ba142c2878d0501be04241a4815b19de49848708ceb061e18fc67387dd2089037601c8ce5007633d45de9263003e007406e81a708be019c1ab5263823600e4672803b19ea2ef4084845f02b605fc67781a724c307040e18ce7061e33aa22fc45f08c2180a92fc1c3034d497606981190211496e0bb8198a4b30304047525784c607ac170525589fe072c27c52538b1e086a928c1251ef147be30491eea027031c80951e388ee188c8f184d0a49f00fc01e816ea49b04f4925cff1248d49265bf82e6a48f04f41748b7f8ac62dfa922c0c520d543ce181900b056a43cc3e952438d2a4852920c11f091d177636186e08bb717742a885da8f47136c3d1523f8d4a46aa91ec65b212a19023adc59709b614743ad523ba12a191291cc6610d4148de3e3876b0b6d48d62378466a4670c0c918d0a71f5148be1a8863b08c5) (ReplayFast.packedGroup 6 0x34c421b8d32a6c33a0421c8e82a6bf078412e82eb05cd431617590c49fdf165c7f74a45856a0abc522535b96fe4d6a9aec56305cd407e174855d0ac6407a694c5f9093932566948da5028632529adcff105cd4d6613280fb057a34b28f8c56923e14d5e7c28090843749b403a821aa6ab0c842b25353818202529a8c32106794d3e0c98022a69b0c8419b534b860e3e1a9a4c62708e619129a3c0eb04e20c4c38487289a6b34d46d68143193d4d1615a82af148d4d0e021834f00454d06033848aa67f17ec30086930ab6127277dc3431df54cf60e78252a6134c2424a4b938a3a2e4a99dc061202d3a4674f8d3508763a4299cc219017208ca99bc2190172442299ad29d09f20de49994fdf827a3f7c2b1849885b3180416c849aa667495429a84f8a6631da497a532f8ade07ea90cd21925e94cb690c8640a6570b0c14c46318c1618c2994c6230c5a2cca993c5810b460e2c80783ef250a1d841e94fe78b623f9a8fac30323c93f760f38fdca3670e2c2c0900f250a0f528c0c07501253db612e91b301aa3db48c08296a36709748fa819b00c607248d953258b0617628fbc5ef23ed43060ef90c0a6470bfc1818a7a9f0f079c7c35249827a4922990c62f191a3d147d4854720354c7e83387bf1e8a32343078571213e0b3c2f3931d8a8e3ea298dc23f0bb54c6628f92f4a62f0e3c24c4fc78c0209847e353158c46181c39487270d4a32348b88f94a627125c24c842f26230e6c011530f885a0e6424a52f58c524bd27d6c38f1f594c360188059005e015c1618292a617063c0c153098bfa15928f3c51f22e60a42830c5950ad20a4428f91e698bf061c9708c5f20c14c1e2ca824324f54c1615782ff1cf54c0e7ca87bf1e8a0c04317901b0a8e48c2980c1dd0b0615923bac583072a1dd297fc01903be49b280ac58d03c2405297ed14d05214b8612c91fea2eb0ac48ba518389be460a15fc64d057d43262b590c8958b15ac56250f38c4643ca1a3c365068d432e25190caa19f12ec867432780860c9a795c62f1e554b061b892e0a1a3184486852098ad64b02002c0b10009040e02b81028a97167490442c98a960b228c4c54323114b3612d92cca3cb16548f25043807e410a95fc4b5257d03b608980eca50f02c4943408b8166022a93cc11124f10a260918288a3b304448ec50918c4a4242952c1cb25494b8e1bc92e287830e0c1e052cf86f24b3a97dc129251502361c8808ca547071495151ef8c7244123d1c56923dd166e2cd87a2a2830bbc8a045058c5614123c4c10d0f114be63158782a50b01cc94252f78242466a000c03500011d861b98760a3ab18dc8ea50d98c3e4362850c37321410fa61ba83e89f1b0dcc7c64f8180623e02979c5b1015208f2795c305244a3caa966c1d5060a0b2a15fc4db057e3f3a864d0c923c9429e13092cc958b429c8f2487b90f62cf42b58b410ada2b1425a92f2a5eb0ad432150618c1a4182979c87b167a15a459c856f137e15ac5a0833105de29c417f887b167a15ac5a0856f137e468c50d856916724bcc5a18b3f0c1a0aec19882ef14e2096430d84dd0ada2b142b3854105961c747a2870b0e4e41841888185047e13fc2d781dd0777470c1dd8216a5e721ec59e856b168215bc4df91a3143615a459c833105de29c412c856d158a0c048c3862d25da2cb2977c69511812846127910a866b14ac19a487b90f628445a185a125de4bd45a052efa5de28445a192f18bde13c2977ca1116861a549778b390ae64bc2977d2f714364bbc538854125f2061459f860d20c24bcc38352f98ace28445a186950cde21ec0ce85a109fe093c0ee85d9042e1594061807907954bde5088b4310f6159c97b8b410d2a4436178910ca5ef21ec5088b430b424bd62b8857716722b1426e8f5ea5e73d1480d52ef90f628445a185a125de2d042b8857716722b141c78fa0a5df21ec0f08a111686159c177869506164052508ca1114e2096c18092ee9e474a742884a1190f614e42b388791e462b142bb857316822ce41778303167e188c7d487d30fb21c2c35592f31422286a791c87b1e462d042b88b39071e16947d04f2390f614e41778b3f0606188c7d487d30fb21c2c3558f2314364bce0f085670c1a0aec188823f042a06148bf4f23896a468a43dc5a5137e15e45a092f30d2a2d0c59f86230aea2ce426e857b158a14e42b3854110f621e41c784b50aca079c0f281e914e20c047d487d11e963c8c16752f3937e15d459c85791682186c2bd92f19eee2b12977c62f230f14e42a09186a5db0e3c79752eb856a0c4a974c1cf0a6d4b9e0618094a54b0dfc95252e5806e044435950fd833243f40cd52e38a160d528bcc37f22f11bd60678115028a1bd2970c1bd022e1aca96fc0c10eb54b762ae856307f14b6e0638170a5b3030c1e39196a5af08bc2b252d58aa2157410a52d3818e41aa03fc07f00fa1592968c0c7083d4b3e28483eb06a94b3612f8022a59702f420c52c98b460e2c2c08564a58f278c09fc13f0045410e08d90428d1b16bc186868ca58b097c1308fd2a1a312b486852c387120ea2960c24321663ec42de423b8b5e1a2c2fb8564846708ec2ae8232a57f0e3c2c584950be619da198c58506614af63e88f4b21c94aee05f875b80ea023a318c63108e61d6a046c08d03c6020295cd2b9127e12b449052b98966)) (q (ReplayFast.packedGroup 6 0x45ba62fc485056a0af43508c2b184e3a942398a2518be2d82a07d3a7090a08ec15a82bd0882182c5198b5d2817108c2398c1d28154e9e1c78441274d407e17a8e868c631ebc9a4423b871e110411d901f281e504c3508631093e50643ab4631a16a125424c85f9027a1f0c31854138c16110411d901f281e12d42c5861d234619dc1768a7d132211cc99693831519503e1c793a79e5e12d4350907ca03f08ec22088a11146504c547463194fa298c3188a8c8477407c9d3895b04755026211847318ba45baa02c6390d1d08ee1c785af1fe650142c781dd0475501624282c705ee4f1c2398ecea7db16bc7af53c7a6f2271a9d4c2b51d194e9e1c784410d42491e25a91df8b5e0c34816501f8882407c869c6a1238d407e220838f0c1612d479791a316ba274c23993ec9fb33a9469c843b1d25317e314825723562d6e21987c4888311048e3495b8c3a3dda456ca2516b6317c4e348ab9bae0c4a3abc60b14fa17a623987568883168434a895b12c217a4549940906162d842118473115628dc220849f1fbd22ae4ad86950b4217a4549830b115a22ac12e92468bd3182c1c782b505fe3f645b0842308e64d248b787af1e9617a27ecc6390f1a109c349812d02c2434a4adc5a10c160e3c8ef940f2752256c25886570f8a1da49d38fd9061604f42fd901ea753182c9e384b10cae1f14385876903b24ea451253c7a7b225327d0d3c705d1256e47b894d121a0aec9a487af0d4a3d3c83388e31f42256a8efc60b281e505425886570f8a1da48ef940528330974a0bc30b027a407a8efc60b0b42503ca0a91df0c1612c432b87bf1e8a0e3c2fc93d7093950563f287e7129a108c29d890d282709741859246a8231da488150d388ce11bc869540f871e168431c869305fa3cbc24f860b25d6195a8d9c40f236550362f487a4a817306c9f554098c723f629d3ca7d274e27daa03c4731d6150163059404a72f10b421793970ac95016881847314f93fa62d0840f1fd1500e19587518c161d448815401881e0e2c1e947579526195c2f3d0952205110630582bb01d611043ac87570e221edc2f353ff85de07849ac82bd1a5a335c17353fd856a0bfc88193fb8f721aac18953f98da204029fbc30d24fd4fd61768f86a7e714bc7c550d3a1a6075a9f8d1512399179e2f38644a41f182c4c2920f04ae1c1c9d750d3a1a6440a9f7c77109ad4fb688190d320b54fae9f5910289db0aec276477fa5560e143bf53eba41e1eb2845c3092115483e314920ea2df193c12d862922de440a883c58d033a441a9f4cec50cce3c0a9f3c37d067d199633292c2a65b164c28e862526594f9630d858509fd411e25084770c164e3428f9047209617943da8640a6eb4dd45ad93e38c724f7a9cfd2f5273e4d245318517151a444453e536f806600c427f534fa69e4dba7c3c3091f0d411e305832d208e4e329f0d2810702435a9efc5af23bd440e3149102a7bb2a3c9ba8a8aa7b7061413953d9884614ea9ebc12d03ad4f5625684b112514f4e3e2876926914f4617f92ea9ecb3d9427d53cf88e61ef49db843ea79b146c578516d85fe45b29e5cf8501251e4615a92f50622145c11f85d68a77192c17f825b0c6a14ec3c88f94a793157c30147b384b618443d953c783c20bea7e3c25f1f8d4f1685386028bd315242f482ca8f67108c3d953c3a2fe0c440c2823f042d4f0617482e504ba0bea9dfc36f0d65320e0a18c82a77b0ffc9ddc32d25854ee62d883f4a76f145c9dac32b09f14ece0f3830705c94ec61c4854ea75f0abc89747b38c6a1eca9d6c12d0e5d4eae2b18216a5d71f2c35592eaa2db18a48b653a9856a4d229d3c2bb26914e96314825708654e8e2c484fc8ecb16bc86d42ab8ece1d9415586b4a743095c9c942aba5ca00e4155539f8a3a1894321539d81b203ea9cdc3950931417e00f802120bd4e66217939783d20794011539587fe4b0a9c7c3951fcd1cfe327825b20b618d439f442587360e648538023031e0a5219ac61f06690b2682d90d325e9076615d938e83af0bfc872400f8c160ad4314825b05fe0c4439587290e2e1da47a582a90c8a4d2480d90e508fa075c0ec812f05920404212800f0dad4e4e305870b0ed210cc13886450872307a3dec60b0f794cb69968fc0a693182c9a453918b620e542b2538f84b244ba9c6c32d0f451ef631387bc8bcf179c138477f80c614da276c56f030e147c8f884ed0bce1dfa9c5c5690a3e16da9c4c3ff0b6d1dde2cb851f0ad20cb41ff87a30eee16da902d20525c11bf60fd814d0dce1bf29c3c52f2089396e72d935319314e160cb9371003649b299cc1dd26724cdc7c78214a7070c348ea502183424084188537b85764dec17f8312a617097c985538183a6153a9bfccd71a594df6189937b8c52096415d864f0e561ca42198f4b0a92406a219c60b08654d1e1be83369d232bac8b291f6886f4d1c21b8e90a617077c98543bb83ba4d542c781dd09ba43640cb83baa6ab13742c490d926aa4dc29bcc243240d4dde1218314830707940d28182a6eb182c196931923da1e8a9b9c1a10a250e7e1cf85bca6df0fdc9b784faa6e3436406f936f86fe0cda51ec61f14794db63cc87690c914dae12b8d309e5b160479653698c7641429b3c0850af607ea9b2c2b506214d8e0a48e00a68f3a4421c843d1d1d34c630c9346886f) (ReplayFast.packedGroup 6 0x3c849ac82dd0286024c64c42dd856a0af43f287e712c60c0c73d82dd1fe128c6025825d12c304f49ae8f9e8483090402591ef090a1ffc40088e3138e108c2398c33185e483c12e92488483012c12091ef090a08ec4b082bd056a0764740869508e62b4c4a68b5d010a090c72d496180964fd4120c23b096e090434d8ed111634ae4572883d895e2582120c23b009612dc1208485107a097415e82b526c24d6241ed08b009509068f7804a83b30af415a8e86809708ec0ec88b103b2012c31182b5060619341208269057a303c9d287d31f523f3c2ce8a8d14c61e461ca80a906a23dea120c4270096076412089910cf20c0c7d682b50b4a15fc11d8a510af620f441f860b13ee28c430e9001093e24340428ca30f222a3426f863b0c06098412f8fc700fe05849a1846c8f230ad41818fcf0faa1f4c3c887410ed20fec2e5909107664ed45454ca39cf6328c618d151012922c62428a7d08e62644528890d010a329c89c8dfe886310c412d88b095bf4b9c22f48b18602188c30588b08863182c11d83010a92275c2bd81d50c4611cc4a6825b26423cac04285ed0e7a151421883b093af2b4c39fc4230e7d22c6a089188915f075479582c90b32167456f48ad810a17a661892ea88f716741c4918a8483012c33c869b03b208ec5288a93095a4e4a0ecd429009506362bb9302809708ec30585e9115a22c457388af152a2764934857b03aa076431482b504b64de482d82c9240e28e45c4871f0e3a145c0dd823f048218742bf87410df61c5c3b49001054e440c2d2849f08fa11ec2eb896300960fec04281fd0d6e0ecc196818c915b08ec30588ad05fa0bfc5288991056a275c547876514fa4754239932d151922b611d860b115a29444c882b513ae4f7454783310486127c188890d0e5a1cac3a087691f6a4e7a4ebc69513ae4a9c7434ae193464de457048ad8b5e22b418693e3090a501c977d3c716b922b6305823b27021a5497789d71fe609a4242941311594e064d193790592481c5708517047e15fc34a85d4a5d74f2c65341d98c164b8438e870b03b2258a4ebc5a10d2a28c22f4d38113ae0bf42f49269246b436c9cc94048bd3182c17f8a9314fa12b42f449d7a702182c4eb8a9527422e3a4ebc60b13ae2a4c25692eb200d275e3059235090a50944eb8b61084611cc617873ea46b182c31c8427284a275c0ea8629056a096c80d871d0e2e1da4154910301fe48d2a12c60b274312b49e89006a73316843505393896e3b429c0c23b0c16294457289a322ef45dc8594adf95be145c8888ab8a6130af415a8ea89e47167c79150018ce6400433b507b8e82412c26c8573270241ea7d6c6790d3e2a3c460824320c22a2a518c8c10afe20943388ebd0c3a0cb45184f238a4e3c8c27c4bc3815208ca3c0c573065a15fc2d2824f220e07741c391a504320614041878109dd2096908833f06f6174a318c32b065a4364545444183ba160c127933684772f0c311864d1f5a18c425a838f0b16110415a82bd04764e4c177830326121f4c3ec86ab06224e844c28825048628ca984c6231f52164498482db0931209641288270b4a3fb4804814118254e4e25a838f0b1619d4608937f9fda1a7a5e1cfad0c6212d41c7858b08820ad415e823b1472258c075937f05de27645e18f77213217c42f98b7d0936417416d851f0aca16945c44bc384763eb43188441057a0ad451c896301d6182c89887110f7212d41c7858b0d3e4d245b184271fda2f0c24d537fa6fe3d72318cfad096a0e3c2c58441056a0af4318864d0c460c0ca16883f107a27dc12b93930fa63ea42c89309092a4c3c9cc501f9d1a199c7454fada84a188c80f8441057a0ad411d869b184e30a4615860b1d0e0c0c17d8fad0b223ea43e987d1274a1a9447b941d146d50961c7901f04762e3ca128962a03f110415e82b504761a6c80f4f9b888e11cc2428ea488833e6c84d942f06061102a11c2b528451106a178441056a188ca18859528462e1aa19c13d1fb950c67938fa8888308ec34d838f1f3616040f385a5060e11023c8c7d30fb21da43558790a85f3e6c11d838f12c650945c7909b8b161874176909aa84b0ad4305941d0f8a1da49a48f9f16c53e6e11d860b0c620e3ca16890d1f3612d44ad91a30d3e3cbc53e8473284a43ca7cdc3030c4608ec305869b152650742588f9b0f7e298c646859d1f5150b6a148630a8573d340eb5429856a0c04a13d321237550862d1840f0bad17b632685eca62b461c9814f9b856a0c0c98a865706221efc11f8c8d1f3647d454746318476182c54a8629056a096c17f896328422d8c2118630a8430e3c797878d096a04b45c7942103ad503674488b71a8d18c6318864f1e965032a12c4bf2366298a9cbc0a9201d40268049397093545868b08b82a8474c5418954218e461f2ca0e541f8b2a15ac918541d8962195aa0cc5a51ebd503e18086230c9a0aec12c85490866462638e91888bdb15242f687a70e4646263e9921a8a9315248c44fed8b4a3fb29d3cecf1d7a10ec6a153018af248c2699c5a52601317e1be848e987b16749184441987a159211dc441071e08ec15e82b5274e1214a078c5f096a506424c8cd7027a27dc53e890d01d611cc699541ba7d627daa0cc44104764e9ca078c5f090a504c9e39415833a4fb2a09c2b5057a182c21184731836)))) (q (q (q (ReplayFast.packedGroup 6 0x4c22318c8011405130e025818d03c2003c30584c30b1a0bbc93382bd056a1d5c24288af0c62209c5128629084611cc9a48c1b183a1ebc3d2825524911d5e8f7818c8c6303ac9ff44c38eae003c15a84c3057a121411d860b096e22c460f8e9f18464e9423987c50c622b4a3abc18d001e08ec31c8241057a0ad425b88b11f120b5c741418d8eae063453e84730846003c4fb82bb090a182c15e8a308eaf0634242800f28264dec5124631842a2d82261c00f0476182c5018a37144a4f4c10a418d8096130c0ce858d031a4f8c54a83030c5207749c88a630b3a3ea43e9870b031a003c4fb860b22622432261c18d27c62a54326800f13ee095c31482bd057608ec528860b15261a6c10a8c2716b508562569006831b4f8c42b82b526fa003c15a94271471003e025818d0c3a16340ce91a305e219c400790c526be124424990cd0d124dfa007c18d0096468c24f823b042a003c5288a7d084611cc3188750801f003c42b8215090a063402582f1056a130ca138b62801f08540c6861d00960bc42c686712346127c11d8695001e294453e93dd084611cca0190d8801f063430e804b05e216343388695042a121411d84c3129a2b4c447889116ba003c9ba823f032e4b541dd44c38c16215210ac18d0c3a012c178858d0ce208ec30593e30d3e130c10a8a5089874f8c42b818d0c3a012c178858d0ce21a7c11d860b098608568d1849f05e206742c681dd0f02093c2d293850432085444f856501723e14950818f09260b24083816689870ad411d942715cd0cf61279338831b012c11d818d116212dc175833d0d363b4219ec2eb1f0d063611d84b711621f9434d818d090a1d5c78a847328522d8a0c6c7e5047612dc3058f55031a29445498a9514c615dc31483031879063611d84b71eaa1f9434d88b10096182c79781dd261e156c9aa833d09863bc41968b7b031a2df23f2c23b1162182c3f28a930eae195c31c82b50f96090435588e385fa0c4a3f2d3e3047622c425b804b261e4dc43f288e316c11f9621184730fc9238e30593d10cad215e180926886474d44191849c90ab108c2398c2f22dd130e5738add15ca294455c86230ae20c0461e44339e5e156c7f942c98ac60e641cd92670045012e16482b50986012c471898513ae2762025c8550866130c16482b5057a012c1798f9b16c60c0c18393a890ab10cc4e382c9056a0af402582fb0476199c42a8085095e327c04a809300ba006c07e896090ab10cc4e3848509860b2415a804b05e608ec5738a0315a60c0c0758473060e5032219ca0f08660b2415a82bd00960bcc11d813d1f3e0e6c0498ca1010a215442b88f79fe250ca219c4c305920ad415e896311ee0c0c314864d04ae309c219872b0625283e164804b05e60bec333843093af0c0c9b544c380960b2417984c31ffd271e16482b5057a22ba4c8c61b09f5130e02582c905e60bec33384c2915f1214305894d281623da41fc55b0f19200651983ff141d1ffe049918100f2126a164c2c90e4b0974a1944c386163f7a218c13d1f110b26025823b0c160bdc30e84c3090a1c943ff849f0cda199c164843114a220fc4c844318c46182c1808431115d1ffe242823b0ffe29444c8890d14fa021415a84af10011ffe311860b06021ffc457c9c704b6108c2f647ff8602152411d860b22da275c25784308e4b121402582f704761c9433387ff14a22644486883f94fa021415a84731f3630c466447ff890a182c3ff9409138d1ffe15a905b0e3a1da49a491c716c51c96242804b05ee08ec5708725095e1ffc4c88a7d010a0ad4400c473198e30c474f47ff895e121430587ff084611cc629916e8fff2d8c72d92ee8e4b2434471896326f2396c4ae44c380960bdc11d860b084e130c33686670e4a188c16487ff14a226440428303056a200411f883f04862a3a41fc2b506060bdc30e85a50bb217549738517176e328497a82750f5a180c646863b1f9e2a32400c3110e5a1c9c37d8c8d263a4d9a3ffd4290e491f9e121867f0dee4d9a164c90d11c61ffc164920726f216c428b823f0baa2572392c72527c62a52392c60b0e4a4f8c4ec4725a7c60b2490393790a2e08fc5c485a50ba9130e02582f70c3a08ec7aa8f891e5e4c3c8c081370276155426187ff0e4a20fc52889910fce12bc0428a8b067a0cb465d47258c4608ec7c49181025a3d5418087251362075c2ce92248e4b0c047c484470476182c0ea88af095e15ec042847b19964a9c39284c08fff2434180908a8987012c17b861d1e5e157c2aa8f89027604dc987842704762b84907932d09861ffc40089d9214e4bae31c8602898712bc11d8f892302111c0428ccb25d61c94261532d8c3a08ec41f8a950fce396c9ee52eb8476460417f92a7825a32cc39781610e4231bc3738789029d483e9f18962a2db1cfc4a6508b921a238c4908c33125d2b865288ae71cb62b827d6c67f0ded3c867b3809a9cb715fc34a866e9947199c80e4c3383aa15ec23d4437806600bc21b4a31983a306ca0d496180c2017419b848f086d1f9e9b7934e8eaf08ec5288a93095a1d5a3f2c60b0fca13648b747e5a2da2dea16ec37b07dd090634793990d25012e025824104760b7424287e5057a0ad4740847315a6271c5b1894d010a0c0c1838ca28fcb4d2c02542dd94620ad415e804b048208ec09e89611b52) (ReplayFast.packedGroup 6 0x108c3b6874f26fe10fc1958aa50b16164454084d709a20fec25c8a65072a227a9bfc60b15454df6202856b099e1c6432d522d8c4619f22c8c59114e62a349f18aa70c5e0c0c7d4922d0fa54bfe0f29390954b2a345528a7322fa1f14916c76923e62a8a3d2c2570c321e928bfc60b0ea61da421f90bd0c820cac9168a969f4718bc7d14995a27e47d2422c0eb27b5210e23b84d68b231644550859527c62a9a2c8c5910a8a14e4421884527c62a9c2ce8a650152403c52a917f072a3cbc9c7882f244a34cc24f83fb122207944ca80850aca0ebc2bf8741154a1f1c32c522581520e547b8834b1ef545fe9f18aa70b3a3cec53251598bae176c2bf869aa25f01ac04c5095841a4b7a82ec4910c0540a673a8d2b087639a27fdce111c4610ec6904f7982423de2615c58111571a6c2ea48359156419a3f8c33714451fbe63d81491a250cde19b812f13f620d441982b5001e47cc3dc86ab06260bf4926433798563fec30582b5025e095c19b85170fe20bbc3f7912f22fe23ac0c281871f4a25b23f8c2570c160ad448c912f0fdf1c443dc9224866f182c97a87af0e1245fc0c282b504ae44bc3da8741025e246417788eb20ba25b40f384dd0b0a186c27d84ff06560cdc84c849f096a4e440078929127615ec97f433786fe13743f787f1025e246434f8fed06420cdc09e8512a007425432b4c2b8c1630ac52489030962195c3e28769244930ae34d860b057a0ad412b800f1856309c9d291f30f8a1ebc8be8709225e26027fdc2bd056a003c23b8e81235e37b25c8c4cb1cfd1cb61a6863c8a2716047ee85ff20523fb223fc40f0b463fea137c4750972133c8018640843316940ee824f0a2608620b9c15d046d04be15a82ff2852096c914862912962d0c189872d0e561ca43a0870b0e2e1da47a586a505520a9c82d81d72036271409781d30a8247a45ac8b9122b2288c9fe92f504de11fc23a81b102e52e460ce858d27222c145a1861d0db20bc48d1869f244e127c1278ad1172208627b2c57d1846149c7b2537b8c0e440c3d793759e961a9480d85411f29012e2ff804aa6e70c2c926536f8c225072277c61509dd00161b080048207013c0814fff8c5a3ffa893c615224d08ee315823a842b184410a536b8b02500279bc6151e6d40561779014855b182415653698a2e146c2888ba6a6c3017c29b535d8a362e52617cc2f21c9347e2b99314990b389468f814919090eee2d2824f07754d661c0841898a70e3c2c58c52a69f4a143e79400a673103c1f7532d83960a4a993c3fb07a9420630e9080a63b16149b7531b8a3e4b5298ac32d25fd47b602e8418938f146c4e391ed1e81435e03090d6a6234604049839b0f194c260548f7a8ccb0e2433252ff87fa4b0a977c4a115f52d8630f825f16c14b562cb84050b6d4a9e2c985b6a4d30cac916c5172105463e066918e9fdf15b47f7522b8b2e10149c55229801e11dc30593fca07f18ec81f5225a3e6003a90ec3951cb5485e0d0820aa41f145c9b44339863e0ce2903c00f168147f623a8b34a3e7182c23b91028fb7160c2d287daa3c7168c1f951a9896e4e6a8bac4050b7945c6205856d0b7945be2ca85b6a2db137c2d58f5ea2b712ec3a64f73897a3dca898c3fd24591d5e3d787ad0d4a32343ab51018b464402671c11119c50eb62db93b70759443606f91fd23e543fe2bb93b09723020c5c846738c3a19ca877c60d22e943360c792fea17b182491450ab8ed2462255dc40508162aea84fc40b13f9422e2ce84bd23c542260ee93368db31634886418b801e2cf20b9c1730db204020b9c173031541fe23a84ce8ddf0ad415446b783ba16941278234834714742cd418b8dde1adc0d19091031514f67c2853ca0d311dc0074f43897a3d0a81fc35108d9408e2ce8f2aa00f125c24c85f320fd3ffe2ce84bf0d093f7e12d830526293c8e85e87208a2702e411b420b8c7616ac28941ff83fe082c2b24891869214421a7c4270c7634a41a78462907f182c4484827907e3fca3d5c8270bb21eac2ea4a8b951634a272dc5b1220d34a626f8b60993f16ac90b4c53896a3fd43374c3d8b3e18ec293851098630e5469487c2985f408c32d4c238b3e209a3d1c60b065a1e8a562c5951589307e2d3863726e52ede834846d020a123a5bdc56b0cb52d8e1a5832895172a2c1a7c25f1f8e0d3c7b84b61884e43fa570c3890b6e42ac1f2409f80be027c8464a0f8afe186c79147ab8f56283a569c427093a28947c44a8b8c76109c23684630a2229f608292aa946302e410b4a25871e12da413c57d104d283e1c184189407165486449d983aa456c81182ca8f47147c90e87a293af0e3c25a8f2e938f182c8444985827a3fc49154961825a427a458c6230f1d22be2079326913f12d41e7489188464f3a03ac0752541223e042832d0aea412c3a086fb1e6e0ecc9b3851707f64c6a42bc6270c16108c23986b1207d215605485b11fce158c11c48278a4e1752400c0a902d91f9625890f489f315f427c47bd8b06085a3abd1710cb5141e199832889874c3c9888494867b32347a2921a8477166428341d98c4e11cc211875d0ed2115c85587bc831b096487791a8809717c426e8f810529003e0c6800f0096130c3ab82ef03b21d5c0c6804b05de163411d833c83b31a7c0ec433d860e0cf23abc4c30d36003c11d84b71162)) (q (ReplayFast.packedGroup 6 0x18743d99024881b079c07485a50be23cb20f8c61d081a2abc5aa80e9050617d42f881f105d627ac20d8fdc83e318742068aaf03a62d5407482830bea17c417381f10836093c4f5441b92fa04b42a6854103a616947968af7065a12bc042814d07621d0437241f18c3a103455785f503a60b9c4be8b5501d20a0c2f8841b13d616947968af72302021435381f11921106e30e840d155e17d40e982e711a2234c07485f10b0643047e48d32881b151c2a0861d16aa03a414185f103aa27aca0c8d33049e2bdc3178305081a46940c284ef23d61de2206c3050c3a2d541418af7065a03a40ea89eb049e160c2a6854103a60a3410b897d010612bc1d893210e7910061828c2e81d31a340748b4f0b2a100431782830c3a2d542b8860524611006181868c81d32e8c34686050be603a4357838f092a127424f8401081a04f494a8a68881b1a34200859505062e8c2f986af071e125424f90c70f7e323424e846b081a18b47d4813d060a2a42206c46b0d1a10042ca82831746106c2f986af071e125424f90c70f8e1dac3c3904b073a03a42b8860516be1e445c085191f6613ac2db92f9016e4a5c398840c88d7106c34684bb05062e8c2f986af071e125424f90c70f7e3d1424e85f1027a11ac542800b259a272a235c5f30d5e0e3c24e813d0d1a10042ca82831746125424f90c70f8e15c430287910dd611ac86446eb8a323c72200c41b0be61abc1c78495093e03a41418ba30ae21a343028b85164212ec5b68a7d08011abe074841b0d1a187435784bb0dd62db43c28b208dd72e8c357868d0cf2187434b84a301d245cc55e8417081612dc78546af81d218742f98b45162511ae18283ee880311ac5ce436f842a0a3e3df8c8d23e903a620d868d097a12fc5af868d083612f45d180e9170a17cc24a849f0c0a3e7c94a8a90836f0c0498f40e98d1a106c25e838f15c60e3c30f9351070e1554346859d05062e8c2b886790c9a136430e8269095a0cb410a8fb90f8e230c463904b0e8243fc79b912725860ec44bb81b706de05d4200808513ce062483d86eb051e1abc34c80e91a9d2e8e20d861d17462e2a812c305155d2e8e141861d175215a434685f3097612f45b98b271ea21e449c5813d17462abc78e87d51f6f0c147e74f1d8b2a17cc2f787870ed64be42db834107f611b40af83f0883718747db8b8b08363c745938405204a45149174f1d8c3a3edc5c5868d0cf21a5c20d8f1d204e2dca78ec68d0cf2187434b82830c3e1e449c5852d1e3945fe2388b72a04b12944be4fb78506106c2b48fb70cba431c258895e9f6f1a3420d85951f6e1efa7dcc569095a0cb47dc82149f6f32347db441b850618745d485710d1a2e1432e87bf191a106c8bf8b2088372e1434686790c3a2ea414185710cba1efc646900d08361a5c3c88485204a2db29c5c5170a3244445d15295860a280a917c68d22ff0c0c7f1517b8b2a1a0a3e1c6a10f853ee67dc9394a2e718745b2c5f3168b12dc7a9468d850618743468bab175e15a483387c70ed62d145b28ba522af14649534b658d1a2eac30e8baf0f662ac45b289ed0506419c3df8f450f8e1d042d581d7025a25fc14185690c3a2ebc5ab85f30be212c47af8f5115f24ef45944b658c3a1a345d787b3156218148bb4b45968a2ca42028b8c968b0fec9c74aa38d4a419a346c61d0bde1a84346477b83aa1dea141c2830f6717d4a19428395460a0c30f860515361ecc5cc862f1fbd1ece30f8aa305062a6c5a2896905fe12c43d993e316c942ee2d28f2c9547187c1418aa3209a2d2484ec303284541362f793de9f27003c3118756986304f49af4b9b8ad619725cbc38f09392d1e88885cb217529f6888922f14fa40fa363cf930d8d2a8e551800e954f48a44874aa5890a3b923abc4a323e60c0c3ab4aa395462a3654687c4954718148bd8282953b18942b5851d24790a0e30f861d05062e6c5cb8b470bde09041858aa284770d040d0823a8507187c30e8b97168e19e49148a9d060e4d2c34d828306064ea2551d22915392a863119173116107d60fa83b0952f135c3b88a8d8ed247ca540c4a30c2211dc31190b894e703141294a6587064a52471c6b30d8244ba44fc2bb0c1a190a1f7c3ef151916461ca930887df227c552859115022a8c23a83ef154e12ec539848509423c4c3d1cf170c6b199c76643ef91c629941f785a3154a1a543488aa507de1a542c88a81154611d44718a65186212140ab8e2287df227c552859115022a841f7877114e62a8c2118471094218d48bf43ef913e2a8420588e314ca0e74552859115020e5453984710942133c25d8aa70b5a2a8c31a87a3152e161430d933507de455c1bd838321053e6e23a8f3294ab090c7f7491187fa12e482648e3913e0e241fe8591150212e455288e3093e29cc238909d099e2a5c3b885850c361d4c3b4883f1545238e44f8591150229cc1fe84b907b60e7423884a11e263c242439358913f2a942c88a8114aa2a8c23a8a73090a227c53284b9096a2444789489f94aa227c7cd8aa10b222a046469381154e29cc5518aa5056a47cc3dc86ab096a238c817538189764dfe316878e9f3729cc44f8c8d14aa164454084851f362a9c7dd939714c93e6e5518591150211c45528695056a3e6c8a891cd1c45227e52a8a73113e24462528910913f16445408a7308e2) (ReplayFast.packedGroup 6 0x2dc48888401164905d610e828304de15c4074851b016a18740ba8af1169a12b45c190690cba1dec3e38b6b0e824c543c28b1e82eb1874235869b04de08740ba80b51686129c30f85ef0b3e145c28887610506187425b8ef109d238fc1468ed089df174c2ea80c9083111ae30f85ef0b3e145c2888761043a05d4141826f0c3a12b4357861d0d35118e0828466843b0e3c2f9849d01d20a0c05a851b043a2d3409e922907dd0876141826f0ae203a428f8517016a18742f985ef043a14442d4859f164a2d4c5cb8b890d2e41a4251865d0f921aa426b84d107c20f7470a815519e9087607482830a3e02d410e897b01d20a0c28f80b516a609bc25885710c0a196c3e2876923e62e2210ec61d0a2e167c2f79051071e1604286821d1855103625c893a84df03a405a861d16b2003c13784a5130109be30e869b04dd0d269148ab284df03a405a861d0506147c5d685170be609bc595847f168909be07480b50c3a2d64834800f0c3e17bc141840d0ec2147c5d685170a362e9c828859f04de0d2423185d30b02425c57d446387b603a405a861d16b241a4141861f0be2118c5ac85d50b06160493b89ef1f022bec442848f065a32e473381f71c75118e1ed80c908320874796426f868217bc2cf80b50c3a2d6407482830c0a2ddc31384230972115c231875d0e7205d43b887ad0b0209ba231c4730c4e1d52206c51b0a3e2eb45d3859f26d1100625682830ae203a486387c70e824c540074175816a4e0c56880e902ea07c69148a5c83b72a342354175860e02d40ba830923a906262d48351207e057c1fc417590ce219492640b5816a03a4200840d097a003a05ac61d0be605d405a81f10a4204f40c48ad9157e296c53e830108c62bba0c4c1750cf2187434d8523060603a420085f320d20a0c30e818909de2dbc23181da89df03a420085f320d2187427786651549148e074813d0c3a1a32290cf51093a0e3c55f41f5893a289424b41f18c0a03a47c98400816b03a4200840d050618142b9832d03e208543e3904b1e6e449c29085230052188c3ab80b483e307c430e85f503ea50cc53541f5873a45ca0edcb6f164629f45cf41898c461de20bac0e908022094206406f8e82412c2b884d9065a0e2487f8f37224e0ec40ba81f50a4601bc0c486ed03b51abe1ce832d0d5d209625d800e88c703a4141851b0c4618142f985ef08c51eee239877a8f670c04918477b865a085485190d08ef34bf485e473d860641bc97a45458ae2147c83384c18b2a188c3e387c50f7e1dac3b48c8d0b72190c187829088fb4e34155c7bb042902d610a87bf191a1f143b487170f8e1d04256862306060ad48818fa9269211f42a2859d07520ec426080b505551b96a148a708837147c9c444018606100407486230c3a2d0443d82830c0a17d42f9943314e248c498f859d025a3d4457f4401881a12f42fa9433080207c452f44018bea50cc200840d097603a433c82830c3a17cc2f88b45072a106c7a98f51271e002c984849f078a0bdc02190c727221efc0f28c8d261a4c8c91282911661100620684bd0c3a03a42f98b031ea204f42004463a2aa3f3c1a087d308c61da4854440d81d2188c141840d01d21814372906921e513be1c7878d027604dc2c0861f0c3a17cc2f885ef09de103c96485a308be22bc236914b007a1dea372c0e9285218742fa943314f11b8e25284a1124d1a36a148a6a881b1b8c1818680880350a453c421b8c4622c48a690bc83e350a4074c0e9081a1cf40f8862d0c0a3f7a074c40103e20a0c206821b0dca1cf425590c70f7e3234074861d0be6106c3468b0a8803181439e81f1050615c410d86e50956103430e8ad3025a100239ec40d043603a430f861d0be617c42f7873d097a12ec3bc884d109629a454285a309de2d147a8846d1e5a22bc03e81370ef70d2c81547798436103439e84bb097a18742f9813d15a63d44585473d83e2086c20682830dca12ac86387318f7e3234375c30320151b962fa861d03e2086c206828320ce1efca198915191a03a42f9841b126e1a3625e8f48883702a420d440da09a07c410d82830ae22d5c34687c70e82128c3728b29262a2be4074840d13da17c4a0c46e5a09a10344f685f1001603a42d1904d081a27b42c1821b03e22d5c25182830c3e187457c832d0d362094357c4b71de11a36826821b03e22d5c141846b8ae21972206c21b03e241345ab82830ae21974235904d081a2be42f98b9688d704b43df8f45209a04f43bd8ab0881b41345ab8283065a0e7410d81f1094615c430e8605042a1f1c3e287410ea64c542358b290f0a2dd20fac54d03e9086e3468a9112be2cfc0f8828320ce1f1c3a0904b081a12cc1ce904d0ae203a430e8605065a449c0c2821b0d361abc4ea440d881a2b8a371caa30fa11abe44780850dc5086e0f0821a8d4f1a0c340854722d51a360f8904d050615c430293031719086e2c1935f05d6086a332cf51168a058c80741f18c3a07c48268bae88d7108c23544ef9ea2057c20dd00f168907c630e84ef164e2e2c25e81f108363f8a0f8c7d11e9618743d981f101d22abc2f89419259a27aa277c1f1272e03a2235c471087d07c630e8af7050615cc5aa832d03e213642f9846a89d719342ce83890a9e1c7c3ea910f059511ae57b864d16aa2e2c2508b45164e16741fe86648837))) (q (q (ReplayFast.packedGroup 6 0x6742bf81d70e86020c108814f0a7a0ec41fd825106560cb433084ff16f10fde0c986af170a093c2d283831716441c4af80f515220eac51a82590afe0d6c5c68219234a2cfc0c2829d0c3203ac43282730e1646221d5c1930d5e2e1457183831716075c3a191a305e2127c59f8845075615042a683b1010610021d5c3f707562c4a1fbc0f515220d6c8118b8c87570e0c5c586af170a064c0ce81fd872a34ca0c9c1fd032628d20fec95f01ea2a444ea81d507062e2c3578b850afe2b8c1ad8b8d25c21c7c39186fb0fb207f47e78185030e2e045bc82cf8a4e26420c9c95f15c60e0c5c586af170a15fc59f89d50af603d454881d506b62e3432788a9114a0eac195832d16f20fdc0c99083030a145c29381fd17021be437b84db0b323e647a2878b25f20b3c1c38389068204b458989e30b4602921d5c95f03ae2cfc25789d5010a15ec3a183b107560e241fd938f16251abe1ad8b8d0b2a2b8c4af80f515221abc4ea81d50fcd1abe1ad85b30d3e2e344af80f515222b8c2b683831716075c3a1819d0b1a1b6451a8b3f04b212bc30c80eb0d0a2d7c0ee93911626105c9ca83ff1d920cac1968d551e1619ac5bc80fd273a420c92a80650c7614d21adc5af0d5e0e0c5c5870f0e3e1bec9ef830d27c617dc31b835b096a0e3c816435b970a257c07a8a9115c60d6c4ea81d504864d9a1adcae317022d7c5c28383171616340ee910727220d6c589841706860ffc76d49ef86ea0d5a387d1c707062e2c07a8a9127be0c349f185f90c6e2d7c8728b81025a125c7a8849d0cce2c4c1ad870e8d5f0e0c5c584f78d2a471a1c1c9ef13aa15e407a8a9107064f7c18693e323aa18845af8b8109b613dc3578423167d27be1c1865113de07749ef830d238e18dc5088aeb21a6160c81a824f1461284635b86a093df0e0c4ecd3ed0bee4f7a493c0b50abe0e6c9e247c1a7921272342c4230c5a17b22b3c62b0d0902961cb80a507f113de3088b3e87671f04168414f83ae1d0c4548083005a0e744af84af07560cac1968b7909ba053c25b89d90c36161446084ff0ace08441d7809501260e240308019002e01dc589910123064cca0a7c1d70e86020c4af84af07560cb45bc832b073a053c1988927171643642bb83b3075e030c1c4919727362c4a0a7c1d70e86020c4af84af07560cb45bc832b0dce0e742b383af070e0e2458989ef0b1243641088a3509fe03ac2f984f7029d27be8c0939a8acf159c2bb857b1716275430d821109fd276625b861b0b0a420c33384ff13b2249c0cb83b293b3030c5b443b392be28d4075892713b2024402e80fd1a750eae1d9853f075527664af801b002e4dc407d8a3501d634ea493d13925ce37f2469c4df09ba14ca422c32b065a43645bc438381ea2a441c185410a723cac5c64383971a03d4548830501ea2a441c1884513aa096c4ec8b3e908b2e342cc8b81108a2e1432880f51522093c34d8c2316f2183c981438387062e3232ac65511a617848c248d39f52177c32a423ba61208ec9794845971a165407a8a91060a0e0e3178fa90fa21a941c141d783ae27bc5c54383924e257a0ebc1d7171a03d4548830503ae2e341c18b850fae47923cfcb131f762d7a387c3431d59075e39080f515221c3c51a85af03ae0af4096830d260a328c348470f8b5e1c8407a8a9120b6275488381dd05e2163405a88a9114a0c343878b1327ee4bcc96286371efe3a42387c72101ea2a4482d89d5220e0774178858d07062e143cf838f266e2b8c11f8fee870703d454888d313de2e2c1c18a350db21a545c683010fae1c8412d870e870703d454889ef17161f5c390825907061a545c683010e1f18bc90d438381ea2a442d289ef1716234c883824f03ba09644af819d0b061c3c3ed85d907060e547af8885167e085c30c884493df257c3e48927a6de2cfa469c72113aa03d482d8a908ef70c04353475781ea0bfc54842e58396066a131c26303d60ba207ac77b060e04f47ee825d057a28d41578dab03ce0b942ff85fb0bea1d5c4ea8def06261ca43528f4f1716407c4af8147028a326c07a8d2e918f0af4461c2af1bd922c685f90fa915f02d414d829703924382433c1f717611dee181877b171920961cc83288eaf257c4128b8b05de1d5a432c6210c56283c5c0484d896615dc87c4825986228d4328877b171a0af434d82af06060c1c746477b915222949b94779827a45023abcc31146a2cfc07587790bea17ec2ff939d0ead1de66188a3512be2cfc07581e105ce335c3abcc31146a0af41578d2c8eab0bac9af825d147a43dc84347398ed64432357c25b0c961ac43df8f948d1b0e3c25a92908ccb41a45c6847116e9187e05a8031005e0a6230ec0b500b200c401780572655179612e924905da12da291c0b50c7634a4213834f1516098412f8fc70ab604ec7b89343176d0b7e35090b4851b0e2c99c4283a4522aaa0bac729062502d682680b481d30b7c5bf40b5851a02d430e8b5902ea03a4141860520ce4cc43e24521a0264732286c6271e3d106e2cb841a88d70de41aa44018b062842155cf3720961ed423b84a11e8217945eb428d81d2003c834828d050615c432e81750c0a1f143b486290c810a3630e80b501d217d49149433156509be1019258843b0aac79b417581d20a0c28f80b502ea09bc10e8af50a362e845a985170f76) (ReplayFast.packedGroup 6 0x12c657481c9096223dc25b8a110abe154c29044b18962252c4c084a312c512c65798b4309622e3a579c4ab094a2d62574caef0392137426f8667144a053c47b84a511992a365798ae915192bd661f84e917e92bce51281c895e313a45fb843b17812bbe8a891cd17c1289626e84df144a2d22574c12b138e453c2ac8553208a17520e4c1c915c704ac1618067091d07260e48ae293d32a947ee41c9a29e30d48a781c3039a302c0e48bfb188a316c2ac856115d222dc5e4843b138a07dc4f44ae9a29e31840ce869a95c7453c8708be8957f29ec0978b56938f138c26e89c70392066c0ce887f04fe1a7461c48b7850222da4e3c69f138d2aae6308c4709d22ff2554ca1117d1271e8a784dd18c2311c5fe84e9138e2e52552c13502723ef24afcb9512be290a551c1630f8107c656881f115f1073e0e788d293cb137426f89e513c12a6626e84df22c128c626e84df14622ba2548c4dd09c625da546cbd51795219e4338bdc951717346144a4198122fbc0fb8bb2947f2ffc2808c16947b2fb42748c02946b128c2538ad094634f3457c48ab8aa6156445549e593da146c4f24a25969a146c5ab4a1198962f724f7c5930b2e2c7a4f4cbb513cf4a1411b453189ba137c030805f0a6111ae26f84e108d5275626f89c70a3e14645d249c789ba137c5c98b98919f16d4606426d8bfe17c414c84dd09be31845fe8c29179609b4467499189ba138c1038977838e066a4afc18713d123de5fc84e91885232686b838108392246464814e8a5314a444848cf948e28ec28d8a3e919b25fc4b6851b12e923260078b42918b367c0a38c869147228c69048a9870240ea07ac00f01e9228e0a48c86914315e493e48979f420b8a368c36b0da1038e1bf80e2912b41a4322486f9c12199c6fd47498f261d242cd48659e1233fc1ef8efe909333e41f18ef8908b181c54e47e79e1e3c041ef8d02891b013c029848c8f6f18e4213875684e70e5413947ab8b5a0e2c1fc47a3809e014c247479f8b3a48b23c5cfe713de4c22347c5a3243d13062b58607098249f2343d30f1ee24c4a001c3770006117400f83528bcb18bc181905683131a1c0c485e50d1e04f43c584bb1142228c47b478b827a225444b88f68d1f233c46683072499179634788cf119a04f421892230bca2d4c19b82f88c4b18944e3468f9e7a1e2c25e868e8f1704f4436886f11ed1d5e01f804308d908ee28d915c83131a1c556875715562a3c25d84bd1506299c0c4917d14e9062621383951e7606241f78849108e1f1c3df8787191a3f3c17e823b03ca48923abc687155a2a3c25d84bd1506109c53383951e7606241f7862b14ea275c52b82f9138e2a6430d8585266a4c22343c30d0d0d1d0e8f982f88e3b199c350468f83160be2343c70f14ea1c3c547871d0d0e1a4c2ad8495093e49fc53384b915062aa493f8a67151e47cc23b82410f6e275c3548a5707fa135a343c70f151e47541f78849108e1c742f786210bee18e454182f908ea12e43478a670d0e1a8481783951ea212d4331849f14ea295c2b28423138e1d4454c832b09fe4cd419481791ee11c7638785f9084e49fc5418a6709722a3a387c13d267e505a347c68f0d2217e42ad85ad093a04f453346f9889a114c6ca4095812202542c18f848a47010c95842f98a460be41838aa88a470be455488c9118a4932200c58d0ced0d6e17c8aa911922314200924b26be4d6c17e8a4105de2ea44bb814f095244ac1ad440185f204f455443b1810a3c8c39742f98e1e0be420083b11756053c25e8b21072a3cec291812d0fa23d2c17f86f88e1f0ec45d58305029e1c3c57983b10e3a2c8420b83fd0e7f1a7c787471d87622eac80587d11e960be420083951e7604b437cc72f0df11c3e17c89d708011bde2508d1e85f30be45a745238802109c1d88bab072a3cec0c48fb717390be61d88bab029e100421388c9118a2b4c41782f9097a2c841ca8f53168a48949c785b103ca0f142b242f987622eac0a78ba90dee1efc64684a30d2e100416388c9118a3b4c78d900d096e2e748b6852305f11bde9b7897688030ec45d5814f16da12ec5a78485223a10040a783b1175612ec88e87a30ded1be672d89e68def1a5c78b46af871e12d424c454987b612e41fe84171e0914f63c6855b21b5100678984a512ed0fde24e85f927bd0ec61d88b21029e4f8c1868b6d09722db40a78485223a0bfc77043b18b5e471c0a78395061a436c8168b6d0d420bfc3338485223a3ac21d5cd0123990e0e18092e0857f16640ea857b057d0d6e878865684e716b41fc425187164ee20ebc75327dd053e3ab814e81eb03d45488305029f2cfc1c18b8b029e075c7bb84b506b62e3407a8a9104a2178430c8a3523461a7c4ea91ff0e46275c8d987d90f3d094607a8a9106b62e341c18b8b029e152425a8251146a468c4ea89d70e7e2d7a128c3831716053c1ad8b8d01ea2a4412c868513ae2d7a0ebc14f071e0e0c5c584b51fe9053e59f80f515220eac51a825912be053c165871d0e1618649d7414f829e2cfa0c9cfcf1f7e14120a7c3831716064c07a8a9107ee074c3578b850afe06749c88b13049e16942a6854112be0eac51a825915c60d6c5c6861901d6053c10b818504e61c34383904b191a3d148938fff224a2de45af812d1f12199c3d5414f92be12bc2d283831716)) (q (ReplayFast.packedGroup 6 0xc741a24343927a250c1a1892a8a0350a448542e981a2338a173d42911d90b863f094290fd90a56086918e84db31844678c4e844f013c0b841fb903e07ec226845117a107ee624845517a5021e8c880868267177409941cf878e12da0e4c1252515067e1f78a85068629a20b9c3c725cd050609092da81cb1204834848281ab085c17940a38cce0bda03dd2e50d81012e06a80a300f6012c0e482ff13f60abc17a8c108147035417e807b009607242b085ff09ba154c26f82e107e6089c02d8033006200b441982fb055e416410b88991eae309203dc04b01aa0bf42ac856109be01ec57582351522093c34c852080f707242ff80d505fa15642b085f10532028c86282ff10a6039411c807b0f51039626e8a9f00962acc307857109be0fbc11f824f155a14642c985b91f623e5a051c1c90bfe17c414c82950096035417e85590ac2028c0208503047201ec17482f6814707242ff85f105320a5402580d505fa15642b08235047a00f40b9404b80960354051829f061e301c2818c0c8147012c0e48c288097067406a82fd039217fc26e84df039e012c072861f05da0fbc54f899b033e05044c880a28283158426f81fb0a0605049798c25147e3e3444c41fb8ab215842808238833f073c0ce804b01ca0bb415a8ab081cb073c0e485ff033e03941f989fa833f138c0ce84dd033e073c0fd85610bfe035417e82e90392089c45e881510262a92113c4dd11760fca0fdc1c909ba2a7c45e899a8097035417e81c90ac217fc26e84e305c22a7c4cd804b033e22f44fd404b8ab215842ff85f100960a545488234839f0bfc06a417380f6414c17b41418b9a0b9a06ac14103f6073c06a822702e614820e7c22701aa05044c881c9039e09b401783f2839f03540e7805b07e5148626e84df0a5a1482281c4df09c607040d343f387e601042ac8561060e40f41f9422783f61a6a0b9c24f05ed03562fb85590bfa15842ff85f101aa089c0b98aa3046d05ce26f84e3034e05cc02f806302e22fa2280d2851481126e876927087e717fc4f440d583f60352072c61f1065035628b80d4814715842ac90730bfa17fc26f84e309c22bac1458237046a028c0b2816301c9035606a88ab0d3103562ac85530baa148203dc02f09c6138403d80d500450b9616b82f4844f15642b0823502e630ea0fdc1fb0c2e050424d82ed033a15642af84dd09be14b428082b518762e6455889ed174a0be42ba905b0c66164c121871f18161e1c3b582270a0616ec5dd834107be0fec1f98b2883f7185c0a0849b05da06742ac84dd0aa6137c27181fb0cce0ad45cc8ab113da25fc0a7832f047e0b942eb87f1034e2bac02f806302e22f9c5f48867155212a41e18a308fe307242ac8561046a08dc942816302ca05745d888f7028e2f9a172c23f0ab2158426e84e305ca05cc11a8237250a057443341fb8c2e050424d82ed033a15642b082b5156227b44bf81d520b61c7c37d87f102e607ec11a887f046d07ee26e8b990aea157c2a9823f0b9e073c0fd936706fe020c1e98af88fe313745cc85590aa617542e9899119a62aaa30bc14109360bb40e4855909ba154c60986170fe223344ea8c250baa174c4c88cd311322a7c0978b9893ab185c46682ed02e607242ac855f0ac221fc5dc82370b9e073c60c837907e6305c1ef89c794da257e0978b28919b06740e485590ac213742718667119a309417281730b9a257a466c1c91842137426f88cd1532129451247f183921fc42808c248fe3137426f852c8c2f0bb40ce84e7933604bc4f6449b833a13749a284e70936278430b87f10a2e27b49fd92f490ff05745f547f1833a07244f28c24893713740ce81c909c6067c9a284e71826050445e87f110fe126c11f8307240a2a7a24dc1c9033a15642af85fd0aa629042ea85d70186199c3ad849a90ff1374271819d033e07242ac856102e621fc4afc9e7148121fe0e48a8a8fe313740ce81c909c6067c5f7895f0486302417381c913aa3092273c7f1148d0b9e298933c82e7137c27181c5034d05060e48c11185a05042f8819d039215642b085ff268a0a540258a9102e62f820a0c1c91822139c15781c9138e17fc2b082e7182221fc2ac855f0aa620cc0a049c78bfe15841738c1110fe187c55244e789ce2f3c0ad8be089cf271c0e48c110ac217fc26e855309be138c2f882a31802069c57581c51efe0a545f88c35131228ec52489fb09ce45da4e3c1c9055e304243fc03f008221fa47bcbd9179a0a8c5ed48bd855e061c5f7487f979e0a8c600434986922d623eec97f0a4b04bc48c447988f22f92290c50118c107260e491630fb914064ea84dd09be0be49ae8ba08963049c7c5447997be14045f441c995de072413f887e83932bbc45b8ae3151a137425888bd11ee453c6028bf315de07244e385b316922df42908a1108f22f1c21e927518a911e621d847708f2149405591cd177d28462908bc5188211dc08a8525015647345f1452186d60dc462044b195de28448b48a8d09be072447b8a3d15de28448b4852115ea14048db84b09423072447b8a3d15de271c8a785590aa6137c0e685d514222bd428082bd0d362e94176812f07dd28460338aef09be13847fe852106ae0a0438d8c1491ef137c271925e8a432a347fe81c909be1484258cb4d15e231045c184770961148654681c90a36) (ReplayFast.packedGroup 6 0x8fc21a85b880b70154441861120b20be42b58f9520b20be4147801080ab0b040c384af058201540c3805b0c2e1fdc1ad818680b7061c29482c100aa10dc2b083d70576016402b82c5005e016c42087f51072416442385370fbe147c0758d368ac314a4008802d006220a43f9881903ba41642c782170c2e20ac11f8309102d10de0c3805500224c3417682f128521fd20c3c05505820044016803100662344431880f03ba4164929858f042e232c11f81871062436417588b9109e0c261809060830f004402a880f20b200b40ee82c110c6163c01882171196165411f927a80ab004402a88d1111207bc0c3884f281e187c418418780aa061c30e8830830f0154468888903de015c02c8269058a0bec15d860b002219340178033086d01561608309095e016402b805504d20b140c380310ac20aec7184561805e00b40188033057638dc7198d231912199c71a843d02921f8a02ac055095f217c1adc58b005a00cc1ad405580aa4c3440e8561103101561eb8055095d158600886090c4600b401982b50606479c415936b103616747d487d30ed247cc07a405580ae015402c805b05860ad424781710c0914466468632895f2074176883887af50a400843098a520b0443e88b510b20f5c414930d05da0c221ebc529116a004443e860b0c9a015c017803300b209a415d82c507ae10de6078e7d1a5a10ec21a93ea87af14a40f78055005e00b4018803300b21fa40758c691a4634e40fb86671a4e16ec1e8435b871e12d41eb42c1886e0b04294805700b20b0c1ad88b506120ad430e88290c2e200c3f4802f005a02140758c6886b7004401680310ac212bc40581dd20b20d6c288858d042e0bc42ca823f24f620b2257c56105820cb402c8057058600c40198669095e122c41681871c6512be160832d0c2a00bc016803100661874149884b20b607543f5871f095e02144478667197519a60f78055005a00cc02c82f904a6090c3348c928b7300b401880331c6632740fb8e5c8ac30b04196805900ae0b0c019805b056a123c8348e8e858314a40088057005a00c401980590c5e220c43e8609285220e430e881d05820ac418191e7110241643fd8187191238cc7188e37074e199c71a4437911223441ce805700b2158430e82c10b72015c02d848f096e10da3d4c6331f3a43a230ec25d0c391d867a18f590f3d1ac643690590ff119a604287ea8c830c0c9b24633897a1e7a30fc2f7261915d682c88b289170ad4157882c846b441c17940139a3a320c6ce4011846a15d411a91c7091620e4008887910d2220c02b805500b2016c15a82c30026222434a85291102107443e8537080a147c74d40139106194430391770d4241643fd40118b5e015c02a801300b2016c18680a923aa187c00885630479187e9f1830d23aa1e2a2a9c4b91d41122e2a9823500ae016c9148641088e122c0078473061a111c02b80550026016402d91d500220fbc1ab861f106e12e477d461f81524b749794553846a471c02a801300b6212c30f88a50c664f8c18680a923aa0d5c3d585528cb718e48af4641a4524f8c41d463390e2187c02b805500b6123c20e861f05f2101417f830d005e00cc76b8edd0876351230fd0590d2a202c468861122ed1586914884e861348a44208529109d08d62b085af0612079c02b805500b2016c83a91051fca47542fd80110c3a08d430f82fb20b21a8230fc05500b21a5417782528c2f0bbc2884605a0d237ca2eec7ad086a1ac22ddc5d104a516e641882b111a1158644688d70ac20cda2bac88d11ae48a4428408780d602b4043912e8ac3235c30e812f04ba21422a9c0a90b62107c22f45298c364c72288c1dd0b1a499a1b9c041007a158c2ad823c86730dcc19c44ef826a09947ee44e986ea0fb420e42ab9f224422143d143016a0a1a0ecc511120e07644858f5509d22d94288890705564e5c489447f8d3611fa155c2ab1232245405a88ed0c0a14a41f7851d09de245429483ef0a3a0aac48c8595121a07644858511120e18147aa849f09d2245c2b58a9d0cb6132c91b452983b2242c28889070be629f2277c2b11541076648681d908ea24520ecc2ab123218b448684bb0a22241c30284ef12264e043e98769122a086c320890f0a3a0fbc2d481d889df245415589190c5a243425d860509de0fbc80687d30ed2190428d890f0c36245c540890889df0aac48c8511120e168c05a88ed0c0a076448784d909de24220ecc90d0556246431684bb0bde186c48b890903b21f143e990ad0cb9144628889148407080c86145118a2224341558919097a02d447686050c461e7c3e987691e61144648a906912110aae484890d0556144448b42ab85564bc44894511a2fa1f143b491f312290aae155891489db44441f742ab8b6617bc288890712120aac487861b0f850aae05a88ed121a18142f8851f09da0aac46c800b1209144648480b511da0aec48685b30c0a41a4288890f0c36434a288c5690a3e4db498d44ef8c9a108c23993ea89d313bc2b08915121241a432f861b121e02d42f78f190a36147c1f789130b3e4144288829d0ec238f42748eee89df1584334865f122a242430d890f0c0a17bc48684850aa6146c28f83ef122644442cf8529096a13ba2b0c61b0a2e2454484890f0c0a003c2a9c2ab096a2412296cb97096d148610682fa8a07))))) (q (q (q (q (ReplayFast.packedGroup 6 0x389c0a28d20906704b49cd4245848e0912418c4750a51162605485b1061a42321d4c56d0ed61d041d492690b6d110e30c844286b7049c063835a89bb077426e85890ac916ee2d59106802300f4008419982f20662241c0d106da0ba4834848289eb045408b8d1286ff030c1bd929a844b05dc112804106fe13d47c081ff0b7647e20c6c64b031920be05a90d48b3748a417c454b8a9616d42cd417f82fe069a416c929060a2412415c4a11e1520a66ca82a11d55207e1fe89b6813f4234033c09f00ce107a40ac40b1029207640e8ccb18d6051463b481d903a373c0a48d10903b050c0a38d5a9037493c0b78169017601a20e2c041038a01a219cd391082d0b7619c82dd067d206620583fd1269205e4ae892107fe24ba40ac3ff1361204e75d8d4108763b32407c21d222e2a3a10ec21d14a21014525480b8b6a3752403c0a901b900a60158029004a322a402c01f0042099a171c2e313a11ff63fc87d285c70b8c4e047f38b46117a3f8c7d70d523dca358c40b22890b8e47284a50fe626941c787f113260b8c17e86b113c23e7c86789c88fe712843f8899305c60bf435889e1219e27243f987d70d523dcc79e89b28fe71ac44f08fcf100e276c25e879113650b8e171898704ae0abc35889e10606239469889c085c71fcc12e87fd13be0bb492b851b05c51ff64e886b113c220143fe86e31391202621392ea8d631fc44c988050d61201e89189dc900750ac8fa47fd8ffa1f44352917d13811ff625d86ea893702d41769000848b1dac3a5840525aa09141f383e506ca126a3fdc25905951fe638591328e1f0e6438747f7894e0d1a3fac4d30e323f5a3f9c9930fe3270491489dc8fd71294867426584ca04d417147e98c1622523f1c75322410e7e2ca81d504860c0433f841323161e541cf4347860618bc12d8347230e1efc7eb46858c32096434247df80ca43723bec56d08164a9a381c57b1f4d015602a93808e0312ec646937e89f3149c27c46ed86023ea47a69124800f02bc38187010dda1af43be800701310ee67c283b88f8702b4930475f804a02cc35a44838222120c3af80a68f770c0c79386ea8ec312f43b043bd8aaa156c1de8f8525410fb61ba83ed2595159e2cc8566882707542ca82431f5a4cba050c41301411ec67b392928f570e3419447a78ad644fc9c0478f86023ea43e88f4b0d4a195c2f087b08b37166c7df8fba8023004445443f380220fca3c0c01115491c3e00889268a470044291468780221a1a074c01101d11c1e00892248a27004428946ef802244021a7c011069d1b960088f708987004426146e380222612358c01126e51a8e0089008884b0044212469980224d0a334c0112499190e0088fc68c830044924461f8022410a30ec0112589185e00890a68c2b0044963460f802220ba302c0111fe110ae008842a8bbb00447e945bb80223f122dcc01113c515d60088f7c804700440114069802201a22b9c487250115261ce854881cb0db407245718ae64eea20dc5690835158600786e4891718a437742198b06086209fc4a5091501f603e813e8a07128c371435f86be140a040c397010110a62148b628a8b02b4897429b816a0a6a14bc0b5052d0ab605a82ac8a8718543c045298c1a4faa28dc0b51ed914562c493848593155416441f98ade07e227ec60923e1138e3049318868f0c0c99041b183620d1a26cc4e316c112be08680cd08aa002468240e589960392245c619227510de34f9098886b133470d43d797363e749c0413f802207ac09f4299816a0a621adc01114c900263618737013600241a24279819a49e2091c12304f10d4601280ad0d450b16030805f0a69029600885b10c760d4428a9309014a06947e9842b020e11b2143c027004a319a092c125050d0b06313847521790a3e2cb876b0e960ffc57042718ed21c5c31482b121de0a9c28b8c1e84d709ac5c784a9130109ae25384b312c507a6706830f1bf1029e0888100810307a40538080843b102c1ff8a6281cb045422880e50ebe1e220c3c30b0e1d01be3338df480b7050c6d34059860620d202bc78f00ab3e745bd40338606090c81c91f480633234383402f89521342016c60f20610046008805500b600b430390b30f961aac15a8303062500b602a805b0c0e0044018803304e200b401785450982200c28b84fd0b0e1fdc2568303140500be016801100aa016c3038031006620240178057100613f428b85270e7a201a02bc0550ae2136401682710022016c30386230c9a48a415a87f50c3a1fcc12b8b5b1f2900be016880904e2004402a805b0c9a15f42c081870fee12b410a87bb043a1f1c3e287fd0a2e146c38b88072222082c35881a1245216742f2806e805b09c4008805500b6194433c80570066016482c8699051e00b42c7858910b6061c19682c3056a3a4a016d059051e004433c80550ca21a640ee827100b6181c311864d005a00c410b823f005e061c83387cb0d561902017c057005e00c4019805909fa436428b82c510560aec69c8643184e3a4c71b826b0bb90a3e008805500b6181c31185950ad648ca138c05b00aa004401880330ff6416444084c10a2e147c9d1887c830f15d4401405b80220154441861100b6202c85987cb0d561f1438585790c9a015c02c82c30c5e4c0c181884b260218742a1882d0916095c13883110f4e) (ReplayFast.packedGroup 6 0x16cc445844721ae4ab4247841f023e0efc1438d6a92bb4a143ad816e9103216c86b906b1101216e42d87b68da3109c23644e1a32e024403cc0790f190a1e1438037190e34847158deb1c2204343c481bb01661b42044c7892082022222cc45909c1249e91184b687a30cec1e848bb927e1c1e007814e873f1c1c79d40a18b460282091c56d073d035e06b81228a0f15ac96a43d9821a0f62214c0bf11750e361c68506851b168c14641258bf204921c9c39308510eb62b683ac869f02d41a7490d962e0ffc57348f7921224342518916914b229476f47b78f6e3e22472cd511b8a050c65f48d7a16e4a7423648c991060f8446248a3818e10723dbd2ed0f6e435c8cb47b79eaa4bb479788670aaa109c93987b7119219bc45185ef02a604a47fc846c9193435c2d9841720d6140a2b0c14f0ac22242451c5b311921edc19d83d124e6228a3d8c7b10f1107a60f48dea91a316cc34f47b79e5e157c2b18555261e4bb4218813b026e16cc86b919724721a7c40487b70c2e05ec06a48cf85420a7c6b648b39e1e46e473c433ba1320df419d93e6849b22cc6e3424b849a092c03441858526061414b48b39b4a16d46e843c9879222ca009c013119e31c40a48d0a919f051c0a28c66919b3ebc2de48c599a231940a18cd8917f231471348bb98b21bca45cc8b91de921261c288be8fcf22ec71242cf859e21243f348cb85ee0bd41088298917b02c405b8ce68b7f061c17a45158a2a16fa45dce1307c6337a45cc3e319ed228e71388a31171140e71383111146247428189209173205c70e433b87a2162c84c83d5071a0cea45ac10d022635e2459cf85011d20d641a8d9e9157050c65648a99b2e35c42da8d8e914b16d477548998b1e077c10b42679b1235bc14f8d78808f011c1338181046d225610990a4887b39dc695843d1cd1223e1069352911b16bc88348899146389a441cd531986050c6e34881963637aa43fc5930b2e24ca0bfcaeb02fe0a6243ec30f1bd121e616b82f690e30c3c730486d8c2e0a5a434ca77260a287a433c37d2699218e0959341236d213e7c2884e90bf077c2dc485b8b661c7242ccabb16222aec1ff8adc90a71554873485198fa4d8c68a484f871e0242324c5b30c91205e2d988171032101448d464992ca2ef2109c2050425191e32385df0c91212e06d816c908f16544f7483b9ae639ec1528e42907315549d547ed874a053a0f9c1f3010d18c62d98631080a427a3c1c2b5029d1d8e15082a51c8d1b1615082a51bbd13861aa84e120bd00e601b803886af16b41fa83f107260d5a35ed1d50b5e4232356c29f1ac10d461a886bd252500e601c803519a9070602081c100d117d62ab81e503ba43f22eec1af1bb9170602080688b7f336c0568c788a73170429c85be84c3097c13086170b371a641944515815e02cc631411d823a036a27ec115021a359a278c58d2542085a261c39d011112be3c49137233d11ee0948469817605c2212c3df250e1b141af43a7837a4efa1d2c2f90816101455e43a3a0c634521d0c36107ba12ba188c311074633341d08cbc87470e8c1d28ef086233bb466283a71e150b3e3f383e107ba33d202dc05b192d029605282cf12890b86a14897a859f09542cd80a584aa029436c91a31072097c130825d0bf61a54188812f05c2053c4a382cf126e168c2ee9106859f127c2ce84bd1fc61f543eb84b50e961aa449289111e8644c44aa846f068246d20fcd2291255029612a80a505f248a44a240a584aa17ec05284f10621029612a825d0cf20b8409788e7029e075496687231e561f642cc859d1e9225c449b84bb014a25520c2c255059e10940c2942905f1061612a8425285211a40c281f911cd11a621282cf0db219e434f442588d225fc12a8185059e0be40fc88e70fda17ec2ff860104ee09ec13085f50b5e109488341f983aa416c35681f888d30b3c12a92290c5206144a29379056a237c27e819712810b3e13d82550bea15fc3388695059e0c46097897e859f09ec2fa857f0cee12d413d85f50afe19c434a8255025e053c1678763030a249418888e7032e25a48938946862309741708255107207542bd905b1e5611ec3918599126e1f644b8861d1e9212ec5a38954859f0974170825504be1f4c7a484bb097a190c4aa8707126d095612e84c3122e0c4448982cf04aa13dc48c42cf84ba245426189170622244c2bf890d1072097c30085f504f619c434a8919107621043e9425584ba245426189170622244c15a890d0c5220e412f86010bf6095441d87d50fa61e1c38b876909160a9c07f81a10a2a11bc23a890b08d20d04167890f0c12424497a920f07dd0b3e2bf82cf1f4a0fbc28b87828a2b0ad431491030c8e182428b8fa5121d0c4612e890d122a130c48b88390bf60c444828629121247cc8238847121e236417881dd0a29211e3da87ad0ed6323452a8fab120e4fdc48c431184ba245415a890d0986245c41c84b52346236412183110e5621063b491f3121100ce15a803289870974486860104ba097c41c8841123220ec3e886a50fa61da413084c30cb2431c46c890f01be145c48a860725e920ee80584bb1076242a420c30d10811f86308890889871f8424f84c2908317ec7f0483ba7c624643f084bd120e1c1c7a8483984ba0bfc2fd830327be246241bc37b083d20964128022906b)) (q (ReplayFast.packedGroup 6 0x1ed47e0889f137e286c27193ed03ba4d5459c454b801e2cea277c4ef240e053a277c031030e13bc0a78607001e17e443d8a7103ea0bfc12d896089df4f7c0184271a70600c212bc25704e100c645d803111210fce52a92031f6900c62a580310eea15fc2b08263827a0fcc277830704c63fb23bac5610eea0bec3fcc13d27651dd62b0803106e704f41f984ef060e34cc131c26306e509b609e926b0ee900c62b0826d00621f96176934a8063158416387e5031228cc59e913300621baa3f2c56104da1f943fc4a37860e28d21b9c39b07320dca3fcc0f514364c1c4df437386e6008a3f2c13d05de4eca2a5c7250ac109b62b087250a962d742b0862f04d9152e2a58b87167a28cc3f287f90f89152e2b0862d04db09b451b854b168109b62ca826d0ad648c417e8a35827a19a692786688ffb3b3c6c284511da5152e3fe91f4889315342a5428f8ada0a3a146c581201e4d3c146418d8892184c0c6426d8c2209b2518c6e51ea12896350928c864f18f419343d1876e0f42508c5a5049e4c9244ec0130cce0e8a200c2ef08011a0e180889d0d05212e17a82f704be063c14c45ff8bfa17dc2ff47c1a1c63212307c84b02d517fe2ff860f0f810d4601a835093df3a146c182a31c9d27a66c48e8d054639524f3cc991a5a050c6d448a5914a3992427c5550ab6213a4f2cafd08ee2c2a4f1c4fd1a3527860568ce0838b0de48cc81c493bf277c23b917e93bf47f45aa49db960211d457e487d932e11d44c7441d90fa276a02ec06500ba107241dc2af1075277653b847514dd276e561847715ad27564ea847708e228aa4eaca1908ea287a4e8c9d11c45274e1bd934c8baf15542ad85d6819316c403180c904a6470c3ef49d19c52132c70e487d88ea11c4566485f9bf621f46f6477f872a217c3bf49c98c860a5a34bc6971da50ab628f82ac902b268c40a89d2938331f40a38d9a936f2944a148ae6907b4ae4572883d16810ece12c83b2936311dc238895492ef26c44a341ff83fe25dc7c0817925e526ce23b89b188ea24f21e4c0c307924b9a4d2c8e708ea23824cdcdf31ace0a8c6f14199837e066497944eb902e13aa4c9c58b23411406280895493230e3c1ca841689bb16c426e49878186465a4c2c06126c125c65118471145d25965448b3724522dd24b1ca3525de2d62497ca5b28522bda3fac4350fe9248605a9000921b128423b87608fdb1fb470046758d3e19d2332c665166e235e23a847116ad22562548ad89033206471347b78f6e389a0f2c1e5217521e655c84b3125d219e34d8ed28feb387c71284cb1c3110d63fa843490b301948f6484983be008a3f6c7ed1c05206671184cd1c3910d621a8e208f6f1edc71447f5898e132470b47ed898e37fa3dbc4c71c4513ce2798a9287a3170c1e8477f8b063f52095c0b5084e04aa3afd42924522d4a371c3070dc51cce2aa855b0bb11c766e08d4b028632d2368d28515bd0b8617082f88d9f0ad43dd45e3897a3f6c319458785f204bc55642e185c2244a2accdd3199e050c6ae4531825e2a5214ec29d187a2baa284cd491b7e050c65944f3a8522e3a275c81912450fe6311830104b242ac79943d18b8e15921c5cee9061e3aaa1a4c5a307f10cee1a48bae8623157c307878c861300f402183f085af0c2ca0242878aee129c1fe87f484db184c50d425182da0b5c0b3422b8b02508210ec3fd228d080615787ba823f16742bd81d525c213ac39185e320f102262d98089023e4914100821d033a13ca10ec5590b661a847f942018b661a7c5f5411f823e3d5408f822b011216cc33684f304024e42106c38b0442094208fc22b04da02242d99245023e13cc10682f122864f8c2d9869f07a20cec188411f8456199c83e822b0b660224279820705de199c336866b248a09b411f8509023e3e9470e85b30fda0a1c10e830910b1047e1c292ab10924ba408f863b11ae13fa284c22b0cce19ac7bb43118622138444489208a070d2c01144f38a5e435c80b848e845709b404485b30456223c25b93e30d3a49147c4927309e50a1e143890d080a2b02115c0890a0608ac1c78f9f0a11140e28192ec8a133d7c17b450384da02249228927071e3e7c84a82f7041e0f4c281816d023e317a281c229011113ce25b850310ce3cba270ce271c3a1324714426d8b6602241c084e523a60e2c13684e1233908a610f82290ac9138672d852e84db16cc044838109ca138413680a925a605b2270c5b301120e042728f3b0b6602241c091d309ca002c43c426d87024902044c5b30f6e1c7404484e104da4b4c5f544e1811216cc39985310d9d0a1e205890c8113022409492ab050d13666a68cb70286370a02dc05b1a5509866dd8caf02863512095c2611a5102262d98287070a4aac03185350c76047c027877f0f6e022409584b70cd619b42138493027634a423688d704c2142444a84fe825716cc14383852556018c29a811f0efe1edc044813d0b0e18ec368838f026e04ec28486990aca13640ef91d681131edc2d9871d02560222204c93b126e50a4483412ba1ae488c270408989e60a1c1c291c9255604ac08585b3088e37ac6908df9190e35ac3c481b9006e022436b839d0ebe1f7c2048e1c9103003c57f44f389e60a1a42dc0bd250102262238deb190e02cc6908c871b3e02246b5428790b61edc44083812392) (ReplayFast.packedGroup 6 0x12ec0c485ed059918661b98201071e163c0f0813d058e12ec0c4849d0aa617f49c882cd962a28d430982fd140507f609182f500621a6c61c82cd03fa219c25e84bb1616112c53045ed895622522f4c4a90671154e25584a516690b3609182f50d3a381c16685532352055c1818eb68aa7048c17a869d059a30e400542cd82461a7409182f50062381c6778d4301d63b4c25e84bb15f9048e0918030844f013411341d78286355a091c1d704c6048a0ebc1d7059a27ec3278a46859b075c4b281230b4a0b340eb857f0cca12142a982f30bd237fc6778d3d01d62b4404289c48aa7169488383950aa629ec53684b90fc5154e2d29107072a4d1415e855312bd08d62428dfe83af048c1318123059a075c11a84bb13ea04bc5154235846a1b3c51542358b4a17b430c839513aa121411a8ecc8c33186423a874d0bc61dbc3b689f31e9632343bd4619940e0ce450945ed89521b3c50345bb894a422a0ebc12303ae098e2bf826283af075c0918201097612f42bf85a5152216ec5278a8514c20e542428a6f1cb641a417988ad131d16ee2258ad716160e545998e5b01d6272c89e8ce50705112e31182bb04b20c0419e91ba86731fc47dd42d9883a02148e2421d8b3a08720ebc1d7059b0b3417992be859b048c0ce9418824728dc0914245827e1d64388913283af04f425a838f1eba0b64a19412383ae09140918adb059a0e549c785911cb60dd417992e70672273a166cb71161e28bc56d84a9166e0b343869132859b165c1c4874111761bdc5b34123848a075c1668a2913ea28042ca83010952048c2059147130612f42c6819d03ba4e4450642cd848a075c166844b14c212f4100444b872a396c1798395149e4e3c2c88e5b06ea4b9c4c78339a5a23c92166c24503ae0ce4180844b0b760964598861901d60b340968f51084218bc2f645bb951e2c2425e859d228d112e2ca83010b76451c25e82590896197c33a83950d0603ac166812d093a17cc2fc85fd273a35543768d208ceb105c57e8e1d01d633bc6aa465f84b2197c3338675072a1a0c07582cd025a12742fc85fd273a34ec68a86ed8fbe4b6a341ce5b12c119d620b8afd1bfa03ac6778d3a8b770fec9c78a8e889716541808259089612f433a8395273604b437682cd0c5603ac59785bb12c119d620b8a8f15fa03ac54c444b8602451c3418833151d0ce612281d7152109160eb858b096a19d4179819d048a28bc5b8800b161e10144ed8b37094a03ac68e8d53018e46f2122c58b096a19d4179819d03ae09144118a2913ea0c0450c84a5067212f434392ff14190ce62ca9147080a002c50642458b1612d433a82f303ae091453783030671091625a819d06020ce41228b30867312d425280eb13b627e2122c245097a002c57e42458b2a0c0412c917b0d061f543e887d9025a3d2c355939b0ff60c4c18a8afd10ea21cc2a0854d057209120ebc69f0e02314c54481d71486288c4b88a0b0816135c3b887530ed23ca451d85850c3620fc52341d78d3e1c046298a8903ae2a2402588d7090a3c547678c5d0cda0bcc2258a8108163c1c0ee833883af2ab452e8a7b0816075a380c69f18a6227c5458700913f1a7c62984bb0c5a227c54f8a5705f212a47cd90df0e992a7e31693810fa61da47cd8a9f14b1227e34f8c530c5a096418091890ed23e6c44f82f9153f12a435847e3894a1f8a4fccd1d0d1a35220ebc13f08e2075a380c4bb153e11c486784d106021db438089f8953f287435889fe8fc704fc23887e28d6312ec3589380953b12a42528ab49533354c6778e18952b4fa47834a91895212945614a8f951e2adc2058b08951f10148964a8d8286373251fc4b9080a41fa4f6c857149520e641c8a5e93b7335c07d842f1ec5141e23889da889f14745bd8fb10a0d0636227818c916312ac3cf472383ce0c1c1b993c08e4317e47a84641a51a055c70344ef89de293a168c8b104b2075416887210e461b9c3e5814d0c82021456c48b1949e2a1c04288b08aef33143338cc287672ac44f681d515f22ebc51f8ab10aee0eca545c4a5095227fa1e7c4ab079d2a2625284a915a1193e9148a228897193c57c844b15a12a0632782f908962d4a53ec69d05f6398a532c0a92069298e72c8eab054636521e7c4a509522b3a1c8c44d08aa35fa192c03d00860d22047d0a1079e0e441928061011d29066fa8a411b311fbe3f78df49483051c63d485199ae2142426c5a3250a403c368426d84da0bec3024641909a43ec4d04605827a18143204a3f948e184c5d7496192c22cc251ec7d523e928cea1489a8943750a44dc49bf824626ba4b0c9bd02462b0a2ded20d0b7a020c1c3932691770ffc1d4489f959a281c3428ad691034af47d4487b8dca16e216ed35105b9215ea148abc907350a4580479f8f3e3e74894444b84b2112a141c2f905062d420d1c60704b6068c9bd4321a6e2436400d8021064216e23bacec11d7e11446bd46b7a8522c7229dd429166513bea148ad6889703ac42b41a385fe14ec9ba844b0e2a122a018c031030e13bc01884f7034509c612790350d6e34cc05c8aeb1071068e0a7800f14e200c40d1827109dd152e575926c84e3053c00785ad072a2cf49bc9107137d068e0d1814f001e2cb20d1c2710062053c0078b3d27be17dc2d78629001e152c2c9851d1102068c7cc87870f32))) (q (q (ReplayFast.packedGroup 6 0x22e20a8c2af02a10b461ee83e119e50b1605e84e8822313f44f181111a0d07160e2850b058900ae013802b1a310b368848f8f04650a1e27a828684e709cc4f784cb04690a1e6f981131a35080e1438203099636cc65381431a790ae60a78a39285227da15bc6ad1ac509ce73f82731af908d674082351afd0a1e6d88d3b02863292139c2a31c9509162d692991e760e540b0816307ea196c35089d727c1040e9f1804a81f703f407d9143020509062658dfc84032b4c02541fd861e3252037c4851c45012e03791c7009501be100824103fa199c018806f13aa121470f84a5057a287c15a8df2840309040fe866700961a54018806f23960914376830d205e080454589d5152909160258241044e07f433081870bfe4fb417941fd806201bc0fe82450096090434a803100de1bb48e589d51d8a4e3c1004245a57e090602585bf006201bc02586a1057a09047018ded048a12e40a8830d10be17449c7424180de00c412091cb151612dc4ea8eca84db3b342298d828483012c2df803100de07f4120803100de055c0a983ab239627547408eb1054235fa122c2b514550906025838f07ed08d61518e4c840736dc6a08143195508063188a0483fb275411a4151856a284a075c0c104060f3205bc1431a7d01be02591c7006202dc0758485057a0abc6fb806f098e37ca075c0b7009616fc46340b78096061c02580b701d60544a0a82f282a303ac2df804a81d7012c0a880310756055c8e58cef055e34b40c38e8101d64c144ee4151857a080401881fd02a1080615e80b7009600c40fe88c30d5e1a8417a82fb0b420c2c0f08fea83fb02dc02581fd0616080434682f4840333bc0fe91cb057a02dc1c79291055e3a144f38e81078e2e420fec0b700961abc12085f9172d063638d812108d205ba0a8c2af1bf1053669c8daf0286328208fceb71d0e0c3c73140b78062012c8e3804b016e1a540a6841702a2472c1d5811f031a0abc0dbce99098e3a520c6c3a5099a132415d8ea0823f1a5408f4151890a052a0a6c04b016e1a542d682bd029a1bb422f815d02aa1c8493f414d890a047c25484a5083a2b3415d8df28297053421a814a829b0fec3fa86671c06132c6ff411f855e047a0a5ce190cce37f208fc06f23961bb408f866702473a145c88e80823f3a9c74f84cb1d2d01be0378dec816f012c86980b70062012c08f818705ea0af45228ded1d0a048c56c8b0d07fa39fc09fc85925b5048e25c8a6b164e3cd417f93fa823f012c05b8031095643d430987c70f8a1f2c3a087690d56061c17a82bd023e3dbc17f82fd150a293c53081512206401443e411f9e6a0abc7b782ff1d0a12e453440b7809602dc512830b05ea46a43508640816f012c15e80b7148a061c8d4839505ea02846f6817102ae05540a9806500c647541398e0b107502de02582bd07b600c433c84ab21ea1f143e487690dce061c8d482f5025a052c0a680eb016e0aec79a8e851bda13140aa876719d21b0c94940b7830e0bd415e830d10d1012e0918031016e047c5178a49031a04fc08f80b7146e048c17a804b036e1a745218e070016262412193f314f906de9cb813f824600c405b811f149228bc505813f024600c405b811f149212ac50591190f7e3d1451b89fb27ae46a20c6ca170972432c511413f942e12e4143411f824600c405b811f16ee12ac87a87c50e1644cc59b411f806206dc25590f50f961aac08f8a3505fa3dba08fc1230062047c25c81b7095643d43e28753027e1f2435480b705ea07f40c691a9025a0e54025938f0b220fec1ba84d708ea080469983b284031a749688e06831b012c53d800b271e4e5c4e283fb0d3a15e426b8c37031907f687a87cb0d5629b417f8f6e82a31694220411f824600c40db84ab21ea1f143a9813f0f921aa405b84d307f6047c0a88309146a09b417e91ad16a5054625590f50f921aa426987c50ea604fc582840502a22d4a0dbc0b7024600c41228b5882a304f439140b7816e048c0188151036e04f48d481fd097a12ec50641fd824600c40a881b7027a46a405b81fd145a28041438a0c83fb04f48d481fd0956080419c879f140d08064fe8731223107f650485e9142906de0a880b7024600c408f84bd097628345168a010bda27d41ca91a9060204b40db83b1144e13744c14151816e048c0188151097a12ec5068a2d104628642a9917d0f7e32341a389f5146a09b417e91e50311054605b81230062047c0a88a2d14321cc48be415182a212ac09e90cb0f4e20842898a1c82a328842528303219d047e09182f510cd02de0a8812303fa0bec01880b7027a46a410084bd097621ac30240b782a2048c0fe8031016e12ac87a87bf1e8a080425e84bb06e646a409682d1131e0c0489240b7816e12ec58a85ed139a46a409682d0816f02dc2f68ad9150e273418082d1023e04b48d48b0c816f18b43f183cf14f20964180833d0d021c9c3b687d1062a0c4c26884d31e960e0c05b82b9056e0db44d5880d10221ac43784151824607f417d87f9024600c410084bb0aa612f40fe82fb059a43d43e287bf0f921d4c7a286e706e60544537838313790546075814b02a204b40418f510be610842fc85fd273a110c6a1832b26d61a721b9ca61070626ba166c201024600c425d8a8708962dca0fec1fd06e6048c01881fd027a18648d482c70402) (ReplayFast.packedGroup 6 0x11946298a35027e4a74179811f1d5634e46bc8ceb19423a743c483e100d602c479041398096003c07e8cef044e1b342878047027250140a680bf250604144ae413981fa012c8d786cd02b60de207ec04b27c603f4007813d032503f6023800f0096054416b8138808f01e4025858d033a089c10c804b001e01e40ce91af04a2054c232804701fa501480a856102c6314c94e8ef308be3f62128c04b001e067402380fd044e50140a680bf088108062658e9c833b012c0078047280a38341e78df882a3003c0258df902a238a20c6cd39194235e43d88cea81fb3de40c6404780f20674007804b008e055c07e8827200e1e341de814c808f01e4007877900f248740258079001e109c0c98639216a209c219816108ce11b41bb8e070cd6011a07ec71b19ae450c07e806506f1064e2b08e2908be37e20bbc2a51c91058e99181491d1904e61798e0680f304e403c804b001e0bd416b8163020a3e2c6fc817b1c5104e603c804b02c604147c5813882c7058c02582f502ee089c3714163832601e40bb8163001e012c922850f20fa29cc34b8c391d0e36146a18ecf0f06039422f83cd1d91064e677817682f704f40a84177809604e417a8251007a1b8a0b1c04b001e485403c817b02c60bd4290813d029b003c025855902a205320b1c1630096003c90a8ed31d0e05dc0ab83cf1d6d05ee03c926502c701e409c824f05f5047e7678d431d7a10ec0a4407980964f8c0b182f5027a058c17d82f500f2047c366850f044e003c02581931d5636bc72f8201031a225c0a685fb0c0205ea100cc290d9a111c0ad815d1af233ac05782011d3a1bb496988a306e63f32100c0d107c2459c36086d5014e1e2475291431a71064e0b1804b05ea003c0a88e79060e0e2a0b1c079023e003c34b8e871cc605dc0ab816282ef012c0a8c783268a12f479d8150823f08040078177027101e608f82f5027a047c17a8079146905ee8d88463250501e603c86cd023e0bd4007804b02b6109c91192211f3e0de4944873280f3047c007807902ef0b940f44079823e012c17a800f02f61f3441a807902ed05ee38d830702d105de399878c823f003c09c820102ae047a0b1c30f1d6d04e60078e06826b278464341239dd23b942658ede8207132c07dc5b51e3103060608e7281eb037416640d593a205cc3db40c19cd6339c73484251b4d02462ab9054808f116c22c400f857a011c02580d5001e49140a984650122109c7aa930f08ce18ec36683548123012c1858047001e491406a815308ca055c0aa8f790b9217442e2810324ea1b3434d809108961fcc2b0929d02464d140a88149097a204a048c043026a04e43c0925703ce0c2434c8f470ac9003e025810301aa0244060800f24a232143f793450f0612f47aa8150801f0c2c06a80910182011c2e887f5029e003c66b81490fdd030604880d5008e012c06092ed232d024604880fb2286040c34d86670616011c2e880f5271e11a207dc1030d36199c18580470b9a17440a58e0507ee053a048c0d50616011c2e485c502064b7c34d819d012103560258f890096011c06a80c5248a143c11386cd00d204141bc40d581aa040c07d889d0d3503ee18580471ed600fc2e485c5012203ae2f885fe8123030404840d5808e1c6c7b5409181d64d5a023c0fb0616040c02584350afe275c7aa8f2f1f1210c42b1855b073604dc02382270a1e1b340a9813f0d0e0ecc8ac866105e613c40bd81911a5214ca023c047009603ec7c48cd7057a040c1ee804b01f610d47c48f2f073610c44eb81030122261c86b8324808f012c07d8f89026e3cbc2ad8563086210d44eb830b0afe040c17e815702c60584023823720e6068434381a502ee064c06a83a483270af4096839b0abe156c9878f55084e1ffc0488987234a01848ac866106aa145c8f084650c4211bc1dc84431bee0e7c0a782b90a62064c1fc83ee88874d140a881930b3a22041f743b9857a37d43f38150876719dc8d783b2874b214419c439f899237c2192c7f50ac10c463b188cf1aed09ce06183b8834f0e946d640fb81f60c2c0258493034e0c9421a857f04330c4497f839e834f03ec09e804b084e110c08184350cce0af466b8561043211a428786cd02a604fc956846508ce18ec1aa8021034e09ca234c2bd0f8237b422fd345097a054210cc103086a03ec09e85610cce110c96c919700ea435c12040fb80963cec3c6821908860c2c08184350cce03ec44e82270d9a04fc956860508bd0de6213846506f2119a07dc55b0aaa33bc07d80fd10b2175a21ac1030d350de631d879c81f71c6c8a1816702d211941bc846b01f618ec7a392d68433040c93a84430616012c23484350f1a3cec1cc91a504324b8c14e44698616012c3c6839b23a2175a07ac2bd112203d40a48dec88bf080c2b0444b93ae012a221c04b0206275c34d44418f1a0c44427407980f24742120cdff0482380a21ad223262106b6021831f0dc906ae0d68ddd035637621fbcdff0c7e37b21f5c37106d6383a1eec7ef18fe0f3e181934486130c2428183f0879b002c37643b38bde17cc23343ab81620f848b340b7995202dc6da43a59abe0a8c6d14149855e0ad450f41479a6a05240a3814518d1052663981491a190b360ee82cd042d0e0e7458d870546394a1b9c3eb08c90ce64e08e008617040c34f42d185a2)) (q (ReplayFast.packedGroup 6 0x4632021d1db22cd00460088dea807b09f41c540119cf20f0c6b8834500b639d4094804319ce00f405d801102ba148c0348e731cca39ac1be84551cd20d9c38286db05421e2472f8d2b054a1bcc9378e41003a036492f863b0909010e02d8e75078635c4021844708aa39ac1bb91be8087025c032805b1cea010c1c0837d06ee0302021c3c31ae201946d3805b1cea04a41a2804300d24b4c0558e7307c2459c36086d50f120c72021c065078635c46d380d10086013473583e3012a1b5c08791cd1cbd0256361873725264a1c1af8c971ce602547344065867a055467380651ce60f8445e805b1cea04a41e18d71068a043406683a11cd6010c1bb85232552325c94986c10daa0404223848680cb055c732805b1cea04a41e18d71068a031c1c085c1054a390202dc3c31ae2114402d8da702aa339c07881211a561e2407286d71ce61b0c2a28c9700ca4b64061843c81e3016c0788da680b70f0c6b8845106ba39cc1e18d7101a2029c36986c9018e04b42378171239a1b340a08e5f00b634ac37a919f052a03b473b8e63205209a471783bf106e45e442c85a302c617521aec4510996120a078d2f702ae055467383c31ae20d1469580cd01ca39cc06380f10b8208ca087c3c31ae2043c08084551cf10d162878dea812b0dfc45385a301290c768e48d2a80b7369c695814500b6052473b40f19a560d741c0837b06ea39d473490291cd6045418e83e3089a0d1439a86c901de03c4201c269001d0f0e08d8171080634ac0a98da7019e39e405f80c700b60f0c739440381a61bca1e1c15919ce22f403883e1026704cc04d433da5ee34aa061c3c300e9025606183c3012901960328149067a39da0a4d1d102e6222c0a4858300290cf673c84c7038d0ace24289d0844f24941138ad709da2b32113c227097a2af479d8791025a2bb4182942b1f9d089e11387d1060a159c57687911fc62af2113c42710c221747a5825b060a18bc82d822721ca0cf43dd81b9025a1db41598f891ea2127c55e84d30806101c20286f089db129418090ce890310e42404385870a01a40e8932c89d3147428c8a9a83d307a43c444df807e41c2231c707038f071c231872514e1118e23182c70ac1118e9f18030838f003c49f417b935626a40d1898a80cf090c0e389ad00ce061c4c540678486071c4d6830d0b5e08fc2d982ff02f621548ea80670b1105ee12189a3038e26b49f1848505260c342d9899d082e10140bd8edc838f090c0e38462867f109c387878c838f090c0e389ab06060ab44d441c78486236c00782ed048616cc19f87d30ed219e44d484e305c606fe34f88c0833306640df81c717850ab63038623283d0a46156829085272b5c1498adb09de247c26bc725001d0a4e14991c6899b21bc7064293899a0a4c0c38a4e899b247c00784cd27ea293a266c2930d2a2b542d7830d056a0bfc9bc89a10b1a247c00782f11bf639ec258908885272b642d7830d05fe181c15a862922ee096c9ba89a10e2a1ca40ee9021054d089e18a87290e4e3d2c64686a683ff089c00784b11f1604842d88293052e065c30e81fe899312ac32c43df8c5e2564313897e83c7078c424400981620f7c00444c58c0e48f2246c2ff123111e628b851d09d90c86190890488d70be4473930711fd0c26184897e88d32934233c12f1599118e519898a86170c2c17c445f8ada02143819203075d116663e93531bd107e60fc89068723255449e9229121509b63ba839104d9113e90c85b680a71dac1aa401580a60052139c05304e50f4602983d084e3014c13840c980a60322225c0530efd110e02992fe83cb014c0f241ff80a607fa1e4c053079111060298ff6841b014c106443b80a64d5a109c053042510d60298808844b014c11243bd80a60ef2092c0530249025602980948867014c82e443180a63fb21fcc053283101fe029807e87ef014c7af400b80a6002a1eec05327210f660298f2c879f014c69943cd80a64b221dcc0531f090886029822081c3014c070427780a609da1dac05323b90ece0299134874b014c8e140d980a603621cfc0530ac90e2e029860286e750a453343558ad645ba19fd1f5134d0c8e33e900d0c5a2542190d4291249008619083228037006c01083990b7101ee1b8807a864b458c847430b8ebe29d2184c337129508a6029820f04510bd625d907683f712d44c940eb876a274a029c053044e03aa029c0eb00a6010c020803f0bee17f426f8757091a07ec23c889285af48a447f40f1887603c2166c1b90bb90ae683489dc80a7014c02888d284cf1694846425399922a346ac42518dae029a00cd1cf236e00620f4d13707b1075e303844e82ef099c1508176833b06f40d781b51c59064e1df84b6831b141c4f2418b998e075c6e5417b88ea26a20b1c66d0ca500668e7848704a607a200ac019002a005c0f186ee82a33d6c337414d85f2447c0c54149878e221209cc5812341047e4978afa81fb17642ed859f0a6503ee044848480f3188c9098644809703ec78340479ff64c8a007c2bd023e1b34007804b01fa3da41ed804700f2111c09c81531ef2055495d814d031a05ec62982f3235e0524460833f274d05366ae8d031b2a1ec4667413980963cec07e411f801e012c07e80471c0e3cf417940fd81fa011c03c800f0096111c677813902a6055c0aa92bb235e) (ReplayFast.packedGroup 6 0x3c62c585950b560e3c25a839f054e074c0f3812d0f36242a043c095260e242c3f288f4808b1dac2ca840b202223842c681dd008a16ac1ee892d097a0a3c2fd94330a010116470858d0ed6480428b840b0ada1d2c3a0859512a2455c4a7861b008a1f3c2c8892d097a0e24078808707590c26184897f025e426c48c4325849e07743de42af85fe0abc9e1423d87261cb20cfc3b308c6067c9f18a87047a0c9423a8aae864b12145438549052a29aa11ec3b3033e0c9411e8a6a864b471c215819f07664f8c54384630b6610c423a832508264e0c1f7442b833e118c1d9842a864b067c23183b3064a4f8c543432589720ef4535419f88c6471c34a93e3033e06242058325150a12e40208914864b4f8c23191c70d2a067c0c4856d061a47541f785930a3a16dc3cc8769056a0ae4323419fa7c6471c34a846307660e7421e880f082e4e0c34a83ef064a10c45428a69033e1d2477b851709d24284841432587de112c54182b50a3a3a641928f0c889711d42428f04887b487404f443185f21a54557442b8952245a1d9c46327c60ecc54290e90f8a1da430391f313ba440a1d9c4630ca210ac25c83bd076629a2215c463094e44643e486a921961d3453b441387fa1e4c3a384ce880f181c91d90b287a3118c4d88976838f3a8c72b82a31b21019e033846681bb037456783ff00ce2b440e387d30ed20f44203899f260e1f944ff440781ba2b3c17780dd159e019c1ff85b3159a1a7c27188c1158d0f460338468838f0ffc03391f515a103761ff806715a2165406e89ff23561efc6468fa281bb101c033c30d159a0ad403393e3038e10748e383ff0b661a842428e8905fe29349fa83d080cf45441ff85b322c6107c15e93e3038e10748e386a1090a019c17891cd1bfd019e9f1841d07fe12142d9806701ba4e1c55a84051cd90ffe1e88725149a104c56783ff1586068c56644138e4a2b2c27b846887ff104c52683ff0855104e5668acb07a247bc5688413159216640f3825d056a3e8c3e987d10ed21a948488ac7077615f44cf843111422b3c1768fc30935104e20983d088574f8c5684413a706101e56883ff0e4a29321ffc67908cd0f5605a82f10d3e444a1e8c00f12390f0ea1489c2877b08f414a43b98bc2177c90543b792fe25ec23e896c821f0bf40874257890a1fd201fc03f04ad005601f8014870b00fc1c2433f807e0cfa0f1c03f03c5006e01f801a872f00fc4e44021807e00821adc03f06b5086601f8218871b00fc43d437f807e28c21a7c03f0dc504ae01f812a849700fc1254345807e21b219ac03f10490cbe01f92a8862f00fc38742db807e1a1a164c03f069d0b0e01f82c8856f00fc37242a7807e1a8a0ffc03f0c8507ae01f928281d300fc215407d807e16e2011c03f004501a601f8068809b01342d08693007e03a41ec405180a21b146f04051856e3592026c5a107b200fc026863908c612140288689218a18dc2fc86950b0207ac0ff828d0a5a0b6c03e851b066a0d641c641ff83da158c1ea87f5218a4a7a028c04d0c6e18e42fc840f082a0d64028803f077e0edc1e8832903da07ac30a40518bf204042b18494809b3e1c1c785a10b020e7c16a8f3e80834e0c0268040809f143c3668534809b061c2d9830d0b5e4f8c2428463009a027c027833d05fe26bc4dc84750a3a0ad477183251d11013e2c9898d14d215bc121851d056a469a026c00f0b6616341789107009e01345348a610a3a0ad423a86470f6a1dac3be838f1495013e0ee92f300160e5c2a54041830e16cc1f78041061a16bc9f19107090a118c026c2ff001e468c24f82f1099a3ad475886cd077a132c4298eaf03fe1392020c18707de027c4da9379163900fe027804d02e21e8c26f8051009e0b0c2318041007e0a9c4cd43158b2a2332169cf170df23c02168c4051e210aa625681c6854f0a9c443847510ed0a9e8348471113501e6305807884b7165c8ba424585a2219211ec09f061a299211dc00b013f027c7f480dc82f70ad415780d881bb0a5406e91c70cce0c3481740dd813e4afc14a409f82f603749fb91c70c6e1a5404f417b81ba3da434a824481bb4f8c06e82ff030e08ec2d693f7061a02a4310832f02f608f415a89eb06fe0c546eb9118847b0bfc12d83170e561ca438b8f4b05520a9c07f81a102de08f409682d281bb0d140c380dd132e29641bf93e314b2245401884c90f9246a4373812d18d903763c28345030e03741dc803081bb0a540c3830d238e4e3c2e880dc8773181c23a91030f5e1a944508f3902f50d160c3823b0b5a296c557899915260c3494c8a8708ea1b4448b82f7010a3244653924508b108ee186823f068903768ea83ef24fe17bc94c85ad150a02a411c80dd04661af415a92dd1f960d0411d8a7e868b4a6405486bd00c60d121d9c60706bf11d41af417b82f60a4a1bfc4a7029d0d7e2f3903086af39bc1af8e70813f16b418680a906ae406404f435781520c3442a933b06ad0d7e2638e6c868b143c307433d84860cba18ed3670dfe45c214ac30d144909f630893d884af02d430b838a82c7163c1d9410fa356095c3e241018b420f6200ac583002a112a078c59707120ffc1f340e58e3e1f5435340d9801e23fa061c5950ade090c0ea867f08261e542de40c188d625fa040c3b901010256180937680cb435c9ac405b80da)))) (q (q (q (ReplayFast.packedGroup 6 0x29c36d873b01323b440b982090962003483281e88133131c240405b806e012405580611d9e000c6c280431a86033402d815500e602e46dc8ed30ffa029c36986c90dea3b441e383cb1d924e9c26582e880b701840018d850086350c0868cad0ffa05546dc88ab00b500de0308ecf08c600dc0698ec8806f00dc23180611d9e000c6c280431a863b4c3fe84c71c0e3b44063800d00d312bc20181e8806f018476784631da6132c76480bd1c0e000c3fe8d850086350c066810d004e00dc05386d30dae1b2404c86b500d23af49d391d9080603ba034c37b035206bc093806881330184767836d06d20dc41b18ec91d7a3b547618e0706b63a1c0018d85054605f472840618132000c6c280431a8601841be83771d8603ac3c484551da503ae75e8ec90006361436b873706ce3b4a004c361001102661c08061891e04a470340439c0e026470380eb008636e405580bb19da018476780031b0a034476987fd07c24a3c053406181d601848e440eba4c6381a069c4cb1da502660a08ec880874bdc70340039c0e000c76780431d923b4c26584628087034c0018ecf018e054c6dc809902b2041c67686f300e2350c0068115019e010c455800f124e44540b9409982a63e2406940438dba03ba006d3a701d60dec1df883708324a741a4400381a6041c08483810c3e054c6dc80d308ba111c08d8ed302b2056c6768eb7000600343798d42801b33b403880c707023b0c0738043002202bc04c800d0d820d943658ed506b60e140e58e87001e03b471c4043839a0704743829f1ca100360138ced00e206a401d809b00861b0400686b302263a1c0e881c31daa06c4728410982a636e4069845d1d86111c7698ec906c205640838ced01624a1c21280430d7e3af418d86b90de646c46a18cad09864d1a069c11b0212054c6dc8225195a01b40698d431156032c769815902b6099467680ad0265000e76983db07c6000c761413388c60e4425c8132844b02fc08d8170835f3a1c0da81af1c7106f61878010835f3a1c0d781b9037a394473182251da908ce2d987de844b464c00f822482fb0c7c96783c12546142c0be83e9073d010e1f18042842b0c048a341b78b3a12f41f3410f836e07e410a898112fa043c147856d12921ddc4b58233006623a2119c98123ea26044be85970faa1f4c3b587170ed216dc28b80df120216dc28e89730a2e188c799847312ae485c2f24215821e0a3c1198291054e47d43ea87d10ed61a9420d8355042a145c4a080df010e23ca153d1f50fa21a9410a803311bd0a46119836f128d08ce0fc894b03f225fc30385b3021e165c147856d073a0edc9ea82150f8e1d04961832b241223ac86c833683f306dc0f0c5b321a506de087828f036e06fc0f0846303f2182428f9219245507e60fc8941030e2a9a0fcc4630712165c198849f07521dcc51f884327c624f20f0c1bf036e043c1c48597051e118c0fc89690662127c1d481e083f3118c0fc87410dee251a0fcc46303c31dcc4a3891127c625520dfc10f051e06fc4bf84630182251c25081e112d21bdc3a087731ee50786231894709420e242cb83a90faa12220dfc1b70b6606fc231810f03c22504486896c83c3411c915894b0a221e520dbc10f051e0e742d981b70bde186c330866b082e118c0fc81e11056251a0fcc4630b6603ec40c86cd0a1e14dc34585a70c920b420f0c61b03c225b43bb894a83c3186c05a809523ea07843ea81d90ed60bbc20d82e283c30c046788941281e23e20dbc1f9036e199c24f810f051e0e742d9841708c6471c4bf864d189a07820fcc1b70cce127c087828f073a16cc20b846318a231340fc823301122a548348291223614940f0d1f5097a07843ea42919296096e04a88de8467127c23189b3090a2a520fcc667238d06de147839d0b66105c23181f901f608cc0db80fb04b63c0c83488de84b7118c25088de846703ec23185b303de090c3fa850f14e60d5a0fcc10f01f607e4231839d0b66105c087828f0466239c0dbd1a3057a05ec0db8e96846729543cb8f4b20b507e648a840111ce29543d086ab04862454176817b063107ce148865a83c30e242cb856d0e821d2c3b5854f075e41b40f9825a821f24dc0f0893b0466078408789391276188c2d991f507aa1f4c478876905761fa449541e1830e07e2087c56d126e078449d810f270621fa087c937054e147c0878930854f0a3c49b86070ada113a087c28f126e181c90488dd0ada078449d85170a3a037c49988f1021e47520f0c6070b2a188c260809523ea021c3d9851f11ba1f54478890712620bac0f087388523054c0ad853c851f0e7440b423380662372060c14f097a24da04ad1f50fb21aac01981ef0b6619e404a89150e4a03020c8c301186501160228755129e15a486282fd05d6097433c895507be0a42022c04512ae242c18082ad12a901164a68045147903c647a91f50faa021c0228956810f47d491f87d0808b021c07880450525021e3b5878712a2021c97c8341032223841478591125906463c389510a0a06843b5920105261d2c2ca800b125a101425e92d50a720c8c2a0853f047e1f441f38f4b012e08cc183901b1215021e4a8862b09b6193428b8519129e420c7d2804523ea0a4c3e887d906661aac49e808711c2037c0c888f50f4a108425a82b71ec50a3e2ca84052021) (ReplayFast.packedGroup 6 0x28c6f38161178608fc7118039883a471416c857b0df900ae01580a907b6497c08e863d0072200408882770266087c9f28cdd0356145492d809d1c0a1b041f586b283870e543c6801b0f1501862bf8060838304640b340e3a1b2037c5b480e283770b6c0dd857f088506ee0dd811f017206fe34f80188377047c05c91a3013d047e13483951cb628dc179809f001e118c028817d023e0e441e8848512fe12ec76641b387a201ba0d8d2350d3506be1fc830d23aa09c20d0c2430b2a102c18e84a90a9a117a07fc305259a3d348054051835e061c2318269001e03fc1c8847500a2121415d82bd183630742948423121103fe9f181ae80a309a40d782c700a207bc15d800f05e64f8c24282bd07a23a02028c46324520aec12c81af04d218340d9858d0376189c23a8f350f5e1eb43dc87090e261aac18681dd057a0bfc0d89057055e3a2407f81a1236201420ddc2c7035e09a400793e3072106ce00788de83630bfc24541af946e118c134800f0c1a06bc0d88391136612ec87941b1835e188c23182bb04d2003c4eb812f121224143f4890d0f5a241c64691f5122615fc10c41af84d2003c29241a99d4a3aa421c8d38834f251408780dc834b2c2c57e922914c1066604a88e08317043c49241838416327c0d2869881c3007400b80e100f903a60fc89248047008c074859a82fb0bcc001407986060ad403c4043808624920bbccb5195e132c65841659a8e35142658d4a829746d41a584271e7604ec01f414784ba22ba01ec0b50079049609281f4826702d413a838a81ab03543e641298952129403340618b520e54221859100c20d341c64127837e24d208fcf550cc6086208ac40b103d044e2758462821b0be4170830b0b0e1294845837280f7127c25484ab25da047a012c1bb004a02cc03d85448213053c279849f09664bb44db410789720a4a076c4bb081903ae255874d0e3244a206bc0bf0875034e34d8002819b0bdc00140c986061232063c7c50fa642ba062c74f0ea632343e290ae80bb032402e40bd8b66017205cc00f00a502de75282011d5502be324896705f102b62c083d281330c84494404d85ee013417d4053813202ac06c80ad0ca2181c231805311fa02bc7aa88f5016e1f4c3e887690d4a1434874851708fe23ba05bc0991206118c05580af1eaa23d425d805311fa03641ca9123201a0bf447d83cf1ea60b6c0cc8601030502be23180d9015a181c04c89030c46127c05788f508ea12ec85c40af8132240c05580d9072a3e7c173405388c6036405686070132240c31180ab015e3d543c8849f11f6015c5bd88450a3a1f1c2658052815f118c0568099120623d41eb88f2815b240406c80ab08c602b425a88f311de02bc3c888fb0c4a23e42c2821881630d2c1bf40af81b2026448180ad11e6118c47a84bb090a11dc31a82f4815b02ac1ca80ad11fa168c04c890308c63d5447a84bb01b211d447984851e26128447783a5236502b604c890308c602ac7aa88f50976036423a85b3043610dc47c40ab91e2118c04c890301b218cc3e9876923e623ca04cc8f305ae061c4764019803202d4337857f0aaa42049488f2f015a00c2040c9251246236c01989288033468c05a866f0afe020429780191f1619cc840888f117e466c4444081816a19bc2ab85550aa208e40408f2f0061020605a866f0afe420404c87b710b6138200cc6732346420417680b50cde15fc040809905c2006404480838f6e118a00cc2e108c6020c05580191032406440340ad8f6e15cc27040ab821e20b47064099a34602d4337857f0aae15542a880988137055400340998a1e29cc7ba84988107143c53991cb21c20b84008914904862692040c0b50cde1544348406b885a0ca2030c07f0101017e0a589d080b720a4774404982ee27a2021d229120900de05a83b5072d001e0038035a62e02e2003c00700860ce445b8043148200d40b28d6904620a8c6f24035800e046401b8035000e01240e191688093010c5208d6905423822021c0070176498a01bc037006a088c0214037800e00d40e180d70512003c1429164806b00d405d91cd006d010e74188711d6500de01b8e83006a05646c082a1070500de0038035001e0a040ac80370622394a01bc3111b0e0a8c7454035800e00d408c8d68806b03fc0b44027892e00362fc83b4800f001c00980bb02b200340ae850905420a940a38127006a323c0a18d24801b34240a18c6e800f343c63a80e70106004c0a180070176003428480271abe0a8415281471b46049c01ad1630ae9009e0738083000e0564009400d82ba004a003c00701ce020c9f88012800f039c0418013000e23140a18147006e056c6af80270d820034835818a804f039c0418545118900360a182a31b4602b401a808301ce009c36a92c10f1209e40068dd0806f020c0738013018e220c02f81470226001c462806b015a00d40a18027103a003c0ad88c91abe069c04d83a102fe1b0447283a70a163742003c0e70106231400981430a12001c0a382a11abe046c01b80e7010605c400940078106039c05b8013028647340418013024e02b406280c71a023254134827f1b4206cc0fb8007049247ec1264037818a07f2006c8e5088e3e0a001ce07006e016c67680af1cc602b465680b11d92012405580611d9e000c6c280431a8603340868ed30ffa)) (q (ReplayFast.packedGroup 6 0x468c04288de811f00bc2d984630082127c25a876107fd0216032802300820c04231802f097a3f8c3e88f4b0fa61da43ae859d00be4ca400a81d503220ee4165872f00ce14342f5812d096a145c22b8f63068202141a14065804601041808463005e12f47f187d70d52014402f84850afe005402185e309aa019c24f83fb234607ec942808f19f500be020805100be1214011830108c600540c6892b16022bf425d91230fae1aa4017915b09aa019c24f83fb2346038c3fa4051801e017c011804100ca003c00a80ab00a2251a032c06500a202e2042c5f9256d019618082c701b21a14280405f804601041808463058e19e400a89d700be003c055805100c2251c06084a10139017e01182c7008200540428839008219e4011805f002a118c4eb8921093e01940318085025e010433c8921093e00541dd85431631021600a804108c6008c4eb867900be248424f806500f312f42ce83fd0429019603382272116215a02fc9d700460b1c23180410cf2005402f82f100c6019c11380990b76215a031c0b506020b1c33c80631436102454e83b1025a1e340ff83871a520afc35b4063897a16740c883fd0786128410a405f93ae008c020830108c60b1c2bf8679002a003c05582f300a201844a380c1126e1284072859d07fa0e243a0874b036e0f942b885a5079e093c0ee8097068225a411b861b053a017a011c2630046118c020801500c6241c4828915121a2422031c9d70046118c0208015120e140448a859d08ea01e4484404389523dca011c00f016a118c0208015060618bc0218fcf1f521bac2ce84bb0fca29841f7842713ae18ec6948317067e038412f813b0306008c507921080870104181800f08c615fc3ec86ab008612d44eb882f06260ad453b87eb1509010e02084630cf20054032804314960374252908b00c501963f2800e808701043eb86a908c612a47b987d30ed2005452f91f314d10106231804100861f740208043002a0194494810f04c625ea032c04100860c2202fc4fb09fe14ac9a64043a38e010c00a8695082e2644923404380be02140c380150142069c032805120d202e405a8043126a02944918435072212142a44043830e07e4021406583160be202fc4f700be0054055805105f203a44ec80e280bf471c28784f700be0194333830d14e640740aa86bc80cb143c366806500de4fc40c2406f8242046497b881a80bf143c27b80b5002a0bc4913811300be0196344815721c200da02fc2f123aa013c06f80af1d8d0106007806500be1b348d780b1008213dc8e380bf0b1a0bc48d1806f2216092c44681210926080a05fc50f0d9a00540718a73061a4f8c35e91d5151e0d640aa8159203a199c13640b18d9a005409f88a30d2a256a020c05f03e613dc02f80bf01c6061c020814d1e0a2a5409481888083010406a80b081c71abc95d81fa81ab04a454a91c507e6107205fc05f0a1e1b3400780b50b1a0bc4913806f219a2234885839b07320b0c870824b01e60d12058c0b109723c1423889dc8163067c14940a1896a275c12b40858d2a490c159405f80be021425a838f23bd021600a84f7082d017e02f8075a7c61212037c00f016a489c05f842900ea47341cb4065801e005405081ef00de275c9888a890fca07c44e3808507fa40143a286e918da44f409680e71f1207fc058866700ca04fc2bb40659902019406a40b1915e3c92037c0a103de003c05a8015090a199403792271bfe44e47668ca7010a041c560406f801e005417689c70cca12140588a8901c6199c03784850cca02c400782ed014207bc00a9139027e07c404283fd1981038e00a930f1c3e1b3409f809b06a60912058c00f096a256c34f81e505b502860078015014212d44eb91a3090a19944e289bb139e129425c8f128143003c05089ad05e21fe40f840a19512003c00a87e509ce271c55f82f107aa02841dd8543173102861fe9069152d027649b8063043a25fa035c4a9094a0372031ca5900c3089c57c403d902a04544ce8405134d00e625491468057254c0cc8958804b00947154015802a047c3f280b8802b047c0dd80b9016a10f425a8395005600e436c858d05e20f5486685b30b46028400a82b7014a038c21982dd047a01aa01cc1bb087a00e434f803d0cda000a01cc02b007206ec21e857f007a49d410c848507a237fa01ec02b007208640d94039837610f408f80b9016a12d41ca86cd0a1e00f42d9857f0b460284052839f02e24734090829902f2066c05492dd253a13e401c8427016100e605c80b5064d00ae0dd84b5072a00ac01c803d8dda3f9a01cc43d00561a7c90e81bb08c612d401c89d11c4605cc64382d91c0e19b410c4039837612d41ca90d725023f9a015c57f043248742d18395014215fc1cf8061038606ec096884d096a127c1ed802b02aa054c0ab86cd0a1e05c48e692dd07ea110c08581ad090a074c23182671c1608fc2e885cf0bea00e4664803d1d1235d41528e44807b067467e81c706a20dac76c82a11b1500ae0dd8485243a168c1ca857f073e01840e18491109a118c08f80b9087a12d49c78591088606b431e802b023243dc01e8801045a31f416c82348057104424280b500561044054809d045a382c031860e813b121414380a90afe0f6c04e86711bda33742e885cb059a31f470283eb06a1027609681d3093e) (ReplayFast.packedGroup 6 0x1d941c8808108c600cc07780391d6a12e402f81a3126d00e617f803388c6245401980530072015448c806504760d7c48240338722015448c803900ae244c94c819f0066103c1e6822f1a2d015e02a80e71231014e3f08064807324540328039120a43a442087c4807318a44838055123207641c7805309720e44058843504aa00e402a891900ca244c04e81d707dd014e02b839108ea01943258909016212142118c5703b620c415a8751121e014c203832b21b2236202bc38f00ca181c02a891903b210d47978255093e2424834937d122600e60808181007101560328909016218443178057072212ec02a842308e242c40628f61018e244c21f83fb0eba0cac222834101ba00cc2c0838f01720f4c46c9285210a478c3df92b5120d03764848057072212ec31780650c2202c4063875d088a0d048588f6107f6015448989110d1e241a02bc91500ca242430880b100ae241c3d4863300661f4405c86a5210a236202bc05700ca3d5402085810172103c46c8579041a037202bc62f0162242403289130ad6015c48a890720d211e426240b9922a0194311890901620fe483489130ad60f5c05c84c5072211e448340dd921241a4058862300ca197426287bf0a2e32341158633120d018e032922900c502e63118057121101de4aa814f01ba061c03b803109562a1406f80dd20ea02e43df8f45011e416c0d789ca81bf01dc186834716e9037603b84ab16ea135c1a38a84817301dc9b78b32813f181c17f937502e901661758052807b010c13e894a805b14643be8fb1005900ce52c803314a60ad404f8a5d00b200f2019ca59007a03744c58579017202d404f8a5d0c0e18bc18190b300663f4498087c714ae0fbc2a386fb01223d9206ec0b9007a181c04f8a5d01be145c260873d14ae149c1f740b993e20ac404f8a5d007a18bc05c898b1e9e1f143b487e901b902e601e86070172295c01e809f14ba0c0c56240b981720e541e740b9920a292c528809f14ba00f452c84bd1161015e30884bd0946015a04fd3e3007a0a4c52c860714a202e423a80e9013e11040ef82db2206127c80140b9949600f41498a5914a212e40758904808b02e457382a9008903ce93980f2812b02041204067812a019a00ac015036103ce00a8124809b005402640d3802a034a078c015050503be00a83bc81d3005414a40e7802a0782072c015206d038e00a833a81c300540c940d9802a073a06ac015124d033600a884a818700540fa40c1802a277a05fc015107902e600a89628163005447b40af802a232a055c01505c9029600a826a81430054296409d802a0b7a04cc01515a5025e00a8b148123005434d408f802a1a82042c0150d39020600a82f680f700545864079802a25f203bc01516e5019e00a88e880cb005448b4063802a252202fc0151271014600a8978808b00545c74043802a2602020c015096d00f600a8a5a800b114c00240398f1a3e7c40282b6805f005403d8108804f02d40134009812201dc137400580120014128402b802a0bea011c0150199006606786c701dd00560208679004600ac007801907aa005200cc02b001e008c0208679037d005600a8463004600e4015801913ae003c3f2803d082e0104017866701123c3c70e82c91e0e12f428790e1009e27b474e8f1100c6068431f8996807b00f419e880e805f008c020867900431a7c00140198056003c3f28021005600e400c846300820054017858b096a010c530898f097a10142b782430c5e0c52021c595018626bc25e8405042a12944de402f804200ac02080390b2a118c00c8023002a0a4c54784a900860fcc25e8215131d0086015800f008200e42ca84630032008c00a91a3093e12d45478c31004204b401784bd10062982010c02b001e008c00c801508c6468c25a8a8f0526010420b849f05e200e42ca802f097a006c0108afd26e22c1c1968eb8805f0c0c8a3402b807200640118463008219e401780f1008a00aa021c9bf14c100be23180410072008c33c801513ae105c40b802f097a1cfa01cc02308c6010433c801500720b1c08640398086003c00c802300721f945414039804606242318043001e010400a89d70fca299c52b880f0606167401c40438032008c23180410cf2005402184bd12a6275c20b81130e7d010e0118015126900be01180410cf20054093891a8033006401180410cf21a7c23184bb088e0054242818d1e2d006601180410cf21a7c23184bb088e006436c800f090a0f4478b40198046010433c869f002a00bc20b846309763eec3eb86a92126008c01780410cf21a7c23184bb088e02040078019083a127c268402f8046010433c869f0b1612d41c7895b02a204f40be40238046010433c812f005e010433c805100be008c1808463002a010c8d1849f096a018486780791615010e01780410cf2017c011830108c60054021849f096a01848678b0b0322272a021c0410046005402180c101fe239a021c041005e017c24280230602118c00a84a5219e2c2c4e584bd03223b9c7898e250d1a1072017c04100a2008c1808463005e12f47f187d10fae3d2c3548065128e010c03384b5234602144e14065804601041808463005e12f47f187d70d521f447a5805100be01941e8847500860a4c25a91a3238a02169d686ae80cb0104028805f00460b1c032808f0a02))) (q (q (ReplayFast.packedGroup 6 0x3382023c05908c6023c00189d11a42471c0298447008e35ac0348ffb077e020a023c08f0006016423189d1238e05847068041077e011a029c08f0006118c02c89d11c463484714805b1ad6036c11980530cc9016e228807720d201a2001c0fb00050166231805901f601fa02cc08f0f6d014e09689d1077e38a47fd84bb100629ba021c3f100a900fe28782aa806f02f407b401f8112072200ec07900220c3c4524015808200541fd8061002f118c4e890eb236e118c4e880171c0e121404c81370276109c86b90eb01e600b400780fb0162007462f810508da17ec31d8299254a031403e401d884e0e3c0958335015a05fc985875a802f118c4e88485013204ec016800f069e109c1c7845b06ee00fc18f846313a2008c2c790d907a6381c875909501f603f200ac0750122010c36691bf07f600540ab815d02b6030c51b842f0036008c0f1816300a20fc416781a4802b01d400b80430d9a46fc018838f093e0fec51a80230b1e00540a98155003a404c8e680b7003e132c02d401f9dca0a846c9401da566428402882cf14c2063403d8b0f1e2e3b94317867b0f1d005651a80230d9a46fc016800f0062143c0ff801b018610bc0f18163003a02ec0ac91cd00a2005401b80af00ee094c23b9322803b030c016800f071e05bc046811b00a63e2c0f58062802f0e3c379801f003a005c1c64057897212f44b24037806e030a02aca6100f6015c58740458a760ae2021c38f07f646bc021802d0a1e1b343c68157001e054c0379153115d010e1c7850f0d9a0d3c3c6815702a601bc040915308ca163c9f88045035a02bc1e9402d805a1c940168019008600cc02a404380b2047c0218067003200b202cc56b08c6047c02c894b0cba1f143b4846323e625fa02cc02d0ad6118c04291f50fa21a9432e825b010e01640014085823e234203fc08f1c0d014602882d31b1a114477e4039807200f202fc05f115d01d68e380618122023c019c033017e0c3403040738bf2030a01bc5f9006e00f2030c693203a17e4050403380ea02fc030869323aa17ec0c38033205a0e3c039807f25ee22bc01e407f8fda118a039c1090101011697b93f1019900ce05f806101921a4c2fd818700e6124c2fc91d5008a118c03a8041007a00cc080807f012e026c0518179012a04441df8085071a0d643d540a3817e0fda04dc5fb23ee43dc14d4097817e061c06483f7014501ce97b8041007a4fc44578101053208140514061a7be1a248e3404580ea02fc86d81610cb50056022816902de02ec51a838f007a00b405080b503fe17e41da801500c23b7c06c84d880c300f48e6829705320204108821311a2031c1304015946a00f40ff8015006200b40b4816f01760fec0b28061099636f40a191cd1d6202bc0bb4061946a00f40ff802d02d205bc05d80450e3a4734039895d0532063c029401582d2005423d816e802b11940b780151dd23b946e18d8906ba3b7c91183ec808b01146e08ee702d205bc05d8061028a498c6a540618cd200b2022cf89203a018498b939b008a025c04d8293094e0aa204dc4bb097e21e2030c16902de026c03040719b92047400840398072006651a8c3100321c6c15e817b024a0b1c0078187019e02ac0ab812101f2032c0488daf19d635e403881310dbe1b8436a86c307563a749698ea508a2029a00cc019019f0574055c18718620af40bd80911bf100660938125015630c415e817b03de061c16380911b5e34e467580cf00e204c437086c30d760eac3e18e9d194237e40ad86cd0a1e0cbc45a814903520062055cc3101561fe2093cc31001d049609281870121049661882bd02f63aaa08fc1870059020e1198041233a020a059c0b3190d020e0488082823b202c03c4119811e0c1c011411591a2008a028c3410df24704169403380660142004c00900a103f607e8050809b0134028410182020142056c0ad00a100862d9802082270c940284111851a0142027c5b3009d043e5088050821b04e4028410b8b660b12084c27100a101762d9805c820f16cc0e240ff8b662642078c73300a103be2d9898481db16cc53940eb8fb60142074c3f900a1039e1ec805081bf0f3c02840dda06a0142064cf3f00a1023e2d9808e818f170c02840c58b4a014205fc5a100a102e62c180508163160402840a58b66107a04fc24f00a102762d98536810b1054028407d8ba6014203cc5db00a101ae1b683711e21019603580be80c7063c44c4053892201f2028c06300a20be43038065029a014c1638187031243cc5a9405380c6014c028406580ca0d3c031830a80cb0144031818700a7014c53a406380a21c1c25186110cae1f143b4874280a303c4392800f00a1018651a802c80bf081c14c405789560d1a02ac02b01a500f6007802c807300ac00140338b06171c04a402d805a018c03c402d88c600f402a803312fe00b402b803907f21fdc030403d807200b40d78056805b039c2b58039006600f40168301055a26542538060805b24a4052810f22320e5426e87c512da1da401689750f220e44160897e807b00f41c7856b1e5e127c4ca87dc807b00cc01c85b3010a002c1c8803d01da0324774403da2da211c1c785b3010a000c2b582fd0452004401e83d70caa250c224892a80af00cc029c05305f1015609780328073020401c80d280a70ad404f4039861a) (ReplayFast.packedGroup 5 0x2e40038015073e001400682730015005600080c4802300040628001000e039a006c0090002027a004c009010200ac12e8fdc8013000401980d2800f158c00080df000e079c04040078012001c001800f115e17ec2ae869301a500260038003001a00241d1928502d50026006855d000202040f6801101260f24026809100110046001818701221f32003c0010066000c0488039000e00347038147004500362b1800101bd001e16a81dd0101000e039800f000e000c079833f24ba059c0208031003600040198091002e4abc71180510182199484e8076800f04847c58141001e02d40008033000e002e04880f0800f003424e40038006413c0018f8924ba00d40b34005800200ca001c0010066000c04888be8007000c00081410219000e002800303810016013800e80070194003400180ea000c00080ff000a01747c54005800600140aa800b25ee04f40ab815311a200849f880cd007e0122005c005027a0452002c01908c6000400780b511a2000c07f84990f1a010424e83c725f617e41da855904a6199425d8077004a0112000c00b0032003c468800300464fc40008f8b024207fc02f4001800646bc001801d02ba002c00c88d100464e3c000815b00221b349f88463016e001400f80e3048e15ac8f487c70ed600a428b804f25aa2d2c2858014805300440dc8071009622a40358103022e11440688f1127f218fc46a400591a23c3c6ca8d031e2e298c4598005020e3c0200fc4bb097a0de402a401d91a2004400193f1001600640118463003a007c18780b6803f46c483580bb01e9007600188d108c646bc091401980320464334400b801e000c005801d239602249a5401d88c6002c00c800302ae234409193f10a1e02dc07681bc8017000c00e86cd00150076001815502ae23449228023236203d2005c463000605540a988d10042002c167801588ca0144021400b8006054c9c788d12066465418f930f0732118c9f880b702ae003c040850f21b2027400e804101ca083c1e940038006006408c8a348007023c02c800b000600f402c80ff00820e741df83c5078e381c3e6828b003e0a040148c871c4637e46cf811700da38446ed8369036a0052012c47701aa01da00ac0150002338409a88e2802b042c1108e15002200ec05990490115002e00a8e1c8007002c04791c70152000c0af808f08c62744085846500a2015402b8e288017023c00180250016388a012c463011e000c4e88047026e00f492e8037029611842c8400b80b2118c047800313a2011c96c8493026e016423189d101c200f40b6811921b235ac643803700163dec11983750496029400880ef004a)) (q (ReplayFast.packedGroup 2 0xbc7138005012200040058e070012008c01e80b500064b6408980eb04f606540cb8d2912dd002e0118001021d002600288630122008c00080030392381c06682db000f124c06f4003801200040748003001e001c00080c50012027c05c80d7042e063c02082da8007000c008800b0082004a005c0090002) (ReplayFast.packedGroup 1 0x1684d7000200cc0488003000a00040aa802302ae0372002c0030002001404884630046002400387b680130014048800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27882 : (runProg 6 (evenMask 217) (s27882,get4 s27882 0) p27882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h79 h87 h91 h96 h106 h109 h111 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u23 := (R u87 Z1129 87)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s27882 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4164 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1104,Z5354,Z1104,Z1104⟩,⟨Z2034,(R Z6410 u30 30),Z2034,Z2034⟩,⟨(R u121 Z2944 121),(R (R Z7449 u16 16) u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z225,(R Z4574 u106 106),Z225,Z225⟩,⟨Z1326,Z5554,Z1326,Z1326⟩,⟨Z2264,(R Z6787 u16 16),Z2264,Z2264⟩,⟨(R Z3234 u64 64),(R Z7692 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4797 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1557 32),(R (R Z5714 u106 106) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2623,(R Z7033 u64 64),Z2623,Z2623⟩,⟨Z3545,(R (R Z7831 u64 64) u111 111),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),(R Z4903 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),(R (R Z5844 u112 112) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2782 117),(R Z7253 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4276 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1158 87),(R Z5380 u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2083,Z6518,Z2083,Z2083⟩,⟨Z2999,(R (R Z7480 u16 16) u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z316 79),(R Z4658 u112 112),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u27 Z1347 27),Z5577,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2359,(R Z6838 u64 64),Z2359,Z2359⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7724 u111 111),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4842 u78 78) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),(R Z5747 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,(R (R Z7081 u16 16) u64 64),Z2680,Z2680⟩,Z3595⟩,⟨⟨Z917,Z5129,Z917,Z917⟩,⟨Z1935,Z5865,Z1935,Z1935⟩,⟨(R u117 Z2834 117),Z7316,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4398,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1196 32),(R Z5412 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2159,Z6610,Z2159,Z2159⟩,⟨(R Z3073 u64 64),(R Z7577 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4696,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5662,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6869,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3385,(R (R Z7751 u30 30) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4862 u78 78) u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1765,(R (R Z5772 u106 106) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R (R Z7134 u30 30) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3675⟩,⟨⟨(R u68 Z1002 68),(R Z5151 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z6114,Z1962,Z1962⟩,⟨(R Z2885 u64 64),(R Z7367 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4503 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),Z5533,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z6710 u64 64),Z2235,Z2235⟩,⟨Z3197,(R Z7648 u30 30),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z430 65),(R Z4759 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u125 125),(R Z5689 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6945 u16 16) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3446,(R Z7788 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4887 u78 78) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1825 4),(R Z5800 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R Z7189 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3729⟩,⟨⟨(R u117 Z1058 117),Z5182,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1986,(R (R Z6310 u16 16) u30 30),Z1986,Z1986⟩,⟨(R u57 Z2918 57),(R Z7414 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4174,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,Z5361,Z1114,Z1114⟩,⟨Z2042,Z6450,Z2042,Z2042⟩,⟨(R u57 Z2948 57),(R Z7457 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z250,(R Z4582 u106 106),Z250,Z250⟩,⟨Z1330,Z5558,Z1330,Z1330⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6795,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3244,Z7700,Z3244,Z3244⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4816 u78 78) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u87 Z1594 87),Z5721,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2645,Z7049,Z2645,Z2645⟩,⟨Z3564,(R Z7837 u111 111),Z3564,Z3564⟩⟩,⟨⟨Z885,Z5087,Z885,Z885⟩,⟨(R u53 Z1874 53),(R Z5849 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),(R Z7264 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4290,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1164 87),Z5386,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u121 Z2123 121),(R Z6530 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R (R Z4664 u112 112) u124 124),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u27 Z1364 27),(R Z5581 u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2363,(R Z6844 u30 30),Z2363,Z2363⟩,⟨Z3337,(R Z7729 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z590 68),(R Z4848 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1706,(R Z5751 u124 124),Z1706,Z1706⟩,⟨Z2698,Z7114,Z2698,Z2698⟩,Z3615⟩,⟨⟨Z970,(R Z5135 u124 124),Z970,Z970⟩,⟨Z1945,(R Z5869 u124 124),Z1945,Z1945⟩,⟨(R u117 Z2844 117),(R Z7343 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4408,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1205 u23 23),Z5417,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2190,Z6634,Z2190,Z2190⟩,⟨(R Z3078 u64 64),(R Z7587 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4712 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1464,(R Z5667 u106 106),Z1464,Z1464⟩,⟨Z2456,(R Z6877 u64 64),Z2456,Z2456⟩,⟨Z3413,(R (R Z7758 u30 30) u64 64),Z3413,Z3413⟩⟩,⟨⟨Z670,(R (R Z4866 u78 78) u106 106),Z670,Z670⟩,⟨Z1799,(R Z5778 u106 106),Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z7141,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3683⟩,⟨⟨(R u68 Z1010 68),Z5159,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,Z6162,Z1966,Z1966⟩,⟨Z2900,(R Z7387 u64 64),Z2900,Z2900⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4514 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1288,(R Z5539 u124 124),Z1288,Z1288⟩,⟨Z2239,Z6737,Z2239,Z2239⟩,⟨Z3201,(R Z7666 u64 64),Z3201,Z3201⟩⟩,⟨⟨Z453,(R Z4766 u78 78),Z453,Z453⟩,⟨(R Z1499 u125 125),Z5697,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2576,(R Z6982 u30 30),Z2576,Z2576⟩,⟨Z3458,(R (R Z7795 u64 64) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4891 u78 78) u124 124),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u4 Z1833 4),Z5807,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),(R Z7198 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3756⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z5189,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2004,(R Z6342 u16 16),Z2004,Z2004⟩,⟨(R u57 Z2927 57),(R (R Z7424 u16 16) u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4183,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,Z5369,Z1119,Z1119⟩,⟨Z2062,(R Z6494 u30 30),Z2062,Z2062⟩,⟨(R u57 Z2952 57),(R (R Z7467 u16 16) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4595 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1334,(R (R Z5569 u112 112) u124 124),Z1334,Z1334⟩,⟨(R u109 Z2328 109),(R Z6819 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7708,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4821 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5732 u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2660,(R Z7065 u111 111),Z2660,Z2660⟩,⟨Z3570,(R Z7842 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z897,(R Z5108 u112 112),Z897,Z897⟩,⟨(R u117 Z1907 117),Z5853,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,Z7285,Z2806,Z2806⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4306,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1172 87),(R Z5397 u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2138,(R Z6550 u30 30),Z2138,Z2138⟩,⟨(R u57 Z3013 57),(R Z7512 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4671 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u27 Z1398 27),(R Z5585 u124 124),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z6851,Z2367,Z2367⟩,⟨Z3352,(R Z7736 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R Z620 u15 15),(R Z4853 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1736,(R Z5757 u106 106),Z1736,Z1736⟩,⟨Z2715,Z7120,Z2715,Z2715⟩,Z3620⟩,⟨⟨(R u4 Z980 4),(R Z5141 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1949,(R Z5970 u16 16),Z1949,Z1949⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7356 u30 30),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4418,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1224,(R Z5525 u112 112),Z1224,Z1224⟩,⟨Z2196,(R Z6671 u64 64),Z2196,Z2196⟩,⟨Z3158,(R (R Z7596 u30 30) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z398 1),(R Z4722 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),(R Z5671 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6897,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3422,(R (R Z7765 u30 30) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4871 u78 78),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1808,(R Z5784 u106 106),Z1808,Z1808⟩,⟨(R u117 Z2737 117),Z7154,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3708⟩,⟨⟨(R u68 Z1016 68),(R Z5172 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1972,Z6206,Z1972,Z1972⟩,⟨Z2905,Z7393,Z2905,Z2905⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4542 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1311 u30 30),(R (R Z5544 u106 106) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2243,(R Z6764 u16 16),Z2243,Z2243⟩,⟨(R Z3206 u125 125),(R Z7675 u111 111),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z464,(R Z4788 u78 78),Z464,Z464⟩,⟨Z1544,Z5701,Z1544,Z1544⟩,⟨Z2598,(R Z7015 u64 64),Z2598,Z2598⟩,⟨Z3505,(R Z7814 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4895 u78 78) u124 124),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1838 4),Z5813,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R Z7237 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3760⟩,⟨⟨Z1077,Z5328,Z1077,Z1077⟩,⟨(R Z2025 u111 111),(R Z6362 u30 30),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2932 121),(R Z7438 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,(R Z5373 u106 106),Z1126,Z1126⟩,⟨(R Z2078 u112 112),Z6510,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2956 57),(R Z7475 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4611 u124 124),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1338,Z5573,Z1338,Z1338⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6829 u30 30),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7720 u111 111),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4825 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5740 u124 124),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2667,(R Z7074 u16 16),Z2667,Z2667⟩,⟨Z3589,(R Z7848 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z911,Z5113,Z911,Z911⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5861 u124 124),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2817 53),(R Z7296 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4382 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1179 87),(R Z5402 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2149,(R (R Z6566 u30 30) u64 64),Z2149,Z2149⟩,⟨(R u121 Z3037 121),(R (R Z7530 u30 30) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4686,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1406 32),(R Z5656 u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2406,Z6858,Z2406,Z2406⟩,⟨Z3373,(R Z7742 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z639 79),(R Z4857 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1761,(R (R Z5768 u106 106) u112 112),Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z7127 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3647⟩,⟨⟨(R u4 Z987 4),(R Z5145 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,Z6058,Z1954,Z1954⟩,⟨(R Z2881 u64 64),(R (R Z7361 u30 30) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4490,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),(R Z5529 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,(R Z6678 u111 111),Z2217,Z2217⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7631 u64 64) u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4754 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1479,Z5678,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6928,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,Z7771,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z736 79),(R Z4875 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1816,(R Z5788 u106 106),Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R Z7166 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3715⟩,⟨⟨(R u53 Z1043 53),(R Z5177 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1976,Z6242,Z1976,Z1976⟩,⟨Z2909,(R Z7399 u16 16),Z2909,Z2909⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4562 u106 106) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1317,(R Z5549 u106 106),Z1317,Z1317⟩,⟨Z2255,(R Z6781 u16 16),Z2255,Z2255⟩,⟨Z3211,(R (R Z7686 u64 64) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R Z490 u106 106),(R Z4793 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1551 u78 78),(R Z5706 u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2607,(R Z7026 u64 64),Z2607,Z2607⟩,⟨Z3530,(R Z7822 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),(R Z4899 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R (R Z5840 u112 112) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R Z7247 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3775⟩,⟨⟨(R Z1098 u30 30),Z5336,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2029 u111 111),Z6386,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2937 121),(R (R Z7443 u16 16) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4166,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1105,(R Z5356 u112 112),Z1105,Z1105⟩,⟨Z2035,Z6418,Z2035,Z2035⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R (R Z7450 u16 16) u30 30) u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z228,(R (R Z4578 u106 106) u124 124),Z228,Z228⟩,⟨Z1327,Z5555,Z1327,Z1327⟩,⟨Z2267,(R Z6789 u16 16),Z2267,Z2267⟩,⟨(R Z3235 u64 64),(R Z7693 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z523,(R Z4798 u78 78),Z523,Z523⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5715 u106 106),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2634,(R (R Z7035 u64 64) u111 111),Z2634,Z2634⟩,⟨Z3547,Z7833,Z3547,Z3547⟩⟩,⟨⟨Z859,Z5079,Z859,Z859⟩,⟨(R u68 Z1863 68),(R Z5846 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2783 117),(R (R Z7254 u30 30) u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4280,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1161 87),(R Z5381 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u57 Z2086 57),Z6519,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3000 57),(R (R Z7482 u16 16) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4660 u112 112),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u27 Z1349 27),(R Z5578 u124 124),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2360,(R Z6839 u30 30),Z2360,Z2360⟩,⟨Z3323,Z7725,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z586 68),(R Z4845 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1694 65),Z5748,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2681,Z7084,Z2681,Z2681⟩,Z3596⟩,⟨⟨(R Z940 u23 23),(R Z5131 u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1937,(R Z5866 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2835 117),Z7328,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4402,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1197 32),Z5414,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2161,Z6614,Z2161,Z2161⟩,⟨(R Z3074 u64 64),(R Z7578 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4709 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5663 u106 106),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2424 u15 15) u45 45),Z6870,(R (R Z2424 u15 15) u45 45),(R (R Z2424 u15 15) u45 45)⟩,⟨Z3386,(R (R Z7753 u30 30) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R Z4863 u78 78) u106 106),Z657,Z657⟩,⟨Z1782,(R (R Z5773 u106 106) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2726 53),(R (R Z7136 u30 30) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3677⟩,⟨⟨(R u68 Z1004 68),(R (R Z5154 u106 106) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z6126,Z1963,Z1963⟩,⟨Z2893,(R Z7369 u64 64),Z2893,Z2893⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4506,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1279 121),(R Z5535 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u111 111),(R Z6716 u16 16),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3198,(R (R Z7651 u30 30) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4761 u78 78) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u125 125),(R (R Z5690 u112 112) u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3451,Z7789,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4888 u78 78) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1827 4),(R Z5801 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),(R Z7191 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3732⟩,⟨⟨(R u117 Z1059 117),Z5183,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1995,(R Z6318 u16 16),Z1995,Z1995⟩,⟨(R u57 Z2920 57),(R Z7418 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4178 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,Z5362,Z1115,Z1115⟩,⟨Z2044,Z6486,Z2044,Z2044⟩,⟨(R u57 Z2949 57),(R (R Z7458 u16 16) u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z251,(R Z4583 u106 106),Z251,Z251⟩,⟨Z1331,(R Z5566 u112 112),Z1331,Z1331⟩,⟨(R (R Z2292 u106 106) u124 124),Z6798,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3258 u111 111) u125 125),Z7701,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z546,(R Z4817 u78 78),Z546,Z546⟩,⟨(R u79 Z1595 79),(R Z5722 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2649,(R Z7053 u16 16),Z2649,Z2649⟩,⟨Z3566,(R Z7839 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z887,Z5103,Z887,Z887⟩,⟨(R u117 Z1900 117),(R (R Z5850 u112 112) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z7267,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4298,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1165 87),(R Z5387 u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u121 Z2125 121),(R Z6531 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),(R (R Z7488 u16 16) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z334,(R Z4666 u112 112),Z334,Z334⟩,⟨(R u27 Z1366 27),Z5582,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2364,(R (R Z6845 u30 30) u111 111),Z2364,Z2364⟩,⟨Z3339,(R (R Z7731 u64 64) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4849 u78 78) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,Z5752,Z1712,Z1712⟩,⟨Z2704,(R Z7117 u64 64),Z2704,Z2704⟩,Z3616⟩,⟨⟨(R u4 Z973 4),Z5136,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1946,(R Z5870 u124 124),Z1946,Z1946⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7344,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4410 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1209 87),Z5521,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2193,(R Z6642 u111 111),Z2193,Z2193⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7591 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z387,Z4714,Z387,Z387⟩,⟨(R Z1469 u30 30),(R Z5668 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2459,(R Z6878 u111 111),Z2459,Z2459⟩,⟨Z3415,(R Z7759 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4867 u78 78) u106 106),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1802,(R Z5779 u106 106),Z1802,Z1802⟩,⟨(R u53 Z2734 53),(R Z7142 u111 111),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3684⟩,⟨⟨(R u68 Z1012 68),(R Z5162 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,(R Z6166 u64 64),Z1968,Z1968⟩,⟨Z2902,Z7388,Z2902,Z2902⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4520,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1296,Z5540,Z1296,Z1296⟩,⟨(R Z2240 u111 111),(R Z6745 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3203,(R Z7672 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z459,(R Z4767 u78 78),Z459,Z459⟩,⟨Z1531,Z5698,Z1531,Z1531⟩,⟨Z2581,(R Z6991 u64 64),Z2581,Z2581⟩,⟨Z3489,(R Z7796 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4892 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u4 Z1834 4),Z5810,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R (R Z7201 u16 16) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3757⟩,⟨⟨(R u117 Z1067 117),(R Z5190 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2009,(R (R Z6346 u16 16) u64 64),Z2009,Z2009⟩,⟨(R u57 Z2928 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4186,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1120,(R Z5370 u124 124),Z1120,Z1120⟩,⟨Z2066,Z6498,Z2066,Z2066⟩,⟨(R u57 Z2953 57),(R Z7470 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4604,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1335,(R Z5570 u112 112),Z1335,Z1335⟩,⟨(R u109 Z2330 109),Z6821,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7711 u64 64),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4822 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z5735 u112 112) u124 124),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2661,(R Z7071 u16 16),Z2661,Z2661⟩,⟨Z3572,(R Z7843 u111 111),Z3572,Z3572⟩⟩,⟨⟨Z899,Z5109,Z899,Z899⟩,⟨(R u117 Z1909 117),Z5856,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2807 53),(R Z7286 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4310,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1176 87),(R Z5399 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2140,(R Z6551 u30 30),Z2140,Z2140⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7514,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4678,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5586,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2368,Z6852,Z2368,Z2368⟩,⟨Z3353,(R Z7737 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4854 u78 78),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1744,(R (R Z5758 u106 106) u124 124),Z1744,Z1744⟩,⟨(R Z2716 u124 124),Z7123,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3637⟩,⟨⟨(R u4 Z982 4),Z5142,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1950,Z5986,Z1950,Z1950⟩,⟨Z2859,(R Z7357 u30 30),Z2859,Z2859⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4420,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1234 u96 96),Z5526,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2198,Z6673,Z2198,Z2198⟩,⟨(R Z3179 u64 64),Z7601,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4724 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1473,(R Z5673 u112 112),Z1473,Z1473⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6900 u64 64),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3424,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z732 79),(R Z4872 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1813,(R Z5785 u106 106),Z1813,Z1813⟩,⟨(R u117 Z2738 117),Z7159,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3710⟩,⟨⟨Z1023,(R Z5174 u112 112),Z1023,Z1023⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨Z2906,(R (R Z7396 u64 64) u111 111),Z2906,Z2906⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4553 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1313 u30 30),(R Z5546 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2245,Z6768,Z2245,Z2245⟩,⟨(R Z3207 u125 125),(R Z7677 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z469,(R (R Z4789 u78 78) u106 106),Z469,Z469⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5702 u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2600,Z7018,Z2600,Z2600⟩,⟨Z3506,(R (R Z7816 u64 64) u111 111),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R Z4896 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R Z5814 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R Z7238 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3761⟩,⟨⟨Z1079,Z5329,Z1079,Z1079⟩,⟨Z2026,Z6370,Z2026,Z2026⟩,⟨(R u121 Z2933 121),(R Z7439 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4270,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R (R Z5375 u106 106) u112 112),Z1127,Z1127⟩,⟨(R Z2080 u112 112),Z6513,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2977 121),(R (R Z7476 u16 16) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4612 u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1339,(R Z5574 u124 124),Z1339,Z1339⟩,⟨(R (R u109 Z2346 109) u125 125),Z6830,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7721,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4838 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1659,Z5743,Z1659,Z1659⟩,⟨Z2668,(R Z7077 u16 16),Z2668,Z2668⟩,⟨Z3591,(R (R Z7850 u64 64) u111 111),Z3591,Z3591⟩⟩,⟨⟨Z913,Z5114,Z913,Z913⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5862,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2818 53),(R (R Z7297 u16 16) u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4386,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1180 87),Z5407,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2151,Z6594,Z2151,Z2151⟩,⟨(R u121 Z3039 121),Z7541,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4690,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1407 32),Z5657,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2407,Z6859,Z2407,Z2407⟩,⟨Z3376,(R (R Z7745 u30 30) u111 111),Z3376,Z3376⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R Z4858 u78 78),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R Z1762 u106 106),(R (R Z5769 u106 106) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2722 53),(R Z7131 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3651⟩,⟨⟨(R u4 Z989 4),Z5147,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,Z6094,Z1957,Z1957⟩,⟨Z2882,Z7364,Z2882,Z2882⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4498,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5530,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2223,Z6682,Z2223,Z2223⟩,⟨(R Z3183 u30 30),(R Z7633 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4756 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1481,Z5679,Z1481,Z1481⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6934 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,Z7776,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4883 u78 78) u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1817,(R Z5796 u112 112),Z1817,Z1817⟩,⟨(R u117 Z2744 117),(R Z7167 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3716⟩,⟨⟨(R Z1044 u23 23),Z5178,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1977,Z6250,Z1977,Z1977⟩,⟨Z2910,(R (R Z7410 u16 16) u64 64),Z2910,Z2910⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4564 u106 106) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1319,(R Z5550 u106 106),Z1319,Z1319⟩,⟨Z2256,(R Z6782 u16 16),Z2256,Z2256⟩,⟨Z3231,(R Z7688 u30 30),Z3231,Z3231⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4794 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5707,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2608,(R Z7028 u111 111),Z2608,Z2608⟩,⟨Z3531,(R Z7824 u111 111),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R Z4900 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R Z5841 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),(R Z7250 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3776⟩,⟨⟨(R Z1100 u30 30),Z5339,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,Z6394,Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R (R Z7444 u16 16) u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4150 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4168,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1107,Z5359,Z1107,Z1107⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨Z2946,(R (R Z7451 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨Z248,(R (R Z4579 u106 106) u124 124),Z248,Z248⟩,⟨Z1328,(R Z5556 u124 124),Z1328,Z1328⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z6790 u16 16) u111 111),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3237,(R (R Z7694 u30 30) u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z526 79),(R Z4814 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u27 Z1566 27),(R Z5716 u106 106),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2635,(R Z7036 u64 64),Z2635,Z2635⟩,⟨Z3550,(R Z7834 u111 111),Z3550,Z3550⟩⟩,⟨⟨Z864,(R Z5081 u112 112),Z864,Z864⟩,⟨(R u68 Z1864 68),(R (R Z5847 u112 112) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2784 117),(R (R Z7256 u30 30) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4286 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1162 87),(R Z5383 u112 112),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u57 Z2091 57),Z6526,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3001 57),(R (R Z7483 u16 16) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4662 u112 112) u124 124),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u27 Z1358 27),Z5579,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2361,(R Z6842 u30 30),Z2361,Z2361⟩,⟨Z3331,(R Z7726 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4846 u78 78) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1698 65),Z5749,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2692,Z7103,Z2692,Z2692⟩,Z3613⟩,⟨⟨(R u87 Z956 87),Z5132,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1939,(R Z5867 u124 124),Z1939,Z1939⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7339,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4404,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u32 Z1200 32),(R Z5415 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2162,Z6622,Z2162,Z2162⟩,⟨(R Z3075 u64 64),Z7583,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4710 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5665 u106 106) u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2427 u15 15) u45 45),(R Z6873 u64 64),(R (R Z2427 u15 15) u45 45),(R (R Z2427 u15 15) u45 45)⟩,⟨Z3390,(R Z7754 u30 30),Z3390,Z3390⟩⟩,⟨⟨Z659,(R (R Z4864 u78 78) u106 106),Z659,Z659⟩,⟨Z1787,(R (R Z5776 u106 106) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z7139,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3679⟩,⟨⟨(R u68 Z1006 68),(R Z5156 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1964,Z6138,Z1964,Z1964⟩,⟨Z2894,Z7379,Z2894,Z2894⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4510,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1280 121),Z5537,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u111 111),Z6727,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3199,(R Z7659 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z436,(R Z4762 u78 78),Z436,Z436⟩,⟨(R Z1497 u125 125),(R Z5691 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2560,(R Z6970 u64 64),Z2560,Z2560⟩,⟨Z3455,(R Z7790 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z748 79),(R Z4889 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1828 4),(R Z5804 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7193 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3753⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z5186,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1998,(R Z6322 u16 16),Z1998,Z1998⟩,⟨(R u57 Z2921 57),(R Z7419 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4181,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1116,Z5364,Z1116,Z1116⟩,⟨Z2052,(R Z6490 u64 64),Z2052,Z2052⟩,⟨(R u57 Z2950 57),(R (R Z7460 u16 16) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z264,(R Z4586 u106 106),Z264,Z264⟩,⟨Z1332,(R Z5567 u112 112),Z1332,Z1332⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6808 u30 30),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3259 u125 125),(R Z7704 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4819 u78 78) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5723,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2658,Z7057,Z2658,Z2658⟩,⟨Z3568,(R Z7840 u111 111),Z3568,Z3568⟩⟩,⟨⟨Z888,Z5104,Z888,Z888⟩,⟨(R u117 Z1903 117),(R (R Z5851 u112 112) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),(R Z7277 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4302 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1166 87),Z5388,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6534 u30 30),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3011 57),Z7499,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4668 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,Z5583,Z1394,Z1394⟩,⟨Z2365,(R (R Z6847 u30 30) u64 64),Z2365,Z2365⟩,⟨Z3341,(R Z7734 u30 30),Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4850 u78 78),Z599,Z599⟩,⟨Z1729,(R (R Z5754 u106 106) u112 112),Z1729,Z1729⟩,⟨(R Z2713 u124 124),(R Z7118 u30 30),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3617⟩,⟨⟨(R u4 Z976 4),Z5137,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1947,Z5871,Z1947,Z1947⟩,⟨(R u117 Z2846 117),Z7349,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4412 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1211 87),(R Z5522 u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2194,(R Z6669 u64 64),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7592 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4718,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),(R (R Z5669 u106 106) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2465,(R Z6880 u64 64),Z2465,Z2465⟩,⟨Z3417,(R (R Z7760 u30 30) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4869 u78 78) u112 112),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1803,(R Z5782 u106 106),Z1803,Z1803⟩,⟨(R u53 Z2735 53),(R Z7144 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3691⟩,⟨⟨(R u68 Z1013 68),Z5163,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1970,Z6170,Z1970,Z1970⟩,⟨Z2903,(R Z7391 u64 64),Z2903,Z2903⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4538,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1302,Z5541,Z1302,Z1302⟩,⟨(R Z2241 u111 111),(R Z6754 u30 30),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3204,Z7673,Z3204,Z3204⟩⟩,⟨⟨Z461,(R Z4785 u78 78),Z461,Z461⟩,⟨Z1533,(R Z5699 u124 124),Z1533,Z1533⟩,⟨Z2582,(R (R Z7000 u30 30) u64 64),Z2582,Z2582⟩,⟨Z3491,(R Z7807 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4893 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u4 Z1836 4),(R Z5811 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),Z7223,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3758⟩,⟨⟨(R u117 Z1069 117),(R Z5191 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,Z6350,Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R (R Z7434 u16 16) u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4040 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,Z5371,Z1124,Z1124⟩,⟨Z2068,Z6502,Z2068,Z2068⟩,⟨(R u57 Z2954 57),(R (R Z7473 u16 16) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4606,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1336,(R Z5571 u112 112),Z1336,Z1336⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6825,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3292,Z7718,Z3292,Z3292⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4823 u78 78) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5736 u112 112),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2665,(R (R Z7072 u16 16) u30 30),Z2665,Z2665⟩,⟨Z3574,(R Z7845 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z901,Z5110,Z901,Z901⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5859,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2808 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4312,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1177 87),(R (R Z5400 u112 112) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2145,(R Z6562 u30 30),Z2145,Z2145⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7518,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4682 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z5653 u106 106),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u109 Z2382 109),(R Z6853 u111 111),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3355,(R (R Z7738 u30 30) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z637 79),(R Z4855 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1750,(R Z5759 u106 106),Z1750,Z1750⟩,⟨(R Z2717 u124 124),Z7124,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3644⟩,⟨⟨(R u4 Z984 4),Z5143,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1951,Z6022,Z1951,Z1951⟩,⟨Z2878,(R Z7358 u30 30),Z2878,Z2878⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4486 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,Z5527,Z1235,Z1235⟩,⟨Z2207,Z6674,Z2207,Z2207⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7604 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4725 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,Z5676,Z1475,Z1475⟩,⟨(R (R Z2479 u16 16) u64 64),Z6904,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3425,(R (R Z7768 u30 30) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4873 u78 78) u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1814,(R (R Z5786 u106 106) u124 124),Z1814,Z1814⟩,⟨(R u117 Z2740 117),(R Z7162 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3712⟩,⟨⟨(R u53 Z1032 53),(R (R Z5175 u112 112) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1974,(R Z6222 u111 111),Z1974,Z1974⟩,⟨Z2907,(R Z7397 u64 64),Z2907,Z2907⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4555 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1315,(R Z5547 u106 106),Z1315,Z1315⟩,⟨Z2248,Z6775,Z2248,Z2248⟩,⟨(R Z3208 u125 125),(R Z7681 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4790 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5704,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2602,(R Z7021 u64 64),Z2602,Z2602⟩,⟨Z3521,Z7819,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R Z4897 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1851 68),(R Z5815 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),Z7243,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3762⟩,⟨⟨Z1082,Z5331,Z1082,Z1082⟩,⟨(R Z2027 u111 111),Z6374,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2934 121),(R Z7440 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4274 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1156 87),(R Z5378 u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2081 u112 112),Z6515,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2979 121),(R (R Z7478 u16 16) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4651 u112 112),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1340,Z5575,Z1340,Z1340⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6831,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7722 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4839 u78 78) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),(R Z5744 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,(R Z7078 u16 16),Z2671,Z2671⟩,⟨Z3593,(R (R Z7852 u64 64) u111 111),Z3593,Z3593⟩⟩,⟨⟨Z914,Z5127,Z914,Z914⟩,⟨Z1924,(R Z5863 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2820 53),(R Z7303 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4394 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1181 87),Z5408,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2154,(R Z6598 u64 64),Z2154,Z2154⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7560 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z4691,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5660 u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2409,(R Z6862 u64 64),Z2409,Z2409⟩,⟨Z3382,(R (R Z7747 u30 30) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R (R Z4859 u78 78) u106 106),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R Z1763 u106 106),(R (R Z5770 u106 106) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2723 53),(R Z7132 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3671⟩,⟨⟨(R u4 Z990 4),(R Z5148 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,(R Z6098 u64 64),Z1959,Z1959⟩,⟨(R Z2883 u64 64),Z7365,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4501 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),Z5531,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R Z6685 u64 64),Z2224,Z2224⟩,⟨(R (R Z3184 u30 30) u64 64),Z7635,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4757 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,(R Z5687 u112 112),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6936 u16 16) u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3441,Z7782,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4885 u78 78) u112 112),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1818,(R Z5798 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3719⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5180 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1982,(R Z6294 u16 16),Z1982,Z1982⟩,⟨Z2911,(R Z7411 u16 16),Z2911,Z2911⟩,(R Z3963 u124 124)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4566 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1320,(R Z5552 u112 112),Z1320,Z1320⟩,⟨Z2258,(R (R Z6783 u16 16) u30 30),Z2258,Z2258⟩,⟨(R Z3232 u64 64),(R Z7689 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4795 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1553,(R Z5708 u106 106),Z1553,Z1553⟩,⟨Z2609,(R Z7030 u64 64),Z2609,Z2609⟩,⟨Z3533,(R Z7826 u64 64),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4901 u78 78) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R Z5842 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),(R Z7251 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3778⟩,⟨⟨(R Z1101 u30 30),Z5352,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2032,(R Z6398 u64 64),Z2032,Z2032⟩,⟨(R u121 Z2942 121),(R (R Z7447 u16 16) u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4170,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1113,(R Z5360 u124 124),Z1113,Z1113⟩,⟨Z2039,(R Z6446 u64 64),Z2039,Z2039⟩,⟨(R u57 Z2947 57),(R (R (R Z7452 u16 16) u30 30) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z249,(R (R Z4580 u106 106) u124 124),Z249,Z249⟩,⟨Z1329,Z5557,Z1329,Z1329⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z6792 u16 16) u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3242,(R (R Z7696 u30 30) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u79 Z532 79),(R Z4815 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5719,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2639,(R Z7038 u16 16),Z2639,Z2639⟩,⟨Z3563,(R Z7836 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z882,Z5082,Z882,Z882⟩,⟨Z1871,(R Z5848 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2785 117),Z7261,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4288 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1163 87),Z5384,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6529 u64 64),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3002 57),(R (R Z7485 u16 16) u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u87 Z323 87),(R (R Z4663 u112 112) u124 124),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u27 Z1363 27),Z5580,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2362,(R Z6843 u30 30),Z2362,Z2362⟩,⟨Z3333,(R Z7727 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z589 68),(R Z4847 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),(R Z5750 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2693,Z7107,Z2693,Z2693⟩,Z3614⟩,⟨⟨(R Z967 u91 91),Z5134,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1942,Z5868,Z1942,Z1942⟩,⟨(R u117 Z2843 117),(R Z7342 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4406,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u32 Z1202 32),(R Z5416 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2189,(R Z6626 u64 64),Z2189,Z2189⟩,⟨(R Z3077 u64 64),Z7584,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4711 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1447,(R Z5666 u106 106),Z1447,Z1447⟩,⟨Z2455,Z6874,Z2455,Z2455⟩,⟨Z3412,(R Z7757 u30 30),Z3412,Z3412⟩⟩,⟨⟨Z661,(R (R (R Z4865 u78 78) u106 106) u124 124),Z661,Z661⟩,⟨Z1790,(R Z5777 u106 106),Z1790,Z1790⟩,⟨(R u53 Z2729 53),Z7140,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3680⟩,⟨⟨(R u68 Z1008 68),(R Z5158 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,Z6150,Z1965,Z1965⟩,⟨Z2899,Z7384,Z2899,Z2899⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4512,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1282 u91 91),Z5538,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2238 u111 111),(R Z6733 u16 16),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3200,Z7662,Z3200,Z3200⟩⟩,⟨⟨Z440,(R (R Z4765 u78 78) u124 124),Z440,Z440⟩,⟨(R Z1498 u125 125),(R Z5692 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2575,(R Z6981 u64 64),Z2575,Z2575⟩,⟨Z3456,(R Z7791 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4890 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u4 Z1831 4),Z5806,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,(R Z7197 u16 16),Z2753,Z2753⟩,Z3754⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R Z5187 u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2001,(R Z6334 u16 16),Z2001,Z2001⟩,⟨(R u57 Z2922 57),(R (R Z7422 u16 16) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4182,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1117,(R Z5366 u112 112),Z1117,Z1117⟩,⟨Z2059,(R Z6493 u30 30),Z2059,Z2059⟩,⟨(R u57 Z2951 57),(R Z7463 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4593 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1333,(R Z5568 u112 112),Z1333,Z1333⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6814,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7707,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4820 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1611 32),Z5724,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2659,Z7064,Z2659,Z2659⟩,⟨Z3569,(R (R Z7841 u64 64) u111 111),Z3569,Z3569⟩⟩,⟨⟨Z895,Z5106,Z895,Z895⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5852 u112 112),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2789 117),(R Z7282 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4303 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1169 87),Z5389,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6549 u30 30),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7511 u64 64),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4669 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5584 u124 124),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2366,Z6850,Z2366,Z2366⟩,⟨Z3351,(R Z7735 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z605,(R (R Z4852 u78 78) u112 112),Z605,Z605⟩,⟨Z1734,(R Z5756 u106 106),Z1734,Z1734⟩,⟨(R Z2714 u124 124),Z7119,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3619⟩,⟨⟨(R u4 Z978 4),Z5139,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1948,(R Z5872 u124 124),Z1948,Z1948⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7352 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4414,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1212 87),Z5523,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2195,(R Z6670 u64 64),Z2195,Z2195⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7594 u30 30) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4720,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u30 30),(R Z5670 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2475 u64 64),(R (R Z6882 u64 64) u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3420,(R (R Z7762 u30 30) u64 64),Z3420,Z3420⟩⟩,⟨⟨(R Z677 u30 30),(R Z4870 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1805,(R (R Z5783 u106 106) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2736 53),(R Z7151 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3707⟩,⟨⟨(R u68 Z1015 68),Z5164,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,(R Z6194 u30 30),Z1971,Z1971⟩,⟨Z2904,(R Z7392 u111 111),Z2904,Z2904⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4540,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1310 u30 30),(R Z5542 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2242,Z6760,Z2242,Z2242⟩,⟨(R Z3205 u125 125),Z7674,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z462,(R Z4787 u78 78),Z462,Z462⟩,⟨Z1535,Z5700,Z1535,Z1535⟩,⟨Z2585,(R Z7008 u64 64),Z2585,Z2585⟩,⟨Z3495,(R Z7811 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4894 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u4 Z1837 4),Z5812,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),(R Z7226 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3759⟩,⟨⟨Z1076,Z5192,Z1076,Z1076⟩,⟨(R Z2024 u111 111),Z6358,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2930 121),(R Z7435 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,Z5372,Z1125,Z1125⟩,⟨(R Z2077 u112 112),Z6506,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2955 57),(R Z7474 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z281,Z4608,Z281,Z281⟩,⟨Z1337,Z5572,Z1337,Z1337⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z6828 u64 64),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7719,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4824 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5737 u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2666,(R Z7073 u16 16),Z2666,Z2666⟩,⟨Z3575,(R (R Z7847 u64 64) u111 111),Z3575,Z3575⟩⟩,⟨⟨Z908,(R Z5112 u124 124),Z908,Z908⟩,⟨(R u117 Z1913 117),(R Z5860 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),(R Z7292 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4378,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1178 87),(R Z5401 u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2147,(R (R Z6565 u30 30) u64 64),Z2147,Z2147⟩,⟨(R u121 Z3036 121),(R Z7521 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4683 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1405 32),Z5654,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6855 u64 64),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3357,(R (R Z7740 u30 30) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R (R Z4856 u78 78) u124 124),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R Z1760 u106 106),(R Z5760 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2718 u124 124),Z7126,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3645⟩,⟨⟨(R u4 Z986 4),Z5144,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1952,(R Z6026 u64 64),Z1952,Z1952⟩,⟨(R Z2880 u64 64),(R (R Z7359 u30 30) u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4488 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5528,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2210,(R Z6677 u111 111),Z2210,Z2210⟩,⟨(R (R Z3181 u30 30) u64 64),Z7625,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4726 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1476,(R Z5677 u124 124),Z1476,Z1476⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6916 u64 64),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3427,Z7770,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z734 79),(R Z4874 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1815,(R (R Z5787 u106 106) u124 124),Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z7163,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3713⟩,⟨⟨(R u53 Z1041 53),(R Z5176 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1975,(R Z6230 u64 64),Z1975,Z1975⟩,⟨Z2908,(R Z7398 u16 16),Z2908,Z2908⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4556 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1316,(R (R Z5548 u106 106) u124 124),Z1316,Z1316⟩,⟨Z2254,(R Z6776 u111 111),Z2254,Z2254⟩,⟨(R Z3209 u125 125),(R Z7684 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4792 u78 78) u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5705 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2606,Z7023,Z2606,Z2606⟩,⟨Z3527,(R Z7820 u111 111),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4898 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),Z5816,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),Z7244,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3763⟩,⟨⟨Z1088,(R Z5333 u112 112),Z1088,Z1088⟩,⟨(R Z2028 u111 111),Z6382,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2936 121),(R (R Z7441 u16 16) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4275 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1157 87),(R (R Z5379 u106 106) u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2082 u112 112),Z6517,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2981 121),(R Z7479 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4652 u112 112),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u27 Z1346 27),Z5576,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2348,Z6835,Z2348,Z2348⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7723,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4840 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z5746,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R (R Z7079 u16 16) u111 111),Z2677,Z2677⟩,Z3594⟩,⟨⟨Z915,(R Z5128 u106 106),Z915,Z915⟩,⟨Z1928,Z5864,Z1928,Z1928⟩,⟨(R u117 Z2833 117),(R (R Z7306 u16 16) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4396 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,Z5411,Z1182,Z1182⟩,⟨Z2157,Z6602,Z2157,Z2157⟩,⟨Z3072,(R Z7563 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z371 68),Z4694,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5661,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2418,Z6865,Z2418,Z2418⟩,⟨Z3384,(R Z7749 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1764 u106 106),(R (R (R Z5771 u106 106) u112 112) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2724 53),(R Z7133 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3674⟩,⟨⟨(R u68 Z999 68),(R (R Z5150 u106 106) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,(R Z6110 u16 16),Z1961,Z1961⟩,⟨(R Z2884 u64 64),Z7366,(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4502 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),(R Z5532 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z6686 u64 64),Z2230,Z2230⟩,⟨Z3196,(R Z7642 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4758 u78 78) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,(R Z5688 u112 112),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6942 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3445,(R Z7786 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1822 4),(R (R Z5799 u112 112) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),Z7184,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3725⟩,⟨⟨(R u117 Z1056 117),Z5181,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,(R Z6298 u16 16),Z1984,Z1984⟩,⟨(R u57 Z2914 57),(R Z7412 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4567 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1325,Z5553,Z1325,Z1325⟩,⟨Z2261,(R Z6784 u16 16),Z2261,Z2261⟩,⟨(R Z3233 u64 64),(R Z7691 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4796 u78 78) u124 124),Z493,Z493⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z5710 u106 106) u112 112),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2611,(R Z7031 u111 111),Z2611,Z2611⟩,⟨Z3534,(R Z7827 u111 111),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4902 u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z5843 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),(R Z7252 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3780⟩,⟨⟨Z1103,(R Z5353 u106 106),Z1103,Z1103⟩,⟨Z2033,Z6406,Z2033,Z2033⟩,⟨(R u121 Z2943 121),(R (R Z7448 u16 16) u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4162 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27882 ok27882)
