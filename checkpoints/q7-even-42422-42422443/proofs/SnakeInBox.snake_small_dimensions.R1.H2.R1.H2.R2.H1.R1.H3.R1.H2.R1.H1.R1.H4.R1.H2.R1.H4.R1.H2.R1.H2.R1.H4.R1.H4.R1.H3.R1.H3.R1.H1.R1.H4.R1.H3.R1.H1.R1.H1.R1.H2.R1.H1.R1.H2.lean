import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30662 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 1008923970718318622) (lf 7046897705) (lf 7046897705)) (node (lf 130306960662733) (lf 1144039658134372452) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023323630321834) (lf 14899331086) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646745) (lf 138547391594526) (lf 1646745) (lf 1646745)) (node (lf 11216124826914660876304) (lf 1135024762163740716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 712787) (lf 1022405086678351898) (lf 712787) (lf 712787)) (node (lf 1728691) (lf 6936696432321592819738) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1026932871938015237) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455803985946) (lf 918833288083767348) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 103972048137830297584074776) (lf 1044959922079203408) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3219847) (lf 8560118002699601379364) (lf 3219847) (lf 3219847))) (node (node (lf 1279055281669750804) (lf 139646433361925) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 98531217785703672605851654) (lf 8486466156383682871372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 103363488743436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359035) (lf 108864805060676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 1144039658134208542) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1022408384273760268) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 7969714097152671875092) (lf 1957999) (lf 1957999))) (node (node (lf 3020038157) (lf 126452763508780) (lf 3020038157) (lf 3020038157)) (node (lf 33538930286629) (lf 138546787581996) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443449541) (lf 124805307678752) (lf 16443449541) (lf 16443449541)) (node (lf 8523817079) (lf 990895282449776666) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777027746147745798) (lf 113258624122958) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107771) (lf 1035926877858742324) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218701) (lf 639588117061419020) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244303) (lf 101166210285606) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 7516553246) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 1144026463994773580) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 990873291411587086) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 118761215164496) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 125353386082309) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 95665565057068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 1022425976594284558) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 8560136008302017871892) (lf 16040714415) (lf 16040714415))) (node (node (lf 927820697673220230) (lf 95666438078510) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424759972) (lf 7600977388355065577518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 15235055652) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466033208) (lf 90170691190816) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893333) (lf 1026943869403299936) (lf 10268893333) (lf 10268893333)) (node (lf 12685090993) (lf 9371864826031473524794) (lf 12685090993) (lf 12685090993)) (node (lf 193520556769312) (lf 6051225687487578062860) (lf 193520556769312) (lf 193520556769312)) (node (lf 3391773) (lf 108863462883376) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 918833285130780702) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 9372081009808703979598) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 720654009865863182) (lf 66528037642313) (lf 66528037642313)) (lf 3178841))) (node (node (node (lf 335889) (lf 113258757996574) (lf 335889) (lf 335889)) (node (lf 97318524510375) (lf 102262098051116) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461298454544) (lf 1022431474555158548) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 6789122477532624715798) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 98965107179572) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 1035923579323858990) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 15235219512) (lf 135804653068439) (lf 135804653068439)) (node (lf 1139548161054572732) (lf 114359947362336) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10403070090) (lf 125352379449351) (lf 10403070090) (lf 10403070090)) (node (lf 8338874188302428700867) (lf 1035930176393625658) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013430876934635680) (lf 6936714439023520940044) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3457325) (lf 882808885621538876) (lf 3457325) (lf 3457325))) (node (node (lf 15503532199) (lf 927853678659469342) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 9371972933313251541088) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 96766553096206) (lf 614443) (lf 614443)) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 15637749927) (lf 1135024762163740702) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 1135033558257041510) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 82473304375316) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812062219) (lf 139646903238686) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 1135030259721961516) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 124804905025562) (lf 1728707) (lf 1728707)) (node (lf 8121131109) (lf 7674566195271317061658) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013756563) (lf 112159112495180) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 927840487338524724) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384921) (lf 124809469689944) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 122056797044772) (lf 3449251) (lf 3449251))) (node (node (lf 18144022454287) (lf 138547391594616) (lf 18144022454287) (lf 18144022454287)) (node (lf 127007486189767) (lf 9371909871923351961676) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 8560262135479863541828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 1144040757645852702) (lf 12550791339) (lf 12550791339)) (node (lf 12322920480632667160590) (lf 1130506869958737932) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584210991) (lf 87970862596116) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174300680324) (lf 139646903238700) (lf 79174300680324) (lf 79174300680324)) (node (lf 64324987297813) (lf 810743597954924590) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832672917) (lf 15235022880) (lf 14832672917) (lf 14832672917)) (node (lf 8523800663) (lf 10335272986) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 1026938371710943318) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107757) (lf 1144013269855240244) (lf 8389107757) (lf 8389107757)) (node (lf 140202833862871) (lf 5682263784414951669772) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178773) (lf 1044956070969933862) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164884619280) (lf 810743593928343582) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436416069) (lf 963883577471844430) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 5682272792713718054926) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 127557308317776) (lf 3457357) (lf 3457357)))) (node (node (node (lf 122887) (lf 95660598870021) (lf 122887) (lf 122887)) (node (lf 34637904994347) (lf 927840484519739436) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 1044959917650018318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 9932619796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 837768495663366196) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 8265069182209072152622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 15235072038) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 101165807632416) (lf 2089211) (lf 2089211))) (node (node (lf 10805780629) (lf 123154362925152) (lf 10805780629) (lf 10805780629)) (node (lf 103366442483872) (lf 927843785336537146) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025212113) (lf 7969687071156861091852) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490079) (lf 14765391920) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044227608580) (lf 98964099989534) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8560262142083443769540) (lf 1026938370838528086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 999887087736193038) (lf 128108541542600) (lf 128108541542600)) (lf 3342681))) (node (node (node (lf 1187975) (lf 123154228576286) (lf 1187975) (lf 1187975)) (node (lf 131403519221903) (lf 963882476215304236) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858316945) (lf 1044959918052671508) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023669) (lf 999887088273063958) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 1008908580038639674) (lf 11879456909) (lf 11879456909)) (node (lf 1405189058262892584) (lf 1135002771931398190) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 9076798002144061571222) (lf 16845865020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210015244697710) (lf 14765260832) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 102264984453258) (lf 1144039658738401380) (lf 102264984453258) (lf 102264984453258)) (node (lf 11953940559313576148996) (lf 102262635364410) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876195) (lf 8560027917512914272268) (lf 1876195) (lf 1876195)) (node (lf 3440943) (lf 107764756545596) (lf 3440943) (lf 3440943))) (node (node (lf 15503581351) (lf 112157702848542) (lf 15503581351) (lf 15503581351)) (node (lf 59928551661581) (lf 123153356292192) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056429) (lf 8560136005003482988558) (lf 2056429) (lf 2056429)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 123152819290142) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 1144052852273938544) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 7674539170375017906196) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624254603) (lf 98964972404780) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 125352379449388) (lf 12148170915) (lf 12148170915)) (node (lf 14832836819) (lf 124809334964250) (lf 14832836819) (lf 14832836819)) (node (lf 7852564533) (lf 8560009910810986151962) (lf 7852564533) (lf 7852564533))) (node (node (lf 3556941843) (lf 1144026463994478599) (lf 3556941843) (lf 3556941843)) (node (lf 9224218816401005428890) (lf 9371909858729212428340) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5570650139) (lf 1859804) (lf 5570650139) (lf 5570650139)) (node (lf 3178761) (lf 1044956070835716132) (lf 3178761) (lf 3178761))) (node (node (lf 34636831121423) (lf 98959536521246) (lf 34636831121423) (lf 34636831121423)) (node (lf 127008023044291) (lf 8486529206778466173004) (lf 127008023044291) (lf 127008023044291)) (node (lf 108202919607636519910162470) (lf 122060555780108) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 837765199679471754) (lf 138546787581982) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131406606508239) (lf 1022435872064864268) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523735119) (lf 7674638249566820237332) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 963865986695086126) (lf 1171471) (lf 1171471)) (node (lf 103915996995749) (lf 7896044228741662457902) (lf 103915996995749) (lf 103915996995749)) (node (lf 990910679371776148) (lf 1022418281489170468) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2089207) (lf 990910675612794906) (lf 2089207) (lf 2089207))) (node (node (lf 3825410071) (lf 117656670568534) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 7600977394952135344186) (lf 16980091061) (lf 16980091061)) (node (lf 123160269340878) (lf 6936642381429482881036) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326229) (lf 8560118009296671146032) (lf 3326229) (lf 3326229))) (node (node (lf 1335331) (lf 963865983540641822) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 9371954909019137376334) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642343) (lf 999881590177972238) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457359) (lf 1818844) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1171591) (lf 98965106622494) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 98963563118636) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434569) (lf 1022401787740766228) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 122060555845652) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957263) (lf 1008905281503756340) (lf 5435957263) (lf 5435957263)) (node (lf 16577405079) (lf 963865985822670894) (lf 16577405079) (lf 16577405079)) (node (lf 135804250415303) (lf 124809335144496) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585663037500) (lf 8560136014899087638560) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14563942553) (lf 1144037459580928096) (lf 14563942553) (lf 14563942553)) (node (lf 12349472928) (lf 963872582355566650) (lf 12349472928) (lf 12349472928)) (node (lf 123710025113761) (lf 6493974566855176880140) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195173) (lf 122058139222072) (lf 3195173) (lf 3195173))) (node (node (lf 8412526037914533249156) (lf 927843783054671902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 647243) (lf 1135024762163953750) (lf 647243) (lf 647243)) (node (lf 128108407095464) (lf 8560027918612425900046) (lf 128108407095464) (lf 128108407095464)) (lf 3473755))) (node (node (node (lf 1187973) (lf 125353386082334) (lf 1187973) (lf 1187973)) (node (lf 1071953480082866318) (lf 1135019264605519916) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 123709085556881) (lf 1022407285433204758) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056439) (lf 103364159832086) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 1135009369605242938) (lf 14027202705) (lf 14027202705)) (node (lf 1515689) (lf 9372080992216517935150) (lf 1515689) (lf 1515689)) (node (lf 1777753) (lf 1859646) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 6789194542823244169252) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812111373) (lf 126452763656294) (lf 1812111373) (lf 1812111373)) (node (lf 13758963909) (lf 1144016568390189114) (lf 13758963909) (lf 13758963909)) (node (lf 1876069) (lf 96766418878476) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 14765490236) (lf 3260721) (lf 3260721))) (node (node (lf 3288670247) (lf 963883575726948382) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 1144037459111116896) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056431) (lf 7674728318260832927758) (lf 2056431) (lf 2056431)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 1035953265466703902) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 1022399588180606988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484325) (lf 6789122476433113088020) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 117656670355500) (lf 11476885643) (lf 11476885643)) (node (lf 1466515) (lf 126451891093548) (lf 1466515) (lf 1466515)) (node (lf 14832787605) (lf 16845586458) (lf 14832787605) (lf 14832787605)) (node (lf 2007269) (lf 96767358402586) (lf 2007269) (lf 2007269))) (node (node (lf 810731505810817156) (lf 1026933973664432206) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124085) (lf 9371954894725486215220) (lf 4094124085) (lf 4094124085)) (node (lf 190221015138330) (lf 2056414) (lf 190221015138330) (lf 190221015138330)) (node (lf 3293449) (lf 6789194543922755797030) (lf 3293449) (lf 3293449))) (node (node (lf 34636696838159) (lf 117653515894814) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466154191170060422) (lf 1035940072535146572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 127552744914956) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260741) (lf 14765572166) (lf 3260741) (lf 3260741)))) (node (node (node (lf 172037) (lf 3473791) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 927837185984806956) (lf 33538393350157) (lf 33538393350157)) (node (lf 131406606491847) (lf 15234859020) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040911055) (lf 101165002326036) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723237347941498886) (lf 1035923580733145134) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447573) (lf 837765195719196718) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854576788) (lf 936838889090973732) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66528306077785) (lf 14765211674) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5972893717) (lf 1135024762768031830) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705567) (lf 8486421110491804434490) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943757518) (lf 8559955859918876213260) (lf 139652943757518) (lf 139652943757518)) (node (lf 3277079) (lf 1044931877553029168) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 95665565057054) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 113257751642190) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 7305604285601620901902) (lf 66528037642341) (lf 66528037642341)) (lf 3342673))) (node (node (node (lf 204807) (lf 112159246352414) (lf 204807) (lf 204807)) (node (lf 91277957880799342247591950) (lf 918836583665713196) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843418129) (lf 1022418280415428628) (lf 62127843418129) (lf 62127843418129)) (node (lf 958515) (lf 5903651740395191353366) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 98964972896308) (lf 3288604689) (lf 3288604689)) (node (lf 135252279705766) (lf 1026916380069101614) (lf 135252279705766) (lf 135252279705766)) (node (lf 122609976631447) (lf 1022425979412856888) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664395965) (lf 107762877497376) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 253979) (lf 125353251962980) (lf 253979) (lf 253979)) (node (lf 13624713411) (lf 1008908579166224442) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 7969714092754625363980) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 1044956072177893432) (lf 3260711) (lf 3260711))) (node (node (lf 56628003282983) (lf 102262098051102) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980291) (lf 9372081014206750490710) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 91268994875406) (lf 909387) (lf 909387)) (lf 3375457))) (node (node (node (lf 1253521) (lf 9060614174) (lf 1253521) (lf 1253521)) (node (lf 26941189365801) (lf 1135020364117164076) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008921229322190992) (lf 124809469149206) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056419) (lf 1044956069896192022) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 963882479369502796) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399019) (lf 7600977391653600460852) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526963769417) (lf 124809469542470) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204511772894) (lf 999895885305741348) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 4093911061) (lf 1144040758115811430) (lf 4093911061) (lf 4093911061)) (node (lf 1630279) (lf 927853681478058060) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 7969840193544191967244) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211577) (lf 14496235582) (lf 3211577) (lf 3211577))) (node (node (lf 3825541157) (lf 113257214492702) (lf 3825541157) (lf 3825541157)) (node (lf 121509793849485) (lf 125352379547748) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859755) (lf 114358739402766) (lf 1859755) (lf 1859755)) (lf 3359083))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 1035945568885194782) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 126451891175526) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 138546786844679) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 1144031961552699436) (lf 11879702697) (lf 11879702697)) (node (lf 680003) (lf 1022418280818081818) (lf 680003) (lf 680003)) (node (lf 9224480056518695862450) (lf 720660606935629850) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 1026932874152804428) (lf 10403111059) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 9371864822732938641460) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900407449987383320) (lf 13959454800) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227907) (lf 846766894060372004) (lf 3227907) (lf 3227907))) (node (node (lf 1279055281669750796) (lf 139646903238768) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 98531217821732469624815622) (lf 963882477960216652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8707908163813707907236) (lf 936825693676224524) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391803) (lf 7969930296323065118788) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 3959775267) (lf 126451354222622) (lf 3959775267) (lf 3959775267)) (node (lf 12322920481182758551622) (lf 1022413881831981068) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584211047) (lf 990879888884105236) (lf 7584211047) (lf 7584211047))) (node (node (lf 5167521805) (lf 8926396460) (lf 5167521805) (lf 5167521805)) (node (lf 33538930286613) (lf 139646433427500) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564237461) (lf 1022431475360464928) (lf 14564237461) (lf 14564237461)) (node (lf 8121147495) (lf 999902481704517658) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044749778950) (lf 1135020364721520718) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094074925) (lf 1035926878395613236) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 7674485122781442850828) (lf 16980353229) (lf 16980353229)) (node (lf 3260687) (lf 103365233573926) (lf 3260687) (lf 3260687))) (node (node (lf 2214846489) (lf 8053424158) (lf 2214846489) (lf 2214846489)) (node (lf 5436416071) (lf 1135019264605880396) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 999880490666328078) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 1044956073788506192) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 126452897726469) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 1135002771930857516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 936826794463068174) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144045712428351662) (lf 103364025614356) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7600842263877932630150) (lf 95666572296238) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424759956) (lf 7896125293534955274286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 1022425978204897318) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543862660726840) (lf 96767761055776) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805780631) (lf 1035951068523839584) (lf 10805780631) (lf 10805780631)) (node (lf 12685090977) (lf 7896134307331279798330) (lf 12685090977) (lf 12685090977)) (node (lf 193520556703776) (lf 6493947545257412608012) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490077) (lf 114361021104176) (lf 3490077) (lf 3490077))) (node (node (lf 55528894341157) (lf 927840484519739422) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 1008923971792142422) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642281) (lf 7674566188674247294990) (lf 66528037642281) (lf 66528037642281)) (lf 3211609))) (node (node (node (lf 598033) (lf 117656670355486) (lf 598033) (lf 598033)) (node (lf 97318524510351) (lf 102262634922028) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461164236816) (lf 1022435872601735188) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 720658407912374294) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 1135006071070359604) (lf 11879456911) (lf 11879456911)) (node (lf 66524279119913) (lf 1035923579860729902) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 16845832248) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548160517701820) (lf 118757993938976) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12483518610) (lf 125353386246244) (lf 12483518610) (lf 12483518610)) (node (lf 1613893) (lf 1035930176930496570) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 738667308863750156) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 120958896029756) (lf 3522861) (lf 3522861))) (node (node (lf 11745419427) (lf 963882476215304222) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921925) (lf 1035951067114553440) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164704931299370) (lf 999900281875922958) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3375461)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 1144031961552699422) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 1144040757646000230) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 5903651739295679725588) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722763) (lf 139647037456414) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 1144037459110920236) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 1022425977399590938) (lf 1728659) (lf 1728659)) (node (lf 8121131061) (lf 7969714100451206758426) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 1135019265209892940) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450858) (lf 9298086853637220974644) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101272265) (lf 1044959922616074328) (lf 15101272265) (lf 15101272265)) (node (lf 3482023) (lf 1044925280483262500) (lf 3482023) (lf 3482023))) (node (node (lf 34636831121435) (lf 138546787581959) (lf 34636831121435) (lf 34636831121435)) (node (lf 127008023060679) (lf 1008918474234003532) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 8560226075896518934540) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 118760409858116) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 8053981214) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 124803965501452) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735143) (lf 8560027921910960783380) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 810743599364210734) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 810743598491795502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443482261) (lf 16845635616) (lf 16443482261) (lf 16443482261)) (node (lf 7986798679) (lf 107762474844186) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 1026938371845161046) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 1135006070466347060) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862863) (lf 5903624713299868942348) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 127554489745446) (lf 3195157) (lf 3195157))) (node (node (lf 15100813465) (lf 837765192095219742) (lf 15100813465) (lf 15100813465)) (node (lf 5973286981) (lf 963883578008715342) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 5903633721598635327502) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359055) (lf 14765719640) (lf 3359055) (lf 3359055)))) (node (node (node (lf 188423) (lf 95666437472286) (lf 188423) (lf 188423)) (node (lf 26941189349391) (lf 963869282075574316) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 15234875406) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 107762072190996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973581) (lf 918833288956182580) (lf 1140973581) (lf 1140973581)) (node (lf 12416606375) (lf 8486430111093989425198) (lf 12416606375) (lf 12416606375)) (node (lf 122610110881991) (lf 1022418282294476848) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 7969840204539308245024) (lf 2056379) (lf 2056379))) (node (node (lf 12416393365) (lf 123154228772960) (lf 12416393365) (lf 12416393365)) (node (lf 12617973936) (lf 927843785873408058) (lf 12617973936) (lf 12617973936)) (node (lf 123710025212065) (lf 990876589812301836) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522847) (lf 14899609648) (lf 3522847) (lf 3522847))) (node (node (lf 125906229436579) (lf 1135006070465789982) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 9371972927815693402198) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 87970459942926) (lf 128108541542568) (lf 128108541542568)) (lf 3359067))) (node (node (node (lf 1253511) (lf 123151745007623) (lf 1253511) (lf 1253511)) (node (lf 96218744414351) (lf 1026932871938015276) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573321) (lf 15234924564) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007267) (lf 87970996813846) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1026922978548154426) (lf 14026940557) (lf 14026940557)) (node (lf 1405189058262794264) (lf 1144009971320356910) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9076770979996205891734) (lf 114355853721662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640382) (lf 14899478560) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214813717) (lf 126452763590758) (lf 2214813717) (lf 2214813717)) (node (lf 13758931139) (lf 1135009369001164858) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 90169349013516) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 108864268189756) (lf 3457327) (lf 3457327))) (node (node (lf 8486285992611741450374) (lf 112158239719454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386436) (lf 1135030259722092640) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941707) (lf 103363622961166) (lf 1941707) (lf 1941707)) (lf 3539301)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 15637815465) (lf 123153356161054) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 1144052852273938552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 990876590349172756) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403045515) (lf 102263507337260) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 1135032458745249836) (lf 12148170899) (lf 12148170899)) (node (lf 14564352197) (lf 124809469181978) (lf 14564352197) (lf 14564352197)) (node (lf 16980549861) (lf 87971265249306) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836929063844724740) (lf 963883578881130574) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126002723126591642) (lf 1008905280094470196) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 23220338762) (lf 2056412) (lf 23220338762) (lf 23220338762)) (node (lf 3211529) (lf 14765293604) (lf 3211529) (lf 3211529))) (node (node (lf 17044242358287) (lf 102258474057758) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023109831) (lf 1026932873280389196) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 1044956069225103372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 114362497499206) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 139646433427486) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609573945487) (lf 124809334849548) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735087) (lf 999895884231999508) (lf 8523735087) (lf 8523735087))) (node (node (lf 43433863667727) (lf 1008901983103090734) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995733) (lf 8264979110216524578862) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098999269854691476) (lf 1022420480512458788) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577781975) (lf 118757591285786) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893719) (lf 117656804786262) (lf 5972893719) (lf 5972893719)) (node (lf 138551150198964) (lf 7896125300132025040954) (lf 138551150198964) (lf 138551150198964)) (node (lf 139653010940118) (lf 7674512144379207122956) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162391) (lf 101166881374256) (lf 3162391) (lf 3162391))) (node (node (lf 3422855203) (lf 1008901980485435422) (lf 3422855203) (lf 3422855203)) (node (lf 7047159881) (lf 1026933972255146062) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243913) (lf 82472901722126) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490127) (lf 15571058792) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1237127) (lf 102263507337246) (lf 1237127) (lf 1237127)) (node (lf 34637770743823) (lf 98964099989548) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192783) (lf 1022405086275698708) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 14765162516) (lf 974965) (lf 974965))) (node (node (lf 2214731789) (lf 1026919680013271092) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 1008901981559586862) (lf 12013854871) (lf 12013854871)) (node (lf 119311441649815) (lf 1044959919931719728) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915598835772) (lf 103364830920736) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 14564139161) (lf 1144037459715145824) (lf 14564139161) (lf 14564139161)) (node (lf 103366442483872) (lf 963872582892437562) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961617) (lf 6936696424625011425292) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227941) (lf 12348538936) (lf 3227941) (lf 3227941))) (node (node (lf 1026919682161262724) (lf 963872580610506782) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 614467) (lf 1144031961552912470) (lf 614467) (lf 614467)) (node (lf 909421) (lf 90169483231246) (lf 909421) (lf 909421)) (lf 3490139))) (node (node (node (lf 1253509) (lf 126452763508766) (lf 1253509) (lf 1253509)) (node (lf 1071953480082833550) (lf 1144026463994478636) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1008921229322191048) (lf 1022418280549646358) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023651) (lf 10066837526) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252850316) (lf 1144016568860000314) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515673) (lf 837768494254080052) (lf 1515673) (lf 1515673)) (node (lf 66526963769431) (lf 2056254) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310388959) (lf 6936768495413189017636) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4093861909) (lf 126451891093511) (lf 4093861909) (lf 4093861909)) (node (lf 15369576645) (lf 9372080998813587701818) (lf 15369576645) (lf 15369576645)) (node (lf 57731139018789) (lf 999900281741705228) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 14899707964) (lf 3309873) (lf 3309873))) (node (node (lf 3825541159) (lf 1008919572671741982) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301387) (lf 1035953266674679908) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958091) (lf 107761669537806) (lf 1958091) (lf 1958091)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 3020251171) (lf 125351842578462) (lf 3020251171) (lf 3020251171)) (node (lf 1695823) (lf 1022401787203895308) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 6936696429023057936404) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624369291) (lf 123154228576300) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 8053981228) (lf 12550824099) (lf 12550824099)) (node (lf 14832836805) (lf 1022418281220735008) (lf 14832836805) (lf 14832836805)) (node (lf 16443547829) (lf 101165404979226) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 1035941172919189582) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 8486529193584326639668) (lf 68723570860085) (lf 68723570860085)) (node (lf 190221015138330) (lf 15571116136) (lf 190221015138330) (lf 190221015138330)) (node (lf 3326217) (lf 8560081975002093977638) (lf 3326217) (lf 3326217))) (node (node (lf 10551681742394114621454) (lf 123151745122334) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 8486466157489772093574) (lf 9371981929517390020684) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288199) (lf 5903624714399380570126) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342661) (lf 14899789894) (lf 3342661) (lf 3342661)))) (node (node (node (lf 303109) (lf 3506559) (lf 303109) (lf 303109)) (node (lf 59927477755949) (lf 963865983540641836) (lf 59927477755949) (lf 59927477755949)) (node (lf 122609439662223) (lf 1022398488803180558) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911023) (lf 846758097967349780) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198713999) (lf 95665028186117) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973625493) (lf 837765196256067630) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1022431475628900388) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 14899429402) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825475609) (lf 1144031962022789206) (lf 3825475609) (lf 3825475609)) (node (lf 69823216607263) (lf 918836586081779770) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843297) (lf 81373255860236) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 11811668016) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 1135002771930857502) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 1135020364117442638) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 990876589946519566) (lf 62129454227529) (lf 62129454227529)) (lf 3359063))) (node (node (node (lf 335879) (lf 113254932398085) (lf 335879) (lf 335879)) (node (lf 91277957943850287122169870) (lf 963872580610506796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 1022420479438716948) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 693636810148102166) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 98964099989509) (lf 5436088337) (lf 5436088337)) (node (lf 135252279705750) (lf 1026916380605972526) (lf 135252279705750) (lf 135252279705750)) (node (lf 118211661586583) (lf 1022431476971077688) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104127525053) (lf 108862389141536) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 483355) (lf 125353386180708) (lf 483355) (lf 483355)) (node (lf 14161584323) (lf 9371954898024021098554) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764496) (lf 999887087601975308) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309863) (lf 14765457464) (lf 3309863) (lf 3309863))) (node (node (lf 10846892702916925472774) (lf 102262634922014) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980235) (lf 8486529217773582450784) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 6789194530728616263694) (lf 909355) (lf 909355)) (lf 3408225))) (node (node (node (lf 1384593) (lf 8926461982) (lf 1384593) (lf 1384593)) (node (lf 62125695688749) (lf 1144027563506122796) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322158224) (lf 1044959918186889238) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056403) (lf 14765178902) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 963882476215304199) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399003) (lf 7896125296833490157620) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769369) (lf 1044959921408114758) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204511707358) (lf 8560081973902582349860) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 4093911053) (lf 138546787516421) (lf 4093911053) (lf 4093911053)) (node (lf 56630151028807) (lf 9298086866831360507980) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705812644005) (lf 990895281510252556) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277113) (lf 1802302) (lf 3277113) (lf 3277113))) (node (node (lf 7046766629) (lf 113257751363614) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301381) (lf 1135032458745348196) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056395) (lf 118756785979406) (lf 2056395) (lf 2056395)) (lf 3391851))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 11879653543) (lf 117655261069342) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 1135033558256975974) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 5903633724897170210836) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 138547525812254) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 123152819290156) (lf 11879702673) (lf 11879702673)) (node (lf 679955) (lf 1022420479841370138) (lf 679955) (lf 679955)) (node (lf 2007157) (lf 7231844337501482516506) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 1035940073407561804) (lf 12013723795) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 8265069185507607035956) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272279) (lf 15235416144) (lf 15101272279) (lf 15101272279)) (node (lf 3326211) (lf 103365099356196) (lf 3326211) (lf 3326211))) (node (node (lf 1279055281267048460) (lf 139646433361927) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 98531217821735768226848774) (lf 963882478497087564) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 120955674804236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 8560226106682844512324) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 3959775243) (lf 126451891093534) (lf 3959775243) (lf 3959775243)) (node (lf 100949364581849158054887438) (lf 1022418279878557708) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523751535) (lf 999887088138846228) (lf 8523751535) (lf 8523751535))) (node (node (lf 5167751181) (lf 8926461996) (lf 5167751181) (lf 5167751181)) (node (lf 31339638464533) (lf 1144052852273938476) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449493) (lf 1022435873407041568) (lf 16443449493) (lf 16443449493)) (node (lf 8121147479) (lf 8560136011600552755226) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 1144027563976278094) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810925) (lf 98964100481076) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553499295948) (lf 990869992742436876) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293455) (lf 11140579366) (lf 3293455) (lf 3293455))) (node (node (lf 2214846481) (lf 138546786959390) (lf 2214846481) (lf 2214846481)) (node (lf 5973286983) (lf 1144026463994839116) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 8559955861018387841038) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 14765654096) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 8925839390) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 1144009971319816236) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 1022431474152505358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856716849) (lf 120956211675156) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 927837190414786694) (lf 1135002772535476270) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 9002839869819446395028) (lf 8265060175009817395246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 1022431475763118118) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496542763149099064) (lf 7969822190140798730272) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416393367) (lf 1035951068658057312) (lf 12416393367) (lf 12416393367)) (node (lf 12685025441) (lf 8265069188806141919290) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401054597152) (lf 6936669403027247153164) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522845) (lf 118759067680816) (lf 3522845) (lf 3522845))) (node (node (lf 88253503491431971867082756) (lf 1008905279020367902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 1008923972329013334) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 7969714093854136991758) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227993))) (node (node (node (lf 79791760605869320014184452) (lf 117656804573214) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 1135009369000722476) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858317001) (lf 124809334915092) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 7969714098252183502870) (lf 679987) (lf 679987))) (node (node (lf 14026940559) (lf 1144013270325116980) (lf 14026940559) (lf 14026940559)) (node (lf 66524279119897) (lf 9371981913024715604014) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571270) (lf 1044959920737026108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9335178535360133824700) (lf 122060555943968) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12483518602) (lf 1135032459349426276) (lf 12483518602) (lf 12483518602)) (node (lf 11953832472922519257092) (lf 9298194943326812946490) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827491) (lf 990882087370522636) (lf 827491) (lf 827491)) (node (lf 3359023) (lf 1044938474622795836) (lf 3359023) (lf 3359023))) (node (node (lf 127005338427555) (lf 1008918473160097822) (lf 127005338427555) (lf 127005338427555)) (node (lf 42336231399437) (lf 1035951067651424352) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 8560117990604973473806) (lf 1958125) (lf 1958125)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3539313) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 1026943867054456862) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 138546787582064) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501029) (lf 6493947549655459119124) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 95666437472300) (lf 10403029131) (lf 10403029131)) (node (lf 1482931) (lf 1035953265466703916) (lf 1482931) (lf 1482931)) (node (lf 14430134467) (lf 1022431474957811738) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 990879889286758426) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 1144026463994478597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126003273486450842) (lf 963869284357554228) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101272217) (lf 15235481688) (lf 15101272217) (lf 15101272217)) (node (lf 3514795) (lf 11006361636) (lf 3514795) (lf 3514795))) (node (node (lf 18144022421519) (lf 139646903238776) (lf 18144022421519) (lf 18144022421519)) (node (lf 118211393151171) (lf 1008918474770874444) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 114358605185036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309887) (lf 14765555780) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 138546787516446) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945543) (lf 1022425976460066828) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927759) (lf 90169885884436) (lf 7449927759) (lf 7449927759))) (node (node (lf 112159649513604) (lf 837765197128482862) (lf 112159649513604) (lf 112159649513604)) (node (lf 93091568025196665124454420) (lf 7527109347266800336942) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443285653) (lf 1022408385884373028) (lf 16443285653) (lf 16443285653)) (node (lf 17114783975) (lf 990900780007997466) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910037) (lf 1035945570965700694) (lf 1677910037) (lf 1677910037)) (node (lf 16980091067) (lf 1144013269855305780) (lf 16980091067) (lf 16980091067)) (node (lf 140202699579599) (lf 6051198665889813790732) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227925) (lf 828759092620623920) (lf 3227925) (lf 3227925))) (node (node (lf 15100813457) (lf 918829986595848222) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 1008919573745631310) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 675618013592076302) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408207) (lf 14899937368) (lf 3408207) (lf 3408207)))) (node (node (node (lf 319495) (lf 95666571690014) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 1008905279020367916) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 16845488142) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 8560226080294565445652) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731791) (lf 927840488210939956) (lf 2214731791) (lf 2214731791)) (node (lf 12416606359) (lf 9371873826633658515502) (lf 12416606359) (lf 12416606359)) (node (lf 135804653084887) (lf 936845486160740400) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072701) (lf 990895282852429856) (lf 2072701) (lf 2072701))) (node (node (lf 14563877013) (lf 123154362990688) (lf 14563877013) (lf 14563877013)) (node (lf 12617973920) (lf 8265105217603160948794) (lf 12617973920) (lf 12617973920)) (node (lf 123710025179345) (lf 8559982881516640485388) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 127555160834096) (lf 3178785) (lf 3178785))) (node (node (lf 810740302977712260) (lf 1144013269854748702) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302231115) (lf 1035945570093285462) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 7674584203072756809742) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391835))) (node (node (node (lf 1384583) (lf 123154362794014) (lf 1384583) (lf 1384583)) (node (lf 792729753094504590) (lf 112157702848556) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085573265) (lf 16845537300) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007251) (lf 96767089967126) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 102263507779642) (lf 11879587985) (lf 11879587985)) (node (lf 11511308765289616048152) (lf 1135002771931463726) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061472918) (lf 127558583386174) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210015244697662) (lf 127554087092256) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 2214813709) (lf 126452897808486) (lf 2214813709) (lf 2214813709)) (node (lf 125907840311491) (lf 1144016568390123578) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 7674638245168773726220) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 114361826410556) (lf 3211569) (lf 3211569))) (node (node (lf 1384489) (lf 1135019264605519902) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 1144037459111051360) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941675) (lf 1044913185855356942) (lf 1941675) (lf 1941675)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 15637881001) (lf 1135030259721961502) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 1022395190134030348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 8559982885914686996500) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 112159112134700) (lf 11476787339) (lf 11476787339)) (node (lf 1532083) (lf 1144039658134208556) (lf 1532083) (lf 1532083)) (node (lf 14564352149) (lf 1044959918455324698) (lf 14564352149) (lf 14564352149)) (node (lf 2072821) (lf 990882088310046746) (lf 2072821) (lf 2072821))) (node (node (lf 12147925139) (lf 1008919575154917454) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 1008905280631341108) (lf 1548349) (lf 1548349)) (node (lf 23220338714) (lf 127558584352872) (lf 23220338714) (lf 23220338714)) (node (lf 3227913) (lf 14899511332) (lf 3227913) (lf 3227913))) (node (node (lf 34636696870935) (lf 112155286667294) (lf 34636696870935) (lf 34636696870935)) (node (lf 7896134315035445444742) (lf 9371972922318135263308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726957799) (lf 14765096972) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195205) (lf 118760544075846) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 33538393350181) (lf 1144052852273938462) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439695047) (lf 124809469067276) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449731119) (lf 96766955749396) (lf 7449731119) (lf 7449731119))) (node (node (lf 81604190059559036492267526) (lf 1026916381478387758) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 99517816152213) (lf 8412553062806469427246) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098997070428668052) (lf 124805576114212) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023655) (lf 122060555894810) (lf 2023655) (lf 2023655))) (node (node (lf 2214797333) (lf 117656670634070) (lf 2214797333) (lf 2214797333)) (node (lf 34638576082975) (lf 8265060181606887161914) (lf 34638576082975) (lf 34638576082975)) (node (lf 139653010940110) (lf 990873291277369356) (lf 139653010940110) (lf 139653010940110)) (node (lf 3211543) (lf 8560136023695180660784) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 1035923578652311582) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 9298185947122674466894) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243881) (lf 5903651735997144842254) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178833) (lf 15571075176) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 102263641554974) (lf 1368199) (lf 1368199)) (node (lf 34637770711055) (lf 1135006070465789996) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434513) (lf 1022407285298987028) (lf 62127843434513) (lf 62127843434513)) (node (lf 958563) (lf 14899380244) (lf 958563) (lf 958563))) (node (node (lf 3288473613) (lf 1026919677798285319) (lf 3288473613) (lf 3288473613)) (node (lf 16577257623) (lf 1008901982096457774) (lf 16577257623) (lf 16577257623)) (node (lf 135804250415255) (lf 15235153968) (lf 135804250415255) (lf 135804250415255)) (node (lf 208915598770236) (lf 972865486348337184) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1269787) (lf 1035953267547095140) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 8486511182484352008250) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 7231844329804901122060) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326245) (lf 114361557975096) (lf 3326245) (lf 3326245))) (node (node (lf 1026919682362613892) (lf 1008908577555300382) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 614411) (lf 1135024762164019286) (lf 614411) (lf 614411)) (node (lf 893003) (lf 7674593210272011567118) (lf 893003) (lf 893003)) (lf 3539291))) (node (node (node (lf 1384581) (lf 126452897726494) (lf 1384581) (lf 1384581)) (node (lf 1071952929991475342) (lf 113257214492716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8265082710607389065360) (lf 1022425977131155478) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023635) (lf 108861718052886) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 927853682350473292) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 837768494790950964) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 15235317828) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555360443678942) (lf 792723698531827748) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4093861901) (lf 126452897874022) (lf 4093861901) (lf 4093861901)) (node (lf 15369609413) (lf 7896134317226884448332) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280644) (lf 101164465455116) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 127555966140476) (lf 3375413) (lf 3375413))) (node (node (lf 7046766631) (lf 1026933971449659422) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 9298194966416557129828) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958059) (lf 108861181181966) (lf 1958059) (lf 1958059)) (lf 3506535)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 125352379449374) (lf 3959791659) (lf 3959791659)) (node (lf 44535523139655) (lf 1022405085738827788) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484301) (lf 7231844334202947633172) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 123154362794028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 138546787516460) (lf 12550824083) (lf 12550824083)) (node (lf 16443482329) (lf 1022420480244023328) (lf 16443482329) (lf 16443482329)) (node (lf 2007221) (lf 846761396502233114) (lf 2007221) (lf 2007221))) (node (node (lf 10256524826167014998022) (lf 113258624057422) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4094124077) (lf 1026919678603984948) (lf 4094124077) (lf 4094124077)) (node (lf 15101305037) (lf 5903597691702104670220) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 96768163708966) (lf 3195149) (lf 3195149))) (node (node (lf 10551816850933027127310) (lf 125351036813342) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8486466157489704943750) (lf 112158240014412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 6493920524759159963662) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162439) (lf 127556637229126) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 3539327) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 1026916379263352876) (lf 33538124849165) (lf 33538124849165)) (node (lf 131406606491791) (lf 1022407284896333838) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718415) (lf 990895282047123476) (lf 17114718415) (lf 17114718415))) (node (node (lf 113811198697611) (lf 95666438012974) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915996881045) (lf 9297996778346138517550) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 1022435873675477028) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543863466164312) (lf 127553684439066) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972959257) (lf 1026943867054456837) (lf 5972959257) (lf 5972959257)) (node (lf 1432179320012783646) (lf 918836586618650682) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332287299617) (lf 5903633720499123699724) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 7674728336952530599984) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 1144009971319816222) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1144027563506401358) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227497) (lf 84671925010446) (lf 62129454227497) (lf 62129454227497)) (lf 3424599))) (node (node (node (lf 598023) (lf 113258623778846) (lf 598023) (lf 598023)) (node (lf 91277957943850287122137102) (lf 1026922976333217836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553310987325458780586000) (lf 124804502372372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 990876590483390486) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 98964972961844) (lf 5436219409) (lf 5436219409)) (node (lf 135252279607446) (lf 9298185929530488422446) (lf 135252279607446) (lf 135252279607446)) (node (lf 135804653068487) (lf 1022435875017654328) (lf 135804653068487) (lf 135804653068487)) (node (lf 1139548161054703836) (lf 990906277968871456) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3959676955) (lf 125352379449349) (lf 3959676955) (lf 3959676955)) (node (lf 13624729795) (lf 1026922977138868282) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 8560009903114404757516) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375405) (lf 14899675192) (lf 3375405) (lf 3375405))) (node (node (lf 10847144907794660253702) (lf 1135009369000722462) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893198019) (lf 1026943867859796064) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 7674638246268285353998) (lf 811083) (lf 811083)) (lf 3473761))) (node (node (node (lf 1646737) (lf 9060679710) (lf 1646737) (lf 1646737)) (node (lf 11215841098488869093392) (lf 1026938369496236076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229187940496) (lf 15234940950) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 14899396630) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1008918475643289676) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 8265060178308352278580) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12691792317210438467608) (lf 15235334214) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1148555360443678942) (lf 96768029491236) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4093812749) (lf 138547391594608) (lf 4093812749) (lf 4093812749)) (node (lf 56630687948871) (lf 9371873843126332932172) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 999902480764993548) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309881) (lf 1818686) (lf 3309881) (lf 3309881))) (node (node (lf 3825606697) (lf 1135020364117164062) (lf 3825606697) (lf 3825606697)) (node (lf 130306155323589) (lf 1144039658134306916) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056363) (lf 1044956069359321102) (lf 2056363) (lf 2056363)) (lf 3457387))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 117655797940254) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629957) (lf 1144040757645934694) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389533805) (lf 6789077440436839301140) (lf 8389533805) (lf 8389533805))) (node (node (lf 1006739467) (lf 139646432690181) (lf 1006739467) (lf 1006739467)) (node (lf 97318457376912) (lf 123153356161068) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761491) (lf 1130506870898262042) (lf 1761491) (lf 1761491)) (node (lf 8389599349) (lf 7305631313796454940698) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 112159112429644) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 927840486801653812) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 16846028880) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 936838887815757860) (lf 3416479) (lf 3416479))) (node (node (lf 18144022454295) (lf 138546787581957) (lf 18144022454295) (lf 18144022454295)) (node (lf 118211393167559) (lf 9298122895628379537484) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074083391570215076) (lf 9395748876) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 114362363281476) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 1135033558256893982) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551566) (lf 1022420478901846028) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211023) (lf 8560009907512451268628) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 138547391594540) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 6862999539014284247086) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443482309) (lf 124809335013408) (lf 16443482309) (lf 16443482309)) (node (lf 8523800679) (lf 103364428267546) (lf 8523800679) (lf 8523800679))) (node (node (lf 14429642899) (lf 1008923973201428566) (lf 14429642899) (lf 14429642899)) (node (lf 8389107765) (lf 1135006070466281524) (lf 8389107765) (lf 8389107765)) (node (lf 123710025162959) (lf 78074720927756) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 114360350015526) (lf 3326223) (lf 3326223))) (node (node (lf 6509830175) (lf 139646432804894) (lf 6509830175) (lf 6509830175)) (node (lf 7047028807) (lf 9372081008709192351820) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 81373390077966) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375437) (lf 14899871824) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 9060057118) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 837768490630152236) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 1022435872199081998) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 122055723302932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927837190347636870) (lf 1144009971790233646) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9002857884217955877012) (lf 9371864819434403758126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110882003) (lf 1044959919260631078) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072827) (lf 8560118000500578123808) (lf 2072827) (lf 2072827))) (node (node (lf 14563877015) (lf 123154228707424) (lf 14563877015) (lf 14563877015)) (node (lf 12416589985) (lf 8486430117691059191866) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212121) (lf 7674539165976971395084) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408159) (lf 1044956071641022512) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414891845003001860) (lf 98963563118622) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638143177) (lf 9371954913417183887446) (lf 15638143177) (lf 15638143177)) (node (lf 128108608659657) (lf 990879888481452046) (lf 128108608659657) (lf 128108608659657)) (lf 3277145))) (node (node (node (lf 1106053) (lf 123151745007621) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 1144016568389681196) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573325) (lf 124809469132820) (lf 123709085573325) (lf 123709085573325)) (node (lf 13651122103079349665842) (lf 990879889018322966) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805715085) (lf 918836587491065914) (lf 10805715085) (lf 10805715085)) (node (lf 1405154423310975000) (lf 95665565597742) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8191327264458147414166) (lf 15235252284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 1044956070567280672) (lf 2089087) (lf 2089087))) (node (node (lf 102264984453258) (lf 1144039658604183652) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926681079912863791333380) (lf 9371981919621785370682) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 999889286625263628) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 12616974396) (lf 3408175) (lf 3408175))) (node (node (lf 15503515811) (lf 1026932871938015262) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 9371981940512506298464) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 101164599672846) (lf 1941731) (lf 1941731)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 1035951066443415582) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 139646433427568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 6936669407425293664276) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476770955) (lf 95666571690028) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 125351842578476) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1022435873004388378) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 999887088541499418) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 1144026464464650316) (lf 1220629) (lf 1220629)) (node (lf 1126003273486385306) (lf 9298122882434240004148) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1008925627905540248) (lf 16846094424) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3383707) (lf 114360215797796) (lf 3383707) (lf 3383707))) (node (node (lf 34636831121431) (lf 1144052852743716988) (lf 34636831121431) (lf 34636831121431)) (node (lf 127007486173379) (lf 9371954907919625748556) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 118756651761676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 14899773508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 139646433361950) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 1022431474018287628) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 792714902438805524) (lf 7449927727) (lf 7449927727))) (node (node (lf 112159850864772) (lf 918829990421299246) (lf 112159850864772) (lf 112159850864772)) (node (lf 101716973740181) (lf 7600896323561772761134) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854691524) (lf 1022413883442593828) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17114783959) (lf 114359544709146) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797335) (lf 1035945571099918422) (lf 2214797335) (lf 2214797335)) (node (lf 139100906021045) (lf 9372080995515052818484) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144037465621446862) (lf 6493920523659648335884) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3277077) (lf 999900284157624368) (lf 3277077) (lf 3277077))) (node (node (lf 123156108083344) (lf 927837185984806942) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973352521) (lf 1008919574282502222) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498665) (lf 990874390923231246) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440975) (lf 127557845188696) (lf 3440975) (lf 3440975)))) (node (node (node (lf 581639) (lf 98964972404766) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 1026919677798285356) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 1022399588717477908) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225344864161882050265136) (lf 114359142055956) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3288473615) (lf 963869285229969460) (lf 3288473615) (lf 3288473615)) (node (lf 12416508055) (lf 963865985285799982) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881943) (lf 1022431476434206768) (lf 122610110881943) (lf 122610110881943)) (node (lf 208915598835820) (lf 999902482107170848) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12416458905) (lf 1135030260326170720) (lf 12416458905) (lf 12416458905)) (node (lf 12617908384) (lf 8486466146488078221370) (lf 12617908384) (lf 12617908384)) (node (lf 123710025179297) (lf 84671790792716) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244321) (lf 103366441533496) (lf 3244321) (lf 3244321))) (node (node (lf 1026913085091496068) (lf 918836583665713182) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 630859) (lf 117655798153302) (lf 630859) (lf 630859)) (node (lf 128108541313192) (lf 999889286759481358) (lf 128108541313192) (lf 128108541313192)) (lf 3440987))) (node (node (node (lf 1646727) (lf 125353251864606) (lf 1646727) (lf 1646727)) (node (lf 1071953480082866342) (lf 112158239719468) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085556937) (lf 1022401787874983958) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 101165136543766) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 102263507845178) (lf 14027071633) (lf 14027071633)) (node (lf 1515701) (lf 1144009971320422446) (lf 1515701) (lf 1515701)) (node (lf 9076798001593970114710) (lf 811070) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210015244632126) (lf 8560036937906308562980) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 4093911067) (lf 126451891093509) (lf 4093911067) (lf 4093911067)) (node (lf 15369543875) (lf 1135009369001230394) (lf 15369543875) (lf 15369543875)) (node (lf 1859747) (lf 8560081960708442816524) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 118759872987196) (lf 3244337) (lf 3244337))) (node (node (lf 2751782949) (lf 1144026463994478622) (lf 2751782949) (lf 2751782949)) (node (lf 12249124496039062568972) (lf 1135030259722158176) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958115) (lf 9529966606) (lf 1958115) (lf 1958115)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1144037459110920222) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1022398488668962828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 84672327663636) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624270987) (lf 113258623778860) (lf 13624270987) (lf 13624270987)) (node (lf 1466531) (lf 126451354222636) (lf 1466531) (lf 1466531)) (node (lf 14832787653) (lf 15234973722) (lf 14832787653) (lf 14832787653)) (node (lf 16980549813) (lf 90170288537626) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147957909) (lf 1026933971449659397) (lf 12147957909) (lf 12147957909)) (node (lf 33539064504365) (lf 9298167918430513791028) (lf 33539064504365) (lf 33539064504365)) (node (lf 23220273178) (lf 1859806) (lf 23220273178) (lf 23220273178)) (node (lf 3260681) (lf 127554355527716) (lf 3260681) (lf 3260681))) (node (node (lf 34636696870927) (lf 113254932512798) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486430125394151096454) (lf 1035940071998275660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 14899314700) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 1044956073117417542) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106501) (lf 3441023) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 810743593928343596) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439694991) (lf 1044959917515800588) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718439) (lf 7969822183543728963604) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370651179753903570950) (lf 1026916381612605486) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103916265447589) (lf 8486340039101441851438) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269451923604) (lf 1022425978070679588) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023639) (lf 1044956070164627482) (lf 2023639) (lf 2023639))) (node (node (lf 3825410069) (lf 117656804851798) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705583) (lf 8412634134196832010298) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621446862) (lf 999880490532110348) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227927) (lf 103365904662576) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 95665028186142) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 1035941171509903438) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 693632412101591054) (lf 66527500754985) (lf 66527500754985)) (lf 3244369))) (node (node (node (lf 1630343) (lf 112159112134686) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 1144013269854748716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 1022413882368851988) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 127553281785876) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 1035926879268028468) (lf 5435957261) (lf 5435957261)) (node (lf 101167016493206) (lf 8486529190285791756334) (lf 101167016493206) (lf 101167016493206)) (node (lf 122609976631495) (lf 16845766704) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436585663037500) (lf 10737926176) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3959676955) (lf 1035953267681312868) (lf 3959676955) (lf 3959676955)) (node (lf 13356277955) (lf 1008908578629353530) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 7674566187574735667212) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 118759604551736) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 1035930175722176542) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1144031961552978006) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 8560036925811680657422) (lf 892971) (lf 892971)) (lf 3318163))) (node (node (node (lf 1646725) (lf 8926396446) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 113257751363628) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 1022431474689376278) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023603) (lf 114359276273686) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 963882476215304197) (lf 1543675923) (lf 1543675923)) (node (lf 34638710399027) (lf 9297996781644673400884) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526426882073) (lf 1022431477910601798) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204511772910) (lf 7674638258362913259556) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 2214764557) (lf 1135033558861054054) (lf 2214764557) (lf 2214764557)) (node (lf 8412634141899923931268) (lf 927853680941187148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 846753699920838668) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 13959299134) (lf 3424565) (lf 3424565))) (node (node (lf 3288670245) (lf 1035941170838618142) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 9371981942711529554020) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859787) (lf 999913476015652878) (lf 1859787) (lf 1859787)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 3020251147) (lf 1135032458745249822) (lf 3020251147) (lf 3020251147)) (node (lf 44535523139599) (lf 1022407284762116108) (lf 44535523139599) (lf 44535523139599)) (node (lf 138554371768524) (lf 7674566191972782178324) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1155085) (lf 125353251864620) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 139646433361964) (lf 1482805) (lf 1482805)) (node (lf 14832836757) (lf 1130506871300915232) (lf 14832836757) (lf 14832836757)) (node (lf 2023543) (lf 7969840201240773361690) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 113258758275150) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570860077) (lf 1026919679140855860) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 6493893502061884063756) (lf 16980386013) (lf 16980386013)) (node (lf 3162383) (lf 8560118003799113007142) (lf 3162383) (lf 3162383))) (node (node (lf 10551816850382935736334) (lf 126450682658846) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1646665) (lf 1135019264605814860) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 7674512145478718750734) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 8560262142076933308496) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 9059942405) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 95665028186156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297862) (lf 1022413881966198798) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718383) (lf 999902481301864468) (lf 17114718383) (lf 17114718383))) (node (node (lf 783705509597364358) (lf 95666572230702) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 9371783754641110941742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1044959919126413348) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 8560027928508030550048) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5973155865) (lf 1026943869269082208) (lf 5973155865) (lf 5973155865)) (node (lf 1432213954964701230) (lf 9298077849736501100602) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 193520556769360) (lf 5903651734897633214476) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375389) (lf 107763951239216) (lf 3375389) (lf 3375389))) (node (node (lf 29139809902627) (lf 837768490630152222) (lf 29139809902627) (lf 29139809902627)) (node (lf 14564270277) (lf 1135020364117508174) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 6493974567954688507918) (lf 66527500738601) (lf 66527500738601)) (lf 3490135))) (node (node (node (lf 139269) (lf 113254932398087) (lf 139269) (lf 139269)) (node (lf 91277957943849737030778894) (lf 1035930175722176556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901283135817486237712) (lf 1022425976996937748) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 84672461881366) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 98964099989511) (lf 9731956877) (lf 9731956877)) (node (lf 135251876954262) (lf 9371972905825460846638) (lf 135251876954262) (lf 135251876954262)) (node (lf 122609976533143) (lf 1044959920468590648) (lf 122609976533143) (lf 122609976533143)) (node (lf 1139548161054703804) (lf 8560226086891635212320) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 102264984453258) (lf 125353252028516) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161600707) (lf 9371972912422530613306) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 87970325725196) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440941) (lf 127555697705016) (lf 3440941) (lf 3440941))) (node (node (lf 11745435815) (lf 1144016568389681182) (lf 11745435815) (lf 11745435815)) (node (lf 13893197963) (lf 1026943868396666976) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 8560081961807954444302) (lf 811051) (lf 811051)) (lf 3490145))) (node (node (node (lf 1384601) (lf 138546786844677) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795094032) (lf 117655797940268) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 16845553686) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 127553416003606) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1008918475777507404) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455804051482) (lf 918833287546896436) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12691900403601495359512) (lf 1022435876628267088) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3195139) (lf 990893084097576996) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888104259596) (lf 138546787516423) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 98530627489893313900199942) (lf 8412679180088710447180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 8560136003903971360780) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326265) (lf 15570108478) (lf 3326265) (lf 3326265))) (node (node (lf 7046832169) (lf 1144027563506122782) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 1135032458745413732) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 14765113358) (lf 1663147) (lf 1663147)) (lf 3539307))))))
set_option maxRecDepth 524288 in
private def p30662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x272406280b3066a2bd414a9073209e0c4c18a82591bb6377c8198a530eca16cc8258d9c839341a458f41b38c6e2c8c59286070c7e2aac31088db20b638bc57a904f1e723cb477a82570b560ba43b387790e0e1c043c187510392071c18f81b305f938be82d86210bea17c446e88df11b60a54839904f06260c5479c8f2d04ae294c81985b30eca38bc825c70f026e1d7482580a104811646529825d20da164459687698d4e0784591459184ba080c1049067163e18442b2862103ae18f431f863716122c945558b23043209ec83090590eca1d9c3b4870f0e0e1c2440187fb0fe2193c2f1841d0b21416631f8aab0c7a2c2431081d720b141b612e82030412419c58f86110aca18840eb906d165a18f431f863716122c945558b23043209ec830858f0fda1fbc3f8870f0e0e1c2440187fb0ed2193c2f1841f04b141b612e862103ae077c555821920be2bd419b904d04f62c9282fc295065a41ca321c21904f6095a12ec1d704ba06d43218aab03ca18fc82f8b2ca0bb41742c750618b5216ac8338b1ea0bf2c9459186a70ace188437488370e121fc42c785ab163e1a6482f464383ae190c8308b2c9f933f242f150618c6e2c8c2b3863d16120f44592862120b6413c83087070ff6178c3058a52a0c31d9c82cd05904b1405e1be85928c87097483681bb0c42075c5929077202e1784321904f2099190e12e906d03ae06ec3218b090c7241dc80b85d5062a2c8c8308707104a0cdc57a832d20dd41de592904f0c42416c8398af5066e4132836c6a720d9405e18a862120ee405c57a507784ba41b4529825d0376159c10c9076a09b1bc48268256a0ef18842fa85f1065a0c4c59581550c2a145c83ac5e30fa2202c3fe50738bea17c4185501784420cdc0ad90170de141c628986570da5190e20d86e7048a09740f38642a0df1b54595506d83ce2c8a82fc5ef0bca417a834c6990b01419e2f785e520cd417e2c08fd90b0d097682f8b0d0d6e41a4169825d0c762c8c31f8b2d0d4e159c59286210be217bc0eb84870d061ba441b87090fe2163c2d58699163d417e12e863b164618fc59686a70ace1904584862103ae0df482f506984ba18fc5968b250c822c2431d8b2303ae121c834506b8a3e1a5436e50698d4e159c31086e9106220dc38787090fb21fc42c9837909d613c42828b1508a614fa830c6a70c424182833c6930b01419628983ed20c71f2c41987a6a0c320d4374505f8b2641763f88709106e1ba212ec8e103d618dc596863916122c94555862103ae2724059833b0e161884827825ca0b7086452950598166272282bc48107a2146a82ac6d520a71f2c828c83310451dae405876aa09f09ec529504d8ed6202c41c470b8ed61c2c41c86eea0970bac032877b8ef61c5e4008716a0930a64341810705b5411e1ab83968593010c10181b503a10afe15f866f0591411608080ff0d05410e35b8128a0830a3416d503f80820a3414c81189f731ad47dc503d8082052c042503b836a073a81cc69d058540de02b835d07ae0e5221ac39d086a0e6c1cc842d06ae103a21ac3b5076e103a1cec435073940d631c83d70c0140ce07e8118838b07f41734001801a00040fc81c4a06303f40a58118a05f137426b8682a05b0edc216847aa057015c1dd8084a0533bb43248ee0a04f042c0b050258ad61b243568682815300fc054479d903e1e72237c46f01091b5e3c087870e1e1c3441187d30a2a145c32b85d50dad408e31f86f6833b0cd4059819ca0430c0c80fc6650a311b7e36386190d261b7a80ec3c50109406e19c900720333fac3784ff990661e027fbc8330fb111e6383883488e711cc03e84789fa711341e683ec9fa311342a146c1980e3f4438788230d8205540ad8b610d962a5c7df8c050d2a0cb436f85ed061d1b066038ff716c23fe47e8870f0e7e1f6441188150f4e1d7454b821d1f7e301434a8c030d42405418182890cb21994145851516420cc43e682ef0d821c1c1608277106a06f47e9823ea02b1e0c3c387070e1a20d43e986e90bb2145a360c6c70d421b0480a8617079e02941f6853d03051b062a086c103420b841a44fe58c2e3f9280bcfeb06013fde6038fd10e1e208c7ee8ff718093f7634a8fdca02b2e5c291861d0dc93f7614a86cb065a3f7436f4fd190621f2c80a86e90bb23f4428b815b16c140563508c02a0270a3c163457f8ad215fa808c73710261c82807c6b70d05403631883d10dd21974289500b8dd21764289500982b23f3a803c33902ae401618e821d0601400e0ae8304a0030a543414fff9f821f627fec28f06153fee36386e09ff30c7454b4ff79f7e2a5a7fac5691fe70dd42c34ff18d1e185419286d09fdf1b2c14a830a9fdb055c7f3cfe70e1e208c36986530cb21bb417f8feb906a3fa641387829fcf1e0441882ff0cbe1bb27f2c0a504853f8e14582fc9fc31b1c36f4fdf852a08a41854fdd8bda0c2a7edc44d0a7d3f661e085ce9faf1f2c3e6870f0e0e208c41a8fd58d9e3f4e2e986e89fa31b2c37482950bb218cc28b8ae102aa08a41894fcf879e145a7e6c29506193f2e2f188351f93209c3fd4fc78d0e184c3684fc58d921bea7e1c15d06013f0641988309f7f185419486d49f7b1a543724fbb814a060a7dcc56b0c7607a42d3439d86ba0e727dbc6b10df9172e110821d148117262e480830b95) (ReplayFast.packedGroup 6 0x164684d8ff320f61f3438388350b222aac11488e121b6435c591863b04ea09bc07180930181426e83d87cd0e0e20d42c88aab21b62c8c84d90c11649426e354909aa1b71a9c31586e8a1b3038c060507ba0f6435e2c88aab21ab08a483b50d386fa163283dc15521a22cac3efc7df20f543462c88aab212308a484945918b2227243198159065a4244595506f852a41ca7dec3d7081d3ede1e080848ff71f343fd906e8b2327242c886330dde20d43838fbd1f6e2caa7ded0d10b2218cc37788350e0e1fec3658fbd0c06187430c8b0114a62c7c1e782190aca178a868c5910c661bbc41a87070f9a27248688b2b0a46402458050d18b2218cc37788350e0e27247dbc1591f6d433e38b8064a19b1b2c19686e2a18f083c2e750c381663802851c7fb104e1eb23bec7d70ef91dee0ac85148987120426143138a0a428a0d9cb250ef62cac8618a530c2a1b2c14a8313155618a413d81b3165a1ac437c41b3852a0c543bd8b2b036642d43748f4b0d3e0d0416c43138ef62cac3658229218e0c4c37d8155165a432e3128f2ca19342d437450c78c7e190459687091611430e3bd8b2b2186294a862c6770615430e1948f72a1831894374477b8ef642fe28f86e1865a1b8285ec7fd0bc51b8636586950dc142ee35786f4a1731c1c41250b7889e194285ac831106a1c3c38388230f9a41c683890b38baa1b52858c1551f99412e1e78613209542be38788230da142b63658229061d42ae1148600a1530f6430050a78fbe20b43e9907aa14b0dd42074f2d8fbe3cb483d50a3890e13a2850c66f0d0212ca796c7cb0dd21c3c3298f2ca13320cc3e5507b8a2e14542ec907a9f6f1f3441290988ef727243bd8fb71ef91dee196877aa13f01f404081aea13b1aa45918aab21372c34844c3931f71236e31886ee8ef7426c59589c9162a237c46d8f7d1f6e3bac8448345068620947a58f5d0e0e1f6c3bd509b9392069c58a47df906220d4387870710461f3484c470d8e1a1f7a7dbc6cb1fbe2aac19d8b2d052a41cc7db4fdf8d963f7a3bdc1fd0a86150406e83af027e01943bd82eca133145c28a85d50cae1b3a84bc10302c1422618a9088a123424452950958d2a12ca849c32d1fdd424630a83290daa1d9c411865d0e1e1f2c28a508f84b21452846c5f509d93f363658fcc8ecf18543b3508b8912122c019508994a6421e30a86d489db1b2c7db44e789da19d4273508587be0f7401950838d4e18ac37545938ace164a840c56b0c720e4c35985a6a0ff08241018580a0fb15ac2b781ea9f973f2c374506f8a2619842f1506d87da41943d3866120c71c3c3fc85e2a01b178c41188330ff13fce0d98b248fa71c343e94f2d90461b3a3b4c6cb06251d9630987098ac61b3c380c8230e1e1f2c418900c8ac70f4431886530cae1ba420fc2590a250f6e41387cc836706cc0da88dd040607321ecc3db07b200ca12cc4790f99095e01781608367075c3b481b3042e17b42fc822914a62aac12b8b2b04f6182c2b18b010c4a1b2c1968295061a05541e8907d0e1e200c328845320b22c5212bc27b0c16189412c88310e1e200c411864d0b52095c19486d084b309ec30586250dd2194c32d83290da2208c412870f0e0e1d943fc880504b2178c20f86508ac709ec3058625089e0f3432888030e1e1fe441885e30cb61ba20d9ca530c4a06cc37486ef0d4e1c0459141b383ae1da48318b010ac641b41e8860b0c4a20d438387fb0e12178c0d982190d4e3cb2384c5651fe506ce3b49063160241b436581b303ae158c30083d907b60f443848ff3963e1a647f947098c4a20d438387fb0c16178c10c8aab106e1c243f887cd0d96075c47088dd20ba2c8c0f28033053a0c4c0aa8516a0bb16ac2c745638c4a158c2b4856b163e2c8c35385ab20b941b6365906f1602187459583d10c1618940aa907d0e1e208c194906ca0fb1f2c418851b20f7197437450798ada15bc019506d8c3a186c595906d163d41de365906f852a0c4a796cf2d164541a635486e8a0c7182c7f78315065a2cac36a8f3910561ea640587a8a0b3148430e86e29e73182c22783cd014a0fb26ced06307dd1da65848769164615ac0d98f390452294c82c8d9d0d3e1aa42d18393161936760eb8d9d13914166555827b0c4a075c2d4859120b13ce67f781b30d9615ac8348315065a2cac52986d510461c3c3b28f390e0307a43804f398c4a075c79c506d8d1a1b42834c6030c1218041eb8b00a0cf1934830c825104e201282dcfc11005416630586430c9a1d94827c8331005412e41a87070f9a20c438788230d9e195c2894f398c863cb60f48aaa9c5f18943754769852a272435386cb03ae36743b44ddb8c3618026cec625042e08a45298aab04f60cec82647838ad21a4c30c85808ed31da418547799dae39240bb8d868ed30c543538625065a2cac30387678daa0726411870f039109761148270839320c437441b383662cb40e4825d0e032aac2c8c33b139109760ef825c839317942f7825d0412080c2c88b2b0e0218340e44751a0a220c2380c5e50bde097410482030b222cac12b81b3165a1da431086eb10621c3c41186d105d30ca452942578d0a1a342c08b1e83671644595825d04060824103820503da01fc03d81d703662c943038637164618fc555863d161218842fa85f111c2237446f88db20b6)) (q (ReplayFast.packedGroup 6 0x1e3c3cd47b98f1e1fda3d2c78f0f911e563c787b88f1b1e3c3d247738fae1e323adc7d70ee51c6e3eb875a8dff208437f471990421e52333c80f0ccd178e3ff85e280cb1c6c03247138e320192388c71300c91c163888064802f1c1400b47038e06005a37fc6ff002d4176311856720b91f3619c815d05fe199418085e10cbe176c3758835104e1f3428c45778aca15da86cc05121b113b631f84eca1771b2485d504380a6410a887c0e9015141fe2b4907ea08f015c82350598d8e41627fec6cb1ff90e7602b839ca077080c81d5031808240c2819c0412065443604680a883d701540f5439980ae0e621cbc057072d0e5602b83948737015c1cd46f98d921be237bc6c90ded1bf636486fc839f010c0e740ad807e02b21b0c56d06c1046602081188187014406140c780a2031a2d3c56b0b4d04a60298128818b014406240bf80a202fa060c051018102ae01f80aa815f00fc05745818ad216022c2c5690b0916962b585a48b4715ac2d141cd808607320eac04303a9074602181d083a7010c0e94377808a0dda185c6cb06150c36365830c861f1b2c18743118d960c422c1c5690b05161e2b485868dcb1b1c37246e38d8e1b8a36ec6c70db941f602a907c846b08e411a8d6aa21702cc1be8df4812f02fc04a80970c01442670181891d79441e7a68f450d763cca72cc3990ada0d7c3414d3d9a7a38140b88e58a20b17e4117822d0d061236246848f0065440e7698f6d0a7a3dba880c5f90bee027483c50ff8c56163a87ec611038608fa378c05709cd18be31786a70de143ee1e6844d084d3c966f7824f1e4943e671c816b1d3543de24384b4a1eb05ac0bb8d4a9ccf41ac016810303d60b7a6dace5102ee36426cdcdb51a3a05c46cd4dc79d1a399c0c98dc6a1e700840118160a1e3436c877cfc10fc5238619b90ee8a8b1514412c8e1104943be3198830a15f1a3430686d0a0a3354c707476190161d827f1cf051c860a947a74db982e23202033c8d7109e232400d801900ce007c03b85290a5605a41cc88cf119a0574059837d1b713d961108fe29ec338a46af81711d253a160e18efc9d03120428a48318da241444184e1d9c3a3d923d8c80b0f6138762b98f609aa735146a981711d0135160b581771a893556020803f008a38746aa81711d091e0685787808ebf1f9c40d875ea1db1dac3c24cc783de331a3f8c041008a12d4278853e8f5f1fc440d87aea1d70a5416c47e990161fa2872c62b0b191c56409871500c93f2e7e58064a1af1f9c40d8828a18b0514042481f8f821cce40f8732a1471fcc3e85023829e408a3a7c74f0e6d1cae410872aa13b03dc08f506b80a6015416f48119036204433347c590261f1238fc81f0e3d1d3e409874e8e3b208438e504f82a2408e0768084a02f03bc0424941927e25040424ff78a061c5e03287170f8d3f2e7e587149fe71f147e5c8130f6d1d4e409875292d3259c4b4808494a7039404241658bb61bc20b1c165004e058a28dc3010f12146a25cc2df05b2040c0a28128896312c433684b88ff7069c2a147cb8d92408a3c4c7890f221f523d9c6c90d5a18dc37b470f8a8616467fb87ca87131b1c83541b387122bd40d98b2b202e1c3c58a41b38f660c541c48af50b222cb40d986030daa208c41987cb13921ef41e88b090a5a2c343fcc4810ef51ef60ac85168f670e2457a8591165a1bd62f685e90bca11e686286f6871f206c3de4389a1ae2cac529821d0c3a2c045928603079e1bd41c48b0d071e2c242968b2d0c4a427423c87fa871f0e2458690d71656187458083cf14a6087430c8b1f0aca2c9430185e70bca189c22787b30bc60de43fc88331006192c2d485ab16461acc2d14389a1ae2cac30e8b01079e294c10e8619163e159459286031f962cb41c4838f1612189c22785e30c96413c3fc438f8c06435c5958b250c322c7c2b28a53043a187458083cf1f962cb424086f50a562c5422b8ff287131bd486b8b2b0c3a2c041e78a53043a186458f8565164a180c2f385e511ba16a42d58b230d5a16942d182c906f21ecc584852b085a0e241c78b1506ee115c7c385731e1d1ece313844f0bc6428c21146fb8fc21eca37ad0d71656187458083cf14a6087430c8b1f0aca2c9430185e90bca1bec2d58b2321ca2c347e58b2d0d5a1bd2872d0d716562c9430c8b1f0df616ac59185a90c3a179c2f288dd0d6616942d182c907220e2c1bb87fd9f1e15cc78a46fba1ae2cac30e8b01079e294c10e8619163e159459286030bd2179437d8b0d21762cb431285e30ff21ff4419880b100620e4325844f21c91bee86b8b2b0c3a2c041e78a53043a186458f8565164a180c7e586fb16593f2e31286a91f9540860ad9020a1c71e443c450d7a1ae294a3f9c80b0fe5435e87188331046435a874c5e90bca43a2871c781043a0c7c2f485e51392438c59690e98d621bda873c3d12135439684e8b08a1c70ce47e1509d8b222bd437486ef21b60cdc84e483190621e04870c6eb0cbe0bf286fcff910454376326827704dd1bee2f485e50df5435e30186d5063e294a84dc4810a2541ee0ae8516a02f164459681b30a522c34240852b16120f44301861d16022c94529844f1fe70294832470f8c0618745808b2514a60f3c22b80a507da1e9c38787cb0a2e05644e448e1904e1f6a3d5c82310661eaa383c567202d) (ReplayFast.packedGroup 6 0x17cc2f287cb0d9214c42438aa90d061a1434e819b02ba058c8e8877b0cca470a8e8c7d3105a474a0cdc19b0a612aa635886f70c7a1f2c14682890a6218842f985e502b2058c0cd82ff0d1e0c6c8fe86d723a20c0a17fc2ff155147f63e9882d051a474e75486d3066a474a0cdc6cd0a4a05642438b4916ae2ae41e880b32372069c28b87d10faa1ec43a2874b237e10a40c1819b08960de404f811b0826126c2754281866a08840ae83d10c6a02cc8df819d085247140cf825f01b60e8c0f88281025e1d6a8fdc2ef05b60b641a88205050e07ac03c802d025147e60ae8302a3ef1b442eb861306062cea8e9cab906362aa28d9cb6915ce0bfe19a82fe94eb29d414a86b10d921f2c3d986f70bea18f43b481550bde188414a905f15d230145dd8a9d0ace0f4405985170fa21ec441084290c220df45fd8bd10d32121c3414bf9852a1a1434786870d1a2c945fc82ef065615a416184990d052ece36986cf062a185418585f9045a08bc8f988a321161a643414a75852a1ac43d986f70bea17bc31e830b0ed2055453a851d23de1f4c4168bb2976f02cc1be842897670a54185831523162c1c368868f0d0e2c92583c61323a529d60aa83150d9214c424386830d0a1a6434e91f30da220ac41187e9213246cc28b83d1176e29d45838bb323eb070c2d68576a3e7183430a8a8ea3e32bfc2268b06a3df473428b852d239547b614791051ff947ae85c86d0a3d30f4431a8428a3cf0c1c34151e584b2145a8f1c6cf0ea21bb217fc32102b60bfa8e1c32102b61b5c18191c30da547861eb918d8c7246328efc69b0afd2e2e3098b8aa3bb18fc37e51db8c2a1b3a8ecc6870d9d459e3479166a29b184c8a651d78d1e47567eb87dea3a7185453651d18bc2145a410c6351041473e117830ea39b145c28a83cf09022e0a8e5c3d1079e2dda8e4c2292315471e193868f0da546ce8d98514a38b02cc31a825aa387208c2f090990a2d43ee059863521f547063439130a37f0f440598635084d0bfe36b82fea37b039c20951bba3722c9c18c8b6aa3730c9c1908af2a36f0f5c29851b580f601fc0d751b38902145c5e783d10a5a2ee2839c6690cde41cc37b51b18c7e08a423c51af9ece46b68d6832706462a728d6cb27065229428d5c07d06ed46a625984b10d320dda8d3c487096546968298516a34701e423e51a182ae0bfa8cfc21d233b0a2c181519b8c821802404c339101146661478682a32f08741814fcb9f96117a8cac6a10d0e07228c9c60d0d1a1b3a063c095018d4646116822f2115463e04780a8a31b0e4c21f4fd59faa15028c5c32b1ff9462635686370df907267eb85130baa17640e486ce9fab1f6c3ec90b91f823f52805cfc120153eee0ac8fbaa30f16a41bc85a2a30b1f4c28a518389e21af28c0c7510da106e60dc81cca2ff187c300517d86ae0e5289fc521227d45ee31b86ad07720f1c2d151798c6e1ab48bbc5a70b4645d610485d0a2e7121c2575171830e39ca8b7c377095d45b67708edb0842372a8b5c82d0d9d45a60819042a2cf0c9c368516586ca1e3c03251638c321a4c36e51458c3245128b0c093017d457e85c88168feb1a242d686be8fdf08542e747bf8f921f3a37dc3d109021fbc3fa83db0df61efc28c8429032613128aec51f09651d6e3ad8712a2b7052c08c515984520c2a8abd14d0a2d455619c90190f99454e04980c6a08b411408c51519dda3b8c35d8ec8a29f1c4c3ad827e9037206c7da514da0a61b428a5c375095d16460d381590b21452609091478e661c128a2c6930afd450e28e8375090e141434c84aea14b119c1eb861b0a3a42928a0c61b214944fe30e86dca27b024c86c513b8126030289cc46707ae10fa89bc6d120a63a0289ac28505060212899c63f1f893eee0d38fba8b2314542c88540a263184c367512f8c361a641ba857ea25b414c369512b865a1b7a894c6190711449e34391258c264444891d0530d9d448607280c4a23f1ec43e8511d8c3a3f8288dc63d2175446630e85230db9445e07781aea22b06242a151138996143a888c48121ff0f3c28950e58c7a14ac37e50d39b96063c6d950bd87a2144a84ec0e10109408e27986bca04308841824fed8426173a733c18d1dd5351631e86fc90670e3c260482781c60312410c2190fcd11062f9844090373d7435d8fac90330d5c1cc409780a2025a409c2991ccd203e1e79020897341ac25c480b8d56434a23cc6c908f110d602b843490130c847f648018ace43fa3ffc1791a891fde025909c8fdb159c87247e58422408a321c6290c8515d62b285748b1b159c2c641c78076071a1b3c03d06cd0d9601e836486d300f41b440a7806e029a090c04b0241047e025811e8247012c091411d80960472089c039022502d602480b48173012405c40b7809202da0edc04d03b5077602681dc8703013c1c04383809e0e0a1bfc04f06fd0e1602783848b1f159c2c74741904e1d023f0c8270fc9199e41986668f7720cc3f647a390661eea3ccc8010f311d6640087588ee320043b8472390021c8a3d0c8010f451c0e40987028f2f204c3cb475790261d5a39bc8130e6d1cb6409872c8f23204c3d047638f221d8a3a5c7910e951d163c887448f7f1f843df47498fc21d223a1c7e10e851f9e40590bc8faf202c40447c9903620623bbc81b0eed1e6e40d87e68f1f))) (q (q (ReplayFast.packedGroup 6 0x1104223525f8a7a3eb292ec5cf24b701fc287525981e211f292bc0790a1d4956201847ca4a703ac23d4011823a00440ed525187760e6a927c6690cea12ca926c5e50be61052398c78f0e61492e0a8850ea49319247da5247810601ec23d43678b560d9a833c60720cd49161d38714a4871ac437c52418d6a18ec0f485a4a47f1a5c37243f587ea101430042dd83f200ec0258131219d0b5e16e867705ad48f610a82e28927124c2508682a477042434152398c721ad42d25237851a1a0a166c2d1059a1a0a91ac2d30d0548ce21684df072948c604680aaa45f02640b0522d853200ca915c087017148469088720a453022c06f80c0a1c33f047fc90e0a44f1bac912cfeb05f9419e83386cea44742148fe5221831a04bc90980f90e421cdc08f4fb7808a3eda90fd0cf00ca1ce43c6812100260dfa90ec7c90d7d486e35284f30981486634e908b0969485e34486a10d7e207440a87e91f8215d42e986eaa42b435c2ba5213811202da908c7370239483e35a85a6a41b0ebc680520b891a13a240cc3b5103148263e48836a40f1b2c14a900ea40b1d4436a509da13a09c2901c0e7015d480607080c4a3ff18e40f385a6a3fb18e430051fb811a05828fbc09302c147d606f80aea3df18cc3754dc1832637028e9c29505b547360fd90cea3970cb47e651c384521f2c33b8768a3671a1c3694745852a1d143bd51af879e0fba82fd0cf20bd1cfe84c873ea32b1a84376505f8f8e13fa826c1e905bd3f1e30986d49ecb040c0944a75902607ac014816094db08648e2497b8c7a1dee35886f68e8b17d43b4419b84423f0a0bfc69d0d05005e0cd817f002d086e3ea87d321c620ec10d417f8a3e25ec299852302b205fc53a877b0a2e19742ec83cf1676406c536417f8faa1d148718fc702fe0c543e68b5716763eec530417f8faa438c3a28695090e1b1c7f085e702fe1adc341828d1eca401c528417f82b22d5c59d8a61034e3eec052832302fe2bcc0878bb29f8f2db45f68ba1153e0c747dd4f6586321f324bdc51f12f52ede319904c94eb40245d0497f8c721acc1c985a292f714d4299832d0dbe0a5482f830d061645642f6822f1fc219b435b8bb702c20bc408188130726168c27582e3878e1742050c1c30d2215da00bc19b002e02843bd865d0cca0b8c5b58c1102ba0ce483d87bda02a1d062f0830485c71dec332865702b21f7c8e18b6c81430b8c05087f917a2149c5dd81c187a21ef2050c2e3182214cc29a841b1f8e20dc41a883b0eee1d043868beb181a2a744bd897f0a4a0f840ac81a70a2a15042a186570cca13e427d8a75062a0cac0c18b270142117c3db81c10e2929d635b829522b22edc57482ef067646ba171c2e314ea149c28e815923992fe6240919494eb14748e587bc85c714cc29a841b0d6e1b2c2928a7517f20f84414882d0eee1d0c38682e30e9705643ef42ff86761bb2171c981130a303c5f68a9f02b2069c3fd83290a2a15041d781810306199424284fb0142117c3db872d0e2a044c0e0c2e303820aaa00bc19b002e1d2a10dc3390dde1bb42ed865f0609044619d8110802f005c10d854b0a4e1f5487182ff16d630443e6831520e646ea17fc1590a3a0bfc5b48b3b224e2d4210dc0170fa620ec299821b1f8d2ece177821f851a40e210dc15905fe2db45b486a10d0e3f5a0c2c31b1ec9044631986ee802f106c3e9883b105a1f543a287cf071e1f443b087a9176614ec2a5852723a246cc608897f12f62a745e88b270d52120428e8b9f02b246b41e78617014a0fb41f78183030a036c1d48461034604443db87950e2a07047f285db0436087c3758017031e0d5426251b38a3a46cc58386d4a3a30bbc195834ca3670c541a682ef23592ece3e9883b0a662ecc7e3cc11181a1a8486d86ed180a0cec1c98fb915d12ece3e9882d14eb0a5435b906b0d962fe45d9474b8fa620ec0cd85350a72151c2a58a751f8e2dac6088bbb06721d2a7e3c7d3105a1f54871851d236647443e68c0f1f8e2e828e8cb691f8e2cea8d9c315237241ce177834c94eb056435b87d50e8a1f443d887a90fd2121c28e91cb20e630445dd8a75153a2e7c60686310676029430b8ae907de47241b191ad164e060c0c2868b0322043c21484b506f21a647dc8bfb23ea3012839c6cb0fa620b45fc8b070d9d29d63e9883b18222eec3a5c6310dd61a8460646f58d2e3f8212dc32d20e61bd47f0423b8d621f2a0cdc19b14ea1ac436487cb0f661bdc2f286210bde18f48d9815d23a21f443ea825b0e96438c243823b071214c28e8d1ef0a2e148c1e88bba84b71f443ea874b21c608ec34a825b0d0546ce5b58ab916920e24291815916ae2cec8f7911f21f5400e3518810976f0b6c1a6834b024a28fe07681ae85031a5c1988fe084b7057433782891fc22aa418a8303043a28fa11dc7b10ed625fc4bd8ae9180a2eec19a82210ace0f4405982811f861f9c11d825a96c30a5c0f542ff8fa620b45b087d3105a1f54871865906420bfa5b0c3210da52aa619a822120050bfe18185d70da9066e53a86b10f961ecc37b86210c7a066c2a585290a3a472c0ac85170fa21f543e987b121c620b455482ff23f60c845b086590d0e46ca5b0c6d123ee184c1458afe85ff0564144828d23660bfc343831b23ed2aa65a48b5115722edc5b0419b8d621bdc31e85ef0c42) (ReplayFast.packedGroup 6 0x4cd615c9030a667023c0488600a64b133c99253318afa0dda975c20325d54cbe21080b6a65b064c12780b4a657064c9095329810e0f9c05353278a3e4a22992c1471ec94c8e01f80e701094c861d0835506fe4c7e1b287190f3d4c7634386d0a23714b488d426384c609a4300531b897e047a98cc54b035d4c5e2bd82c8a62b051c2678128a6271c4c988c77d05cd473601d813300960ecc8e6410789b2041c094530f83f20b9a986c43b07294c2e21d913aa6131e84867800506fd4076078901ca60f09940f5802901854c1601e83ab219d34a604480b48fff1ffc694816f1a61309e613817b02de306a981c4bf18f54c060499078a443033491052ff991e14f46464c45819a3112663c67d0cd60d8c25a4b1f825a03dc08e4b1d8b562e6258dc5690ad62c6c58f85b1163932b66568cc7197d321606f808b017d309e642816d184d4bc69788b22a5fb100c0554cad83f607d46564c5b98b605e40b78c5098b7316c0b58c84a5f7034c06d8c2ea5f3008403480aa8f870aec3e152f79a0214f46854cf9877233e297acc630a7a3182651cca302d63232627cc5f097e313a40fc11f103e13f2978c5ab16494bb606590ce86bf05041af47c38ad215bc3e152558b5a16c45ee47759ff21dd291ac12f023d31d6027804b18e948ce055802702313966339867d0ad615b427584e9085a0e5a6fdcd1b1a1a1aec6704df5878e17326f9c433245134260ad8e8099f315ac2b684cb073132466868d050a7a32a263cc3fb18cb0ef41bb45a180821682619c6730cfe0b6a46fcca7186605dc0b68c6525c6324246ac0eb24a91d6e3ad827c8f8708340e8477f99f2342425f8c788e2f08140f545a181fa023483c44e39872136e0bb8c6a895b0f4428b42d381e211ea02ec6250d421baa003c04b000e36ca02dc71709f901662f285ed04e1001e6258c4d009a37640278df509b61684256859f000e138c02c8dfb05a6078424992eb0b0901662718571009a37641678de7009e37d426d859f1c06162402c805d00b61aec2e287b90efe0baa271c007009a37641678de7189631340278df509b61684256926b0b3e380c1648dd309c637ec35d88df25da0a9408c8da689c701346ec80070592374c6258c4d009e37d426d85a1095a167c70182d30d06124c24a84e2895b013c6fa804d1bb2136c2cf8e030b42001c6268c4b0cde1a6416782c91bce374c2568dfb09261294271cdf309c6369a26dc007009a37640278df500a6313462582d505a60b3c6f387c309a6136c6fd8699059248cc6e984ad1c051f0e6f3804d1bb2013c6fa88191be6396434c82c91ba648cc70184ad0ae637ec46a84a50f8548ce10492329cb3013c6fa88191bce01346ec8c4d1cb2020c1dc83bb1bf64bac7018df31ba61614978523387761732256c69925e21aec6f988df095a1f0e1528da686bf03ec08c4007809a37640278df5189a312c34e92350d3a01346ec804f1bea3134625800725ea05140a3835f1bce37ec2cf86bb1c05001e34e829f000e016497a81172466369c3e1872b02254bd634e804d1bb2313462582d5059e412409452f386563f32919c05900ba050c0a38dcb1bf648cc28152f18d7615cc4b047998f321f1a271c2a50ae6235226dc4db09c61a0a91ac4db09c648d21afc08107320d7c16a9234a46701346ec804f1bea3134625853d1bf238041db842d2466137c1cd835f0b4248d2977d04324694bb60a081451b4e0a946f352eb836a073288cc6952231486e240921aa5d30a5435a82daa5cf0a6c116830aa5cb161c107857e9583115c2298ac0a5c70534819527f8d1249fa970c0e901e2104a8dec0ef23794b7e0738414a5bb03848b052db8902146296cc1c31e294b5e10681d4a5ab121c90351ed8d6647b2969c56b0d6605fa968c4b5081212ca37ac32f0de905fe243817e83931aa424081c8a29b45348885181a3021ba2967c481258d4b3634a86dc9017159c40552cb828604a2964d0530a314b1e367905321794b1635284f325871b3c960d15f0d794afe0aa8744a57b1ac4800511588a60f4431386070d9e20ac411882d0f6242643868427222a145a8b5c7d30c0e45aa95dc6af0df14ae62c686bd06f213c427252b78c7a3f1295ac7bb10454ace41587d70c954ac61c986b309c94abe2dc86bca55b0a842bb52ab8d2a3f82372c5230dc94aa6046830ea06b15ac81a50018d9640027fac6991fe94a9e0f582d8a54b148c37148078d7e1f2440352a3a0c61d72950c52b23114a7e10781d4a53b415485e529b8c7a1bda94cc6c90d6248da94bc3311ff54a561e783eaa527189430484570c950bf610e82fca5231874140528f8b5209dc326528d8b5244ba945c6b50d054a2634a8ffaa50f119c7de52858c0e1b5293cd2791071487690e8836a50716e42bb87e10d7d4a06243850ea4ff16e42ba47e18fc2205a406c763101949f619086d4a4f716ac2ba52798fae193293bc6070d9d49d6347831b0da149ce82d86e8a4e3181c8b3526f86ea12da8f6c6cb23d92f8e3608be2a4db11cc23e80e5089147f61cc8395206e47f2935c107020a1a0a934c08b01be02a2009c0130016108405b837f0f1a1c9a933c14102321a74821903f0d05499607b8112883317942f98412882310642f5841087f310341fc8600a4c70f1423e469b8d36161a930c78d0e79111e1aa83648883)) (q (ReplayFast.packedGroup 6 0x4d92400c5ad100151962d680a091c30c7c10e861511c147be19b91eea8c7204c08182f105b55186358945f86564db48c58fcd020648baa15c07f05e250aaa2ec82d238d2f6e2dc8bdaa8b718143f35307840a4c1a0c2c335030951660768b05840a0a1a0cdc33503352bf65828afca45b0a5c9164b139ede3dd435d8f4e960b2c4c2278b04a8af1abc341545585621a0aa29c04300820b1aa28c297101d4f360a093cca89f08bc83b544d840607aaa25c259217942ae364863f215551263498586a88f3ba472981771b2951161848600a8870f5c2094d3f82fa34faa20c5ad14452a5e54785ad152d025604a8448a87f18dc2d1543d8c32161aa1dc0450086161aa1cc6af09c950de0708096a86b159c31683d10fcd50ce093848f0219400e2b39002a8631adc882542fa66602b2a02c07b0b9914061d98500a51f501418141e583ca4a3aa16c61b082550ae09482daa8530f343f345cb8c6a1f9a180c5cb0601509e02a80570b4d1d660ed87590e714ffe31193fea84b184ca11c3cf07d950860da81eaa83f188c2d886a30b1d50762d886a30d7d506e30d8582956f2abc558897f156d423614a908c86db159c31687e6806300c41b6880ea833189ca075417811a059aa0ac1e905b14f4e92093d31f71504e040807f0ba1504630285b90c95503e227864a8bbb14642ee8810a81b075c17082d8a81718f49fe46fb86fa1bec40553fd87ae4ff2a03c02b280d502623383d70829501e0178168a80b198c3f35403814a185c12054018c2e1f9a85bc627216d4ffe2d8864ca7fb119c22253fb981a2fec2d68c04a7f316e4604508da11a1da21fbc3f708161802941c60525054fde0bc817b1a714fd61e78518a7e74ccc05553f181d202ba9f7c5e50be6103a9f6c36324fd4fae314864c84af00ac12b53e9a666443a9f3c0650f2a11729f2c057072200ca103c20703d54f8e83a8518a7c303ac88653df84de09b4320913aa09b1ad48264bf78b622fda9eec0a52545436613790d904e94f6e01580c0a0ff0a6c9de87688aff4b942e7857e9fb341fc0f545818b023f642c3480f8b0e4b940e645e3879e178c3f390e30fa2203a20fd0690902107a9ecc7d30a2d4f5e04680aca7ab418c40153d3842a0eec2e853d183d21ad492082d90b520b8435f528f8c7609bc94785a4a79f08a47fe53cd81f604a22bbc60d0d1a15da8d2c3cf234a464a237c47108dd4f2e2dc93c9a43a017293cc6250c0a01742dc9278a78f086487e53c5a0de1dea86ec63b248207a42d490dca787057437786ed0bb6176432e851aa7830eec1ca53bf9fe21d4408853bd805200b40b05157879e455a9ddc5e50cd21bda9dcc3cf27554a8e13d821925460902403c8070c994ede05283231ac14aa6056808f25514ed6192821904f63fc49d9d0fd24eb1d8c4174185a4ea437c0c251a185160c648d042fd85160c5c17e52238ad6488a90fc04b243d41b61e7906ca71b084c9c6516587424592984c04f261144163659104a0cb0f3c8324799874a1e629aec13f26b948460c99210a51741f494553658d424d92996c0892659004e0688012a4cf03ec933525d878e49729cac3b32729405e0299016a6b303449ac532f81a24cba9a8c20926a14c6e099931aa6530344994530781c64c1a223c3a5088d4ec60999264a75f0f1c2e747f58d461fd29d6c43322410e5e1dd8396a7430f147f65219822a4862998c3c1266149fe302927e901718b440551ff8d6a47fa915c0cb24554df610581ce960f181c58351f38c0e47ca400c6a710011fde09687f68fdb1a9c3f640df81be4e82003c049000d4a9630e92a4a2fb0ed48be5047876a411a81dc04320750a4e149937ca757056c28b53a9841607329d3c2130ba11e660998355097e0da43cc84fea74b03ac05753a38d3216121cdc3b7085a0e6a9d0c08b2452190405f539fa27619048b0535d8d760baa90fd21f2612000c9ae539d809604cc38a51df839a477c0e740b9801e02e29cdc51d0a690e5e2cf8396a7330394219913aa72f19042215395827e1aec281539381d244329c8c0e322c14e3e2fa85ff08914e3692c938b9fea17429c4c0eb080648c29c3c72f02254e168bc85c8a03b084c80e538381360264300538181e2084c143537f81de11f29bec29100654dee2658530a52b184c94a50178286405a8ccc6cb23314de6131937781c6025a995d0610ca1495e1db8396a4234cac07c921084e701f492b426d84e617d413653758a5214ac4f853738c7e08a4138834508f14dc635b84eaa4f7181493d536f81c244ea9b6c2ef20814d9e2299366a6d719bc16d536981ce44329b3c0b31bf14d963439180a6c7410c0838682a6c3137c0944501a19e1f1c280523b821648ea9afc5c91feb186c7fa535d8e7204829adc35507420d929acc089265d495692a8be2a6af10ec91452fd81d64bf2176c2a505d94c3e152930ea433009c011801b005a48629aac29f02254d4e0a89322a51700b40f5829925154d462cc85ce8e9f1d3c0d4534f881202aa9a6c0e701550b4607380a8858719a416882c2a697085404253498262080408e82eb268f1df439d53458bd611229a1c087019602da9a0d26b02514cfe1dc8394a67b125425282cc9113222c4448084a48b013c922533b8036008c042533980320084042435986b20dda8b2c04f06aa459299bc2b922b5) (ReplayFast.packedGroup 6 0x169c2d2835d27812ebe4a5815b16b1252e5d7894b1f99424610781ce929b0a6c116876892970cac58a832d17de2a1c7f888231f822ebc4a5874517e1252e4a5894c9e070a5434e82ef06560b025e2ce71031a37aa5d7cbaf17e22a1c12d8bef1e062e345e2832b27ca2c52810d02114252f1612d8bef28c242449738bc50c360dd440750918d3a1a645e24f03975e2fc412d83e112962a1c9eb852529992f7e34a92d4978b2f7c973894b150e2c540e9832503863c0a5d7c94b129a20d41ed81550fbe145c5f783cf171a0cb4952494d91b61bbc37690db175e18cc3548be515aa42245e247078c5a1c1a4a5d091162a0a3c8e48ad5256a05548c5869d129a252ca30943117e252045e250919426535c5f8909117de2a1c7f8951f904642643a554d7a1222fbc54393e59fe2284c41190992041424612d8bf121222b5419d8a12a2cf184c8b3502182b2145c28a83d109022ebc88d8bc48e170234019464384de44d409282f305ad0bf62fa86a717ca1aa45e2869f129a252c17e8ad51f7207a4113822b07224f94916812705bd0bf63538be50c4a1a7c19b827b05fa075c385864285fb182ca3985a5162a16a417e94d70c994066332865d066e4064810551d8d3a010c02082c4a3db1a74147945323d9546e81d85a729de1692a8cc5ad1015407e0ae91f91553199428a474782ba0f44a8087850fa2407c554419d82ba0f440ce874707b63fa428c86652041408e3529022a81f189ca0755078aca541aa8bc0dd27cd54560db8230a5731a8c95c55138656058a98ec32b0621457e8af931caa230de43f6c5ad0fd9503e2dc940eaa1f0cdc93c457783f215da988d3110e7554367d385591dd5542e342866f27a1402e84c900aaa1302946ca55078c222082904c6a129064824957550582b61f7aa81c3370ddd47fe1c994a5231a47fc0939084aa0308842e54e1d9c3a3c0aa7fc5ab144953e631286ee8df71aac37d540d88a61fea2c7c8290f9220ac3f986a30d0a19bc334858f281a1afaa77c3bb041e1742a0ac66f0cd250529a5c2ef06a14b0e3f9858ca56b0cac186521d8d46181c2d892c2a3ab181ca0f92b50d9d448e4dd827b134941b6350921d29052b36313862915992ffe2d885ab17fd2d9e0c88dfe96cb18f421f4b558a56490a5a3c3b90731078e0f1822704dd2ce6218860094bf184c32e8653224643fa4ebcb4716724d2c5aa89d702c6297c0d38159014a3a4c9018d4e96c708648364b4793ae05645b18b4716ce1a8488c8b650d0e47525a3cb6313ae05645a387d3105a53bc88c8b64968f145c28a83d109022d1a0b4c09302d144de0ac9136a6974d2ca7c54fb8a4e4f329a5d4fb16ca275c28e8b3902b2184c1e785170fa620b436a832914bd2d3e1e2934a968f2d3c88d8b46a9fb058c0ac8ebaa9f7147ca7cc9d7292b058ca4a54f7879e107aa7ac617014a419229fc4530c0e14fc41286cea9e70f44318841ea9e31a8437454ef8d0e1b3c30a8a5ea9db493424d8418a90f00a4a434757a41241a2008c7370eae0042a75c087016953a60a49032a9cf02b49eb822f0621539601380790231538e2409064a33708a48cd54e18aee435c8c954df87560ebc94a54dd8f0e536e3e993b8a9b3056c25654d78fae1e12001c81f0006016a244c4b109120ddaa6ac3cf0fcd1f3619c87cca8cb1844a32547d8ad251f2018c61b006141fe116907ea6bb08049ae532d819e4cb2009c3a30025534e29394a88143184405053ed80f617423fac7e927d91f8630885ad01421f843fa4db59b6a3b92a1fc6ad0f952046356943e8bbf1f3c3ea881121c6177c18154d18c3a48fa94bc3db21351a5e34b92968c331864a1d54cf8b72532a91fc331247d53360528d84a997189c229864aa993188c32554c78c320a02a62c3630b524512a61ca270b6228b285bc609216d504631384532821529635994a4a983435c36754bf86ae0dda3a0cfe907b61d02a5ec4530ca152ee312864a94e31824538481f8266207aa5cc455084552ce34e84af09660dc4a5947418e821462a14c613285152de2f984168a231984288821d0c161f9aa5ad27f255e0d8c27884aea55f1a249574af988ae2be2a51c3bf096d512ea2594a2a75f08549d754b3822e0212a58c3db0a2d4f0e28285270ab5294618e831914a13fae279853e8f9b1f347f593c2a95f438c41e87870fa6120437585d90a3152b627486b3208d52ae82384b4a953121c28292b0a94f056c9fa45dd82b61772a52c39309dd528e31886eaa9431acc1c584e4a93f05d46af549d8c4a18c44fc4a6d84f629b2a4dc5b10fd952661919497843209eca0151e9816647a2a4ac1591d71524e9f285a6a92301e4143548f846e3652a46c14f035d522e0ad8514a9131abc3e55471a8e20172a43c02d02bd461e1e6864b230e108a0f2c22703c91bd61e28474865f0cbc7fe85ed0de950061e69400a90b16c42c654838d424302a40c63304b33a0412c9068a8ff1894834528f863a0874305928ea8fb15ac2e48d1a8ebf181413d80a10ebe43f29a6c08d26991dd6145821d03860c0c3ba82aca8f70a2c3509227866e18cc1109226a8f317fc1385477a0760b5aa3ac3031ff21f8aa39c28d05de0b62a38c8351fd20bf2a37c74d035151b631a83cd20c5172e1e885caa8d71ac4a34c6f70df218f42984833906620daa33c6150c66)))) (q (q (q (ReplayFast.packedGroup 6 0x554634681c8aa9733d4073954b1a21553e37b852ea96752cc33e866b06e212cc0a4933b0231552e20480aea99b15a42b585c883a3074468b45758d1a18342ba51ab82863d9267cc5690ada023420491ab269d1c2e02981030e150746aa58cf50cfa19ac0e88c790966329c2a68cc981de28de0a881ae83a3552c0588cf50bde19f42fc85690ad615bc2b6866b1952553c82383b5103233e41bb852725a2058c8da955106860d1419594cd03a209c4a028c6b199228daaa8c5f90cfe0c2aaa7c0b10bde17dc221954f0ef614d2aa7c67d0cd6152c2a784b2aa9b039c0d7554b99ea12a46539549829240cc8e28162aa8f052488b50798ce619f4029805709d503ee07d9078aa83179caa055458152104aaa1c4032749550633586dc99ab014466a553f81c206baa66d1b50bde17e483e94cd0ce619fc0d7814305b51c2e2b7856d007e1c2aa9ec20504ca41f2987c137261d54ee045910e987f033406c8c3eaa7316b42d58304aa6f014402a8274aa6b193483092d499e354744724cd5808215bc2b6809301fa00ca664ccc919aa33c2a99c35f0625483690683b3076233fa906d20d1a1531e62b4856d18f13316680858b198954c668d8cc90b1633f2a97cd1b19ea15cc66054af97fa52bc5944cd5849a33525b9c31d06522dcaa96d339015136e66dc952b82ee05b4628552984262b528afd15f0d7d536e10481ea8f3702843cd88291fe136e66dc8c52a98314741bb4bf7a9b62fdca3e4575a98215d2a02ccc119aa08dc61c4c6b998233841528c6a981715a42b5807d28092fde2b58bf70b7216ac6054bf78ad215ac5fb8c00aa4f192466a55258ce619fc13282d8aa4715a42b7937caa430efc25954db8ad615a42e494daa603040c98054db8ad22ff42b58c07060a16b468d54d7840a0d4284ec5ef0bf2427483e54cd81c209c2a57c1c3153d523e1e1847aa8b715a4a2d475f84321d7a8aec4870a0a1a548ae54818a521be2a2dc4870d32481a8c0c60723014fd624384ea94a70f0c52948db91b62fba9f2cf151e9608dc6cb53458c4a181c9b252258c0e1c22907cec11abe08dc761519f9dd23eac29e8fa4a33b3d0c78782371b19451e61c8c6b02ee32a2884c041007e010c71690b19ad605dc76050a7875a451a789c03f00863c4ca478f48a01f48b480750158c261a1c2d892b3226140362f29344a00b1a1c90e4f639f4e3e6c2108e009c8b114c7d34d858c7a0f5c2244c0f87b642e487f86572261300e0378c02981b363475781711c9d300e035850e97df18c4a784b9d906a42e48c94b698c6e1ab4a134b25a2123bb2277c05300ae13ba573c6b7052e1a0a131c263012d0f4e1e98518953712fc73e4a2b87ae0ffc1ab84428ddf3d8c6c2817d1c890c1651583050dde096c5b4815b15361f548719005066a483a377cc0d15ce1f4c41693e50ddd2b9e8068a9b97de0c1660790a716d20c14a828c0d214e2da40ad8c0f173a1454858865d20290c168538b6902b6303c3ea87d321c620ec86d830518060cdc35a8ae703d251cc54d8b2514a2467a858c31506622a6c8cf8b24a00b056c8028a9aa14f429c6078305106a0f6c85c919d244a30345ce90a7181e0c1441a90b9233a42c2912d0a7244a4f961948a9aa14f303c8538ae7067628aa853cc0f201a429c7ef4b9d8a2e0f3c9528b9ca14f0cb48ce90a71819428e84c87de8e0f0f4484d90a30e0d4f660a28f64a44b303c18287510ddd483e11d8ae6a39f0cc499351c586562ecc7e68fef01fa48ba8cec315065a0cac6068b251536185434786d0a32f0f5c2338442971b0bdc5c68c0ea23f0c7c10e8337106318cc41850eda9b64ad27f3d0990cc242f25e7c211050d2ee61908fe6971b1b9c3588b8d0fa21ec48468bcf21ca2ee411d86f70f662b9c3108c0314560df405983d10851423629492428ddf1bbc36a508387a2439c88f842891b720d41ed84ac8e8302fc8b091ce8ddf185454d43058dde1bb484188db0c661aa46018bb915ce42245e74165890252bc3a08305106a0592810c82321324fd25c6d02116d22e340ae8a2a971b2e346075021981e40840aa8b8d971a1be2810d08d171a40360ac8a2a97df145428b848107a22f3c88d8bb8971b14a48728bcf20ae2ee25acc6a90dd52c5613b826c8e0f1aac383494b83ce483a17bc2f717de2e341e7894b16b2056c58a4fc38632056c8ce4bf18aca516a5f4c221238a43b47e14be58a5a44ca5c6d11917192ebe2b2860d201a42ba3c0c78106050bde17e82f70fa6408258ad3d905ed2b562b585690b990bf617e8be8950f1fa405042fd97e20bf4543483190622c5432c922485fb252c5ac831f0c0e48144a58b59063e08743128607162a0cdc17e8ad4962b1bac329883085fb252c5ac86250c0e2c5441587d721b62f9486e82fd21812c564a58b59063e4a1232fc7b303d50c0632990c085ef252c5ac8a87063a0bdc3c3894b232e2d6217bc94b16b20a241458b1506020bdc32f8bf1175e284c5f74baf92962d641908301975e196441683010da22fba180c94b16b20a2c58a828906022fc4509c6b10d3a0cc4177947305821b7c81d43018602252c5ac833914252ebe5f4860b150d0c0632f8bf112962d643c3823b175e0c0296ac6070da1197e32f8be9107638ba95ac31f0c2a08743c3882d02b61b4432c8302a32f2a1c0ad919686bb) (ReplayFast.packedGroup 6 0x15bc0f58245016254f42308c55183e32d46388c3d031e53ac8088b1e88c315a42b781ce870b07b42b4856f194d0e064b7800503da074468885690ade31a40e78061016233d46568c45197e09140fb82cf19da334c63d818f2a7a2c7c624873902d61c8c64a94eb19f230da023cd0b03f632f2002ccf51a2212a40028c63016233d4688816b191e011c67c8c30808f0014058817718c5001605880050a7a33d46888c790ad215b4023838106ee01f40b592ff02ee48c4617438199ea344463c80b10a7a10240bb8c2e808f02c40028cf51a2231e425492f4800b074467a8d1118f248344b08047016204f417085690ada00141f08377095202041c284610702016c25d8463182e313c7b2952a88c7011c09e82e10702016c040816b0976325c0bb8c2d097e3d9460c44619a2233d463c920d03a225842b68569000a0f84254838508c60ddc040807d008e2574058813d05c217bc2fb8cf923ea02ac221802708c200e40b5805b191612ec25f812918dd118609e856918be314461d842126b21c8439387c50e2a1e5427e85030076245c23084bd0d724a0a231c047016204f467a8c79188e318401c805a870b33d463c80b1173247d497d400599ea344463c80b112e6344467a8c79241a07444ae8961000a011c058813d05c20e143c88381187201943ca816d08c612a462f446398f212a420d8c6118a2118c2108649187644f462b479199ea31e4254840918c2317c21091f518750e166888cf518f248340e8895d12c2011c058813d007201943ca95471872102402d8ff7188e118c2d88b20870300e401d80371086305a023ccc3059e31d2002c0b1027a33d463c80450ad20e146128c4708ba1edc3ca87c50a06011c00284a918be00e40b580651916012463a9301188100163c89245000a0e042d6893d0a3a2402623c4bb016233d463c8cf7097e31dc0a28f65191a05ac2548c60984b33d463c80b112e703245cc92fb01164d3a1c2c13d09fa1f043ce897301b603645cc8cf7199e0e14a9e8cc492e713f43e38ff3261233da4b0ccf51a2231e405885690ad615b482383b51032106c1bb84bb09520f84204897325f625824b9cd1119ea15a42b683b506ee10242548c79016214f497a9547185d258609e8ff3185e05dc630495d816204f467a8d1118f215a42b5856d1a024bdc06d895d208e0ed440c841b06ee12ec1f08ff292bb02c467a8d1112ba553c61b495d99f6013c0588cf51a2231e468080db25ee04f490684a918d200e44ae41d199ea344463c920d016215a42b69303196253040e88d0b1a0230dc97b80db09521024634837700720ed467d804f12bb016c5cb870b02d632520e8ccf51a2232c4a6080b1260631e490685690ada12a40e88cdd19b6309462c853d01b6102401c8377076a3364027805b097e31cc0b5870b1905074667a8d1118f212a44ae8cb1298202c4981920d03a2344467a84a918f202c44b08cff18c630c406d8cf9199605ac97f49619a2233d42548c790162068435d89610a7a4bd46178cf9194525866888cf5095231e40588ccb05ee036c5cc851d23ea30ba4aec5690ad600e463186bb12b9074667a8d11196253042b4856b0092074435d89612a7225ca0e8cc3103a2311a665cd11016233d403287a5272a318c618816b19f2323a658ccdf03fe08040fd8ccb2a4632c266fccdf03fa07e46699523197d530668894c1016233d4aa7c177095231a2a60cd11016233d4a60817709523162a60d54f01624c0c67a8d1118f24834aa394c10952318aa60c0b101a600dc67a85690ada1aec17b94c109523fdc0278c5eaa9f02c467a8d1118f225bc0bb92f4aa8f05dc058496f99ea12a4688495d92de54e44ae4843983e1f0c6124841883614e2023c0470ad2210c2d685b710820192421c0470ad215ac4ab88430b7e019207dc05301f53fce1d7845d1fe613f29acc18926b14b7e0c392de984703640698c229987013c0268cc2a60704f4978c13b19b931160f6907d19592e6606d8c44972f342c9818cfa964315a42b58b97173216e45c84b1b8ad62c6c97895390b722c82a93c0f9032a207a96fc0f9103d074620491f4816302c40e88ca89927085481e41d199ea324c0e886730bde19f462580e11a2e551c0d7843b028613ac37b8532992734442a58d16882b549c68d41d18946126c0e892df1926105296fc5f70bce03bc96f44158936128c0e885ef0bee179c2b584152a96153c2828819087e48a4625554b81ce28da978c56b25e22c6aaa3c0e10ce603143e58534a9830ed4a605521aa6224baa59c5512a8d329e0e78cac99271564a5981ae83a319f42b4856d0cd654841bb40b199ea07440588c93194e15a42b6840906ee01f40574c93983a36e42548ca68163074467a954b1a2212a40584c679bf60c14086cd1b2a4e3412058ccf5016234440868c932ab217dc63c85ef088619cc633854b2a9d319e6338171186955662fb8c790bde0434221849b0ce619f42b4856d09ca152c84f83772736555e33991018bde1bda086cc79008a17bc2fb867d0cfe15ac02b90471032440422284a909be0432649ccf51a2202c42b4856d2aae0ddc28e85f719ea31e42f78443093619cc33e8c9309ca1bdc9cd4c938a62324aaabc07d01024c646495555897e207aaa9c1f900b552ce022867d0ad215b4040807f00d601e40a894b306ed)) (q (ReplayFast.packedGroup 6 0x43fa4bcc8a711464704312897788ae4aca4b9c0a7000214fc48189590c4a182448cc4570c96200c480cfc12905029e02180450b524e8c4af89590b6249044aa40018a7e44640218ff5000216a40538901122f25942d6924112ed240629f8001014e010c7fa876f0a7e16a4480860d0b5a1c24920891a920314fc48c89730e111dbe05385a900863fd43738bf90ea624a44ac897f0edb16c44aa47538b5216e42d6893112fe2f8a053c5a92232010c7fa895f13121a34053953912e225fc0e48934814f44644c480431fea257c490860d0e11000603a807700863fd42e8853f008200fc6cc8e570002257c18286050c4a44644c481711e590006021807500ee3fd42e880411cae00fc6cc91190a7e00044be89590d0e1834367882302e2428a000c0431e2e010472b803f1b3244647fa853f008a00044b280a7096213c490440a78082395c01f8d9900e601c47da817726323bb2000c53f0c4a1a841f082450d0e181c2c7927720ce20a411b80d503ee09f43e4876f0eda1afc3a9871d0002029a2c7c687054e0a948af453f808601d403b853f0b1e243c7fa85d112f2263488c80431fea259c344807500ee17444c1898d131e2f9402080431cae3c5c93b88290f92240448b48f380e6010402280771609163e29f898d0b1e18644b3807500ee17444c18be5007e010c47988a9038602946b448f380ea01dc2c786190ba225e429f898d12ce1a244c18be5122e205c1ed83cf11e525e629f898d0d4649044bc491791ca1a7402080450d7a1afc27882e1096a1a04678458f8a7e260c4c6898f0d0e2f9403a8077079e44c441488230f92426448b86990ba249044bc86230b1d2f9603980710086011403a80770b5216e49d18968922f14fc4c6868700820114289847f0cba245a582c4b1250212da479c53f0a2e055486a815b11e5258601f80431ac923a60e193b68a7f23a443d88e912c214fc243886310d213cc3368c37110221dc61f8687243a449c58292c48a7f01040228c4712c223a429f8869096a1a1434c869510de220430686cf10521f245f2886309e61a949578876988f14fc4b0807300ee2f94287453f92c201cc0208043008a01dc61b8c470a7e121c28784b1189224d449090e70fa620b48c9895f1fea1492624cc37188e14fc24388e90086312c489912711ea3fd46244c4b986e311c625853f08fe011434388e9008631242c38603258d14fe6258c37188e23a40208045096a13c443d885d10d21a1c29f8876989730dc62388e90d32312643d885d10d221bc306919310561f5ca678876988f23a44404c458e1e444261fc6030c1a181ca1d89589273120494e48e9803600640b088e91272522461ec041008a01cc29d80770a1e12c403881af0d9a14941f0801b00e604a401f8041034e34f46aa853b003e01dc0ac8e831d163a3c0cc85311b36106c9868e87187712fc99048e991d2470c00d801902c123a649c896100e601c40d786cd00360064474815f02ae0c8461d8333187a19d43e54c3d8d3a258403980410036011403b84b50a1e1abc8ee931526d930ee020803f20a124e649c8961186e253a4b0c041008a1f2c89986690cea30942a384b4927301cc0388041007e006c03b853b035e30dc4c481a71876143c094893909e638846ac8ed51cca05c40cc8e8b12c2371261dc1a700e601c429d81af0036006403b8be5124605844be847b08a605647444c3780e6010402280770d2a1f2c33a86af0a1e12d261ad07b0bc2407a618c61322ad30be0c98e68985b151c37e4c2b8d0212da612c041008a308e3348675096d30867418dc11cc5214e0ad815910a5307e052815b1a9d30666988e1b02da383a60ac13b1c6d2e6611e8890964323ac30c88f0960b01d403b85a90b7249044aa893d120925ce3068615113d25be34392c492c3006c8fb495d8aca418c3ae90fc927b010c022861b0b9e160a48bd1830969240615286be9087010402285050961186634986188f8b0a34177951c8f2b1a7414694528f23015402885ff0be609d23acc0e316090ed61da94be8e4f00dc02492ec8e2b081416b46b9892a1294341456d8b72189430686a1218220e49b2906d0fd24ab2231c4630009140e2aa81ae88c70d8c3358462897b19cc33e84eb076e3962230c149035d0e16663800483a3052498c4063868e30ca030c0630192001406980cd00c2074497d8c15070a54f461b8c2108c230b41aa858b097a30642818c1b01f2061c2b6838324c248d22b6c461185a12fc61a8c3108661534a474503a73230d225ec0d303a2018497d8385186e033460a953d18421184616858b0a06014498084bc8a0700142b4856b008625542b98c1e897b034c0e88c1b00c2548c0e880d300c2033460a953d1842307c00292fb070a30dc2b98461185a162c2b4856b1856062c50c41d1819a07446254461885e1182231c67d096d11862b5856d24ad0e161e2952887030d541bf41d1aa760182058c7590239018606c80db187e308c667808b25fa3342002ccf5000a126c6884047874e433a002d4cd000a07b40308461008d01864b7800503da074467a8d1118f2483405885690ade15b41c081fb00c210241bb83b5070a0b3c0e78c55197632d46388cb70a7a03dc0c7955480c300141c2896f000a0e040fd81d103da07fc25e8061059e118a25ec5690ade073c65744638ad6) (ReplayFast.packedGroup 6 0x20ac3eb88630c0e1894021804507c64e8c34c85a90ffa193442e827b10e622621f1c7ed07c61ff4425893510e7199c431485d90c6189400094f71161212e4118fc12906218a1f1c8231f8220ac3eb87e910c6181c31280010d3a22ac46988dd0b7249fc02e864d0c960f8c1248bf08fdb208c84c80010e96212c431882321321d2c31294f70eca220434c866d0cd220ac3f9876129322264282885d29a6149c272837910f621bc3f68872910320ac3b088630c4a00043fe94f71162526444c486390c6228a418c2211061218e3e28881000222f4431830510461a847e082ff10ed2206343868f11b9218e00088bd008623847f888ed1e06236240ac04100861a7419590128fb7229c30c889e8f47189432647578d1a44c229fc62523010a26020803f008a392c6c481711d55000601f804305121e8c3ed80010d3a1a6429f889b12ca070c3ab88f1062e02941998d608a7f000434c869d0fb61e8c144803f00861d5c199853f11d623a4464453f8fb643b414440018f4600043e288e30fb614fc478875780360064450453f8a7e0c5c3e68880800300043ab8289160a14fa000c0010ffa011402185a927461e8c3ab8289102a449c48b4815808a010c2d493a30eae24a42d6924112591ff60208045090e141425a47db914614fc14487570f46520c82588a68f471d5c000853f0082011430c851f096213c43d188a32412227a3d1c0010a7e1d5c14480450082147c258915d0c32473c27883cf0f461894904841f12511e8e4ac88d9038602944b047578512000429f8041008a1e8c28f89890eae24d42438505096a1a14898882321321d2c43d47a38002210c49a82890a7e1d5e18286678c4a53da144c001008200fc021804500ea01dc14489091fea1474333895e8513000429f8043008a01d403b82890ae2240c30c93a30d32242c2e78c3f17f21c2447c94d311e91bb63508041008a12c442184f111f21d5c35e4571808200fc01a801f0086011403a80771fea147425884111086112c2a684670ba225641ca8d972a1a3ed472a8f8f1f3604d406985c322c90a260008041007e010c022807500ee15c4144851d0ccf12c4208854d0ba21ff47da42898d12159429f86a1014e13c42828289102a4abc483428991f214fc7e087a30902130c86d866702362414144904c814f1a2402080450962147c4858bf90c1a1b3c47c87091056121c47a87f3096a534c2938669120a544427240018a7e0104022807500ee000405385710fb61a2437688fd122616a42e68895122a242c5ce8bef11ea24648ed94e11052070c3e488cb20461a74431491980e601dc4b9491580021bb403a8077014e15c448988950b9a16a447e87db0d1214fc3508073008201143668695122a246425a8bef0a1e422447a49158d4211fc243900b11f22054811491380021bb447e80a70fb61a2429f86a10082011492089050b5a436c41b8b9d0f92242c35e90230d2a13c4431d0f711f1207602591488fe3174423e8753807e01146cc8f9107ce3ea2376c0a70fb614fc376875309e248244a347538d1214fc3a989150fe244c45fc8823124e3f0484490db12851fc629f8041008a0f3c350894f0d2a12d423f8681090e249c20f900b0c5620549e889428ea7010402283cf0c621d9420f894f103a249a376c3cf014e183c3ed853f0fe21bb43a984f109e6218c5f78839106a20ec3d483db0e1a3f4c28b816d1fa1218e02080451246244c40ec69521ed1d4e376853f014e1f6c431891d1fb63ffc5f746ed8dda1fc405387db0d1214fc35085710082011403a80770ea616a42e6881d0d7a1afc27882e112f2505425a49798a7e1a8434093d0903b14fc3ed86a1014e01cc020804500ee207440a87e92016028423f889b096a25ce844850e8ea71bb429f80a70fb6218c3f8875321fe1f4c41d90db248214fc3738be28ea714fc3ed86a1014e1b9c23f848124821d4c48c893fa1b62f8a48cc839106e1fa43e489188ea71f6c053853f0dce1d4a48cc6890082011405086bd09e212d444dc69d0d2a238a44bd0d5052a42240f486b509711bb629f87db0d42006c00c88970fa620ec376889b112622860b090d4913714fc19c8844912f0f3c28b81591089218e30786250b7224623f8c53f014e1f6c3448765224a412c86d87f1112e228484488988fe314fc60788170fb61a8482590db0eca1fc448d92412a1616a458247f1814e14fc8d281550fb61a2482590db224a1fc4431889b063e1f348448872913714fc86d908913ad218e366800104521da4337852511e51fc661e88628fb7029c000853f05ee24243ed89890d1a464c4118fc10fe21134490912521b624d484489708fe314fc00080a705ee1f6c4c48909232620b4386882321321a3430787df14be478c2a1818b10f51f6e00089090a7e0bdc34a83cf060a189422b841f126a121c3f887db0fb20f6c7e090ff0467197486040a7814e000429f8071007e010c022807711360bdc4af89090d32161c301830508fa08cc452489b8a7e25cc49f8619129e251c3438c37113525ce29f80a7000201c4021804500ee25cc30c86990b0e180c23e8979121622544838687186f476c480c901104525e601f8043008a25e4582897d0467189422b8d8d1e1e3e1c681864b07ca08cc9ea4b058d4201040228687238220a441187c921321af427884b508fe))) (q (q (ReplayFast.packedGroup 6 0x1bb619886ec8ebf05dc0b58d428eaf0a843b646ed862a006a2b8c5b90ebd006e1f2825b007e006c00c911902ce15c44648891183e232a2b8c01b07ca096c00c8167223215c4366803f00862c844738893038602944298d408ae3186414586ed0eae15c448147578dda0a2c021815b0ae222540e18e968ddb0004110821d111915c60ad94dd06050f9601a83e52232243a1f2c03507ca239430c8967007e010c45481c3014a35aa033c3e100ce1864038807500ee16e43f843e5806a2634033861912ce01c403a80772522174423e8983121e16e43a942fd8432070c1918fe484731a7494c40678c32019c01a807500e601c403b89692232240c2e8895912be000445a803f050e227c11c827b014a25542d88d6e80cf1864000807500ee019c46085d105fa446445742fd800222f42dc803f0a3e364c052888c80cf019c01a85650a762e34302862922324c9c4848315079e4f744524067806a44640338983264e473c2dc831511ca1d7c454406780ea01dc30c85d1000201c41438067120e225428f85b904f63d1a033c01b0032096c0b3807500ee18642e880671126228c0ad85b90a3e3ada033c25b0c3200040388019003e01dc052869507121ff428f8c25239e179487286fd01860e548bb89610386019a150c5b90b5a25aa11cc619003e01dc95086370d5a4624294839522ed00d601a88a505fa1f1415083e50ede08e40e186ed0ead0f9646c827b11210a863b787c500e2000403a8287007e010c15088911dfa35c411e8f37065a0f9446585231e250a8601a88a505fa1dbc3e2823900e2000403a828700863a1211cc071000201d41438619008200fc0218959113e234c13d8efd1c6a35c43ed82a51e6e3ccc1a181771d8500d601a876f0ae20cb403a80770c32174435087c505fa18cc000807100860a1c11c82a1113e234c3f683231de51fb62b8876f05fa18cc3e286a100ea01dc30c85d1065a00d40388001050e08e415088d3113e3cdc3edc041007e08f41538d2e854300fc02186890c0a16e477d88071ade3cd41508b98847301c40008075050e1dbc3e2861905fa010c4ac88d91146070c77a833b10ed00d63b78571065a01d403b86190ba21f1417e803f0086011401a895911b2228c0e188770676387411c8d62806b1dbc2b8832d00ea01dc30c85d10f8a0bf401a827b0fb622443f6833b10891fb62dc86890d42010c02293cb1c3a0a84785457180ea01dc3b786190ba21a843e282fd006a010402188570fda09ec3ed889311221a242dc83370ae24f2415082a31c55215e35082fd11da2364425c3190ae11fb63e282fd006a00040388075050e1fb43ed950f11251fb603a80770ede18642e882fd006a1fb459088d3066e51c23f6c0430b7249e477d8337038623223b7c7ed0ede0004038804300ea0a1c77e47ed806a25f43f682fc8edf00d44be82fd0fda1dba40ac1711d311dbe01a897d05fa18cc0208043008a262435088151c6a1dbc45387c511c61a2c15281c3100e2594418c5a927452056000807100ea0a1a3f6c27b114d1dbe01a897d0c16229a3abc0431e0a0cb401f80431ad60104716801b003205c40b38e968ddb00fc02182348ae30a2c91343e585fa086431988c928060cdc870875c85fb0bf40008035118a0cc43ca82fd800222ac01a88c50c3222d417e81c311190bf60008035118a2234000803f00860bf495293b7115d0bf6000801b0032010c19688ad02ce056c74b428980860114a0d42499fe249d4a4c40a7866e20c201ac00104920bf44118fc1006a22bc48486a105fe215a01ac2fd1046426401a80a70e9621a2053c0a705fa208c7e0886321325414a4188ee814f0bf44118fc110c61fb4431804300ea01dc7fa80450ba20f9401a952f090e029c17e882b0fae181c03980710036006490381af02c2127488482890ae63ebca5d853d1dd90f960218ff505fa208c84c874b10dd0bf6124886324ee464c34382fc86030c0493b42fd808624247fa895e849300d4431860700e200fc021807707c211f417e84571e1e3634124882b23821b5411e88a4849301c403b803510c60f8423e803f05fa115c6c680451f0e0f940218f0f1a0618942b8860700021f5c3f3864b0ca216a42b993a312be22d4124805c8ae3115c30380010086011441c88350fae42e432586510eae16a49d188b504f6227a17ec0350dce0bf443183e38d0e240493b40a7806a218c039807100ea01dc05383e108fa23cc34c85d10ea615c41f182f68ae3115c7d240a7806a029c43188f312121a1434e8699119615b448143e38b722502053c07100ee00d4022803f082211ec20d80431fea0104258807300ea143c2e884bb014e3ed47c8902d26423e72053c76f006b010401f8035003e010c022807500ee0f8c05387fd0ae212c43768ff50822174422584670a9a54341ca8fb51e2a365c72a8f8f026a3e6c0fd80d322c91bb602080450ae212c427883e310c6189402189090d0e1bb490485a92746240a2b8c0a70ffa0f8c43186070c4a147447c8f2d0d5243240ad832711ce205446540a787c61a642b8851d093a242405389028ae31a741f1886300820114258884309e2212c2b888dd1fe222922b8c699241215c4481484b90c6208c7e087eda906218c312906912690f8e43183e30fda1a1493b47ed87c6218c31294f70ffa44c4343893487c7) (ReplayFast.packedGroup 6 0x6246d7462f83b21dbc3f6886d11fe252402880570c5e1e449cb47f18d66509a317c055116618bc84089448c5f0cec3048625079e159c31788390fce086444e41d98ede0f5c8a0805700a2110c31c86210f8a103c1b193970fda106c0ec887110f221d443e90f124fd076625d81d90fe2230c45b87fda90643bc93f47f180de01b42e6811110721fa43f8895724fe25d23f8c11110721f5c3f980510d4e1ff43f889628ffb18142d5905d0c9a093c6fe47f18b623eca0ecc06f00da173402b805500a2014c45f8be312b60c1419d85ad1f2e37f47d18f291cf2485c1d180d103b204c490f47ed9116254c3edc06b00d2014402981af21e6069c6e347c58bca17ac22147af8cd219b427547ad8322063c6d8476f80d601a40d785350ede015c02887959ec621823b7c05100a61d5e7008e671cf91d4e1e083750b99037e23391390882037c926464f887a10dc30042c58d3a0b12166c145020e0b3230cc827087a4dda2c7c001209242a22c2c0e508f505fe146817e8b0700045a7417f8d6e05fa1bfd09f0a1d02de6ba8d990d76363a007c7230f4202dc007837e884b0d541d0836887d300dc0658704879b034c06d8d8c872b51ac299436d8d960a3c96942eb8d6e14d427242ad80fa01ec2e742a98d4a189c1be85b10b1a1ebc21142a785ae2d8416d42a1807200dc69542538d4a13cc957424b8c4e1f5c3d8844f230d09261e686270845091e0f883af027e037402d40bd85d64d1c091407788ae444484c87d91fd501d6305821904f608fa039c317043a0a2c0e186910c2220ac41488230ec21ddc7fc8243055a05c418140719c8605dc6c0404587560d92021c133023d010611580bd013900fe22b844f168900d63c390e30fa620bc8598518803f08a4137401d8002014c86240018f8a000200dc52b072900663b0882b0da9000601a801f003600040208043007e1ecc03b801d00e2006446288b90c0e23043518e570b1e3c5a00ec043008a16149dd8582803301dc00e8075000200d43d981eb00e6006203bc0350f6601d403b85ce80e73dfc12a8f2a80e300d43d9803f0eae25c42d5895e8033006403880010492030c6f6801d00ea000401a87b303d6006403882490186007c02080431bae37446d2824d054e0a946ef8de90682379201fc073007e256401a87b305420c12039c03f00e6256201fc03f120e00d403a80770f6624f2039c01b12fa007ca7081c3114500fe124803f123a01c403b83e108ee00d403a87b3123624842e785b10ea500fe038807704920f8423b8001007e010c03a8073117a113c143919d111901ce03986170432092c1e68035003e006c123844f12fa3fc4415836d231225aa123c071000201d4143807704920f8423b8019018600fc154827b048e08dc1298d228553185c10c8071000201d41438635079a01dc12483e108ee007c00d8041008638c477b8ccd05520a9c7e49401100a20ac32886d112f9092e038800100ea0a1c31a83cd00ee09241f08477003e010402180450c32092c12980730432109479e8e311dee3334153940110560fa2039c01b114601cc4534619806a007c00d844f089a25f445189470d1e0c94294914d12610fa6021807100ee09241f084771dee007c0208e310552333400d804507d225747e488050da225f44b288310c9d10960218251046e3c1a129c03f1ada09446c1424b80e2000403a82870c6a0f3403b824907c211dc00c80c3003e006c020803f008601146f88d231b9a367c6ee842707d208dc15382a90f5a47ac4534247803625f400f868f0c6a01c403b824907c211dc00c80010186010c65c8dcd226220aca1482531e0d01ce304801f0d1e1b3c22786090c6a0f34038807704920f8423b803500320004061801d00ea20ac41187b10fae194432585a900e61094621837928da204412381eb1ba901ce227860904a2092c675946c806b092400f801b006a263c4c189250d1e01cc4a88453003600d44c786070002231c314927710561f5c30c8650851317fc2094073806a260c1248925003e0a2441588290f621f2403946ed84f64f1a039c01b006a263c3478001118e01cc038807500ee1bb428e890f089e46fc44446ed806a010402288430962263449d84f117ca1a9435e4289806a260c00d898f24e2007a124c03512f6260c00f86ed04922544454801b006a263c3038001118e18a47f893b51056259c3eb86510c9a115c2d48289121d1bb601a8001118e186613d88a88493006c01a897b131e0004463801f00e601c401f804500ea01dc124890f08ce0f5c20988a90c360c9410c8ff1276625a2124c03512f6260c00f801b006a263c00088c7049222a21f2c45306fa3e4a00fc01f07ca00d4472929b109e00640008071017e234446c88ab00ee11ec9b388cc803f0f9401a88e52902007a1f2c0350d62239200fc8cf000222ac01a88e500e2006400f807721ca030c46687b3072a213c88588d680cf1ac4875401b8dda1e543b783e504b6232446e861911a6006c88c88cb00ce294200dc6ed0f2a006a3b7c6ed07ca1864000807100320074021804500ea01dc3b78f051ed21ac42e887b31ece1bdc7ba81eb0c7a15cc79180c3116a09546f5476f8ede00fc02182a702fa35aa3b7c6ed0c32010401f8043008a01d403b8e4b1c5a34ec721823d0ba2395c2b9889e8edb3cdc6b8823d1df9)) (q (ReplayFast.packedGroup 6 0x2c7a546d093118b0a5446247ff94ba05ec3ff4a87860a115c2298b7894fb1acc2754a6da3ca53c246cd15911264b9c46c4a6b82e605d46954a5d9aa63062529ce5b1d0606346db424f849e065c0c581951b55093e6108189030e36b2005c24f0015293e0b6816b1a7525965278965030e36c2527ce8f12ca372251ec133242122a66f084211e811db60fc81fd1df908d63b682351151205640a8d7094270dac01947ab88a6189c1e884230f5649da4cec0e9179d263e2d892b887d718243eb87a907d65314325498d8d3a15ac35a92368b07053c077858293131a74a2a49838c2a447a4bec4870a0e12d24bdc0fd23f50a8e09880f70546044a0dbc1b7039925e63378681095d25d609c813d027e38624b9c5f10bf6110a04cc093013209c24b8c0e1261a10ec9ed496b80ae0eec649489b91364f324b4c3ff274915f62be903a92cf49ac9654965831230ba4b1c07f292125863b58a6c8237046c6e38187031a36ea4afc16b1ca925760ad89d892b3056c4ef495581c602124a9c15902b627524a8cd371ae60a946b3494f81c2038c1a8494987ae18e4221494780a6251602a82d68fb31f642a046458fa21f543d4876121c60fb4a018645251d250e02a82090109250672a816b1dd524f6468883521b500563d483db0e1a005249dc48129e924d631486270c462b2a498c0e3069d24b60be817b1c4924a6236846b0109249e2f585e500a2015c2244925a4be3e9a491cad3089e2b22490cd7d1c7e05dc767491d809603dc8a4491b847a15cc387491980fa020c143403f807e2cd42298b30922f05644c949159d323abc3248ebc8bc70c742f149138bda1794a9b490f82b60962452c15b1149242e99c933b02cd178e10e86170bc5242628983cf0a2a05644e748d19fd20f6c0ad93ab0a2a1784468470f8e1e29744878a9512162672387c90f152a1c3c5499093239617e41148155147a18cc4848bdf14f92426487825915291c3e4878a9512121c3a00ac3cf0c12115c00a851685230a440e7490f847628f435886e70f661bdc5478a8d0bea18844878a5d0ae241bc8c58a93062a293c8f9868f25aa20ac3f987d7152216c4a0f85c91efe0934326490f8f662a34547823b152217242d88a3d133a0cd47bf40b1864254143e9882d0161242e19c81591772086c3e68a93062a4a949dc8a6a904b150c41286d4921320d41ed874b1339241e34184af06c60012387c99d0222436c51e827515191b8691f85e52a3515c6197825b0ae22fdc1969327254a2f7c58c8b03165a2c4403b8b288c1f0f3c22b8159034e1c3c28b4571a2560a7c12d8bf7065a15c46009327254a2f7c5f08b951796241c03b94ae8ae31b84291832d1fbe183c12d85710c1e070c483c29f212608b40e9832d0c1e4aa49db460f8dc2096c54a8565065a424c8e58fdf042e055452289070a4629cc30783cf27c618a454f490797ee12045ef8a828ae32e545d08ba5158e0c8c2b842758c7608a40f490d5112e43640498274920b02048d149039a760f9c72749018c12115ca6448ff8c26415488848fd8c561d9a47cd00b104523d6a5184b291e70adc0e648f185720d7a477c0e1261500562a1816d28450026004801500ca1e3c1b448a5a30a23b22bbc6530cba2292058c6d50da6174c32990c8802308042bb400d851a0b02005c1f100221c8405a800b001a02c2091c18f024523b641d88eba9f2465418248e9827e4c4a473c3cf259244c2467c4871161232e1019420891b1a5425a41e78d6a18e4a139081072625fc0f38209116219ec24683df231a11241e280e5012e498c30d85d0916325fc840820903ce0e4c35a8639284e232c27294a5024e051c45888cf08910066309832900323f92472c27b27d5238e08c802d03990d86457836091c3181c902947e91bb0ef423b48d9853a22c246bc68f2299234e190819a91a3199418141c5832a04c444f934703890006000909c81f7000407d48cf8002294a466c001201d190e0008642919700048ff48c98002524a463c00124592316000943088df000423748c38002405a149c00105252306000901c917f00048c848bd8002488a45cc00124151236000848c916f000489a48b580024412459c001209d1f9600087e49163000484243d980020f62457c001211522b6000902a80670004019408580020212455c6cb02c522a66c082371e09229e3649456914b44b428a48a38c7e18dc0f5465f8476197a450d0d303320644735489f8262047244ed1ab1137121c93348578c52215a1bfc15106fd0596354816491330cd45f4419d866a067244ac605281d0926227824891271b2c8cd4891828606ba446c14326310d762f9835c911715bc57348818c66406237dc62d0df51dd634391d48eb30c5c3ba438187420e02020c3df0081120e132875887a7120c1e9487b8d624db243bc28d142521ce3128acc90df032ca754869853250ca431c69d23310b0634e82c0858f1a74163485d8506077c13648578c164a8a429c62729711dd63488774909f0f149c64845807a4592421c2bd25d520c608392ee905f1a7498b47ed9dd63df40c88e008fb72a1c41c476f8c3a40d20ecc05100ae1dbc22081d90a6518be81f86b883b31fb402880570ede1f140ec862f10fa216435087db259a22123edd04b21b61ba443a86210fe118be3ed862e900f39ec0c98dfe900b) (q (ReplayFast.packedGroup 6 0xdfa678c76d1ebd33b6736818f1e7530be61785470a9e511a653c18d19b530be65387b324ba33b40a9850f077e096c2928c9318461f2c6174ced8ebe1ecc9928083186d33ae0bb8d7085370a6c0194cdfa7260d4266ec18d1855334e7708ccd9b1a05dc727475fa8d6334c2a3854d0a9e14ac3af8cdd2452333266ed3cd0f66336412787b3225e336e2e08fb299b30f1c2e7820f26bd334ea35854f0a8e31ea668c6491f0d333e0b581791d4d0c7e4e58991063e26fa645c3d7272d31e66458f4c98b331d448a8c7902d63162666c4a308212c6606c8b18999705c40b98d80998f4fbc61186f6998b1ecc61b4cbf9c2a05f46a646c58ce60fe43624cbd82ee353a65dce571dda05ac75e4cb99ebe3d347d48f9d1f2239fc09880dd108932d6097813b1cdd32c673f8e6d0c9239da645cf1d0b163d02634c5e5296d31562f985e501de039c62a400b9e863c9c7aa8e77001637e2547c2a5151d002e067800a98ab31a48de475f9916151c24e875f18a9323e6fc8eaf032639da645d46b0a9e1d7c6454807900e3ae2645cee91ee205bc75c4c558a4a43a47f047ef82de05ac720475f9962142c2a7852b0ebe4f3424a849f094a128c3f7814d27e231547f68cb51916323c1274cb5a7460af410588e2991717047738c8b1d6d26264c48e931cd6065476b4cb18ebe0534287917b01064f343f78341186d322e0b68d928fdf329c645854f0a8e324c1e387ee995f129435c4c959ae236643248d8c99171d7c65380831916129436486b10d7130de11d8c368ebf1d7c64a8547195d26264c48ea9031e397a4c4c18b22e11d7e64a854709361b241398083194e322c65886db0a6218f49f9849d196a12443af8bf324ba161c3569025131206e23afc75f18e932de3d9925c996b32542a3909f1959328e6518e34996332542a38524992b32541a293f114b932be11d8c2e84c710dc1314cad8a9e492a653c3c30a9a241428747ef8f661fbc1a84ca39cae19247274189831237ba64acc950a9e153428587b306a21fbc6494c9584e632343d9925d19273e947a486491f65323e4aa8283104d32361e1847c991715ac2b48df50219320e10781b898b338d43248e56900b3b84727816b1d5d046e62c811b100a371a52eca5d1dd131ee7298ee902d63ae263cc91518ea05ac7274c779c6a05ac74c4c75a0523b0a158c2b1037131ce31189d698e30f5c8a04c6fa1be49f2005c13100150a262f6828898af09c402c828898a33fd4628914098370a3ca73475f8ebe30843248c1a98a34bac1ae4b9d98a22e7260dcc1b18de38523afcc570ebe05b46974c6f82ee3532610cc2118de34cc0b68e1098df05ac0bb8d4698433a246ab817118410a46148903898d3126c9264a1387b2284c1b0429185220afa631d2eb03720b62630c1731d19317e149903898572f94615844f13e5316608d8e5c94d706d44514a5da1ea384c0b68d348fff1ffc52e8a6b1a7e382a62bc75f1c1931469fb8d7f02ee3902041c08324b515165fa8b8d0c0e151436a4c1b82d605b469c4c179b723074a958c1702d6306a624cc490b811ae662886b898ab1b242b586ad204a31461598c46989f084c4aa4c4b91420b5a5ceced11c4e05f46ae4b918b7216c45c845c3973a170a624c1a71719311e0a690448d8b0fdc61146c38d86194c362458f851a0b1214bc2970b1d310e4c9831b13492a1e54382f686c30d840194a718c0e182c5384bff8c0e4acc6214bf597fe4fe45fa4c438d1e4b5261fc08303a916ee1e390c685970b2c34185f90b7530f626582732059170e2e18e0502623862615cbe513c92be657e845315f12fce1e385d1270a01fc1dc4a1d86c600141ac917e943339340bb8d8a807700e401d80371a5917066158a1d0b6228621dcc3b9222516ee138907c8b6716ec2e085b317e5306660c81f904023c42127c24f179530ae2dc94fe982b19bc61545bd8b9230542de8ec6986f1ac41534c2f9232258c2874c258b9e1724107943c973b04d45ce4c219c3e127c76e4c1f83f2080477d43e987d21c7c9154c199dfe07ec7ac4c1583f2080475f48a180aa0814042418d914237bc76b818d1ce5303e09b81391ead300606b80cb1bf12fc64ba8c1497d3035c06d8d5e879b0f3406b8d5e971b2e3417b46198f961be437b85e50c312e6606d8b988b8704dc09a812d1cc116f62e185bd0b6a2fca4aac05112a9294e02a8084849f093c5298191031e36a25f0cbe11f520e9c7c94be187620e8c7ce4bdf8416084415f4b4f969e36fc0658d5097b72f6c5f08bde97cb115c22989e097c3035c0688d1c97bf355c0658dc297b7034c06d80cd1a452f3e083823897973a4c6e581931cd52ee672f8e771b664d6473a4b9d827604bc7034b99819a37e25c6c5b117b52d86105821105892d3e06980cd1a3d2d161e3850e9643181c3439534958b42bc346921481e702ec0794ac19d5e3b840c38e7692472b044918ac495330ffc99845ab8b7216ac54c4b19819e035468e4b1181ee0482023c04f008d2c16075847c838b03e40e24ae7897e24ba569c5fb0bd21b1c292849b23792b3636485329597179c2fb8412959322ac44d4ac79ab205d474542b58d3a0ad43414a95952a2b1c0ff81f11e3d2b1e54a8f1903ea3cc254ac1f3040207f478d4a939e4207c479942ed83f20bb2548c54908022412547c12d2622) (ReplayFast.packedGroup 6 0x3c4225831509e21274284849f1142348c840912f1a79022e0c382e3052e04341e1808b11aa15a42b5856f0662074c68d94050b550b8e0458187052e04341e1849f11aa10542b4856b062a13c468d8c3909b6151214bc08b030e126c33585e70ad631da0c3c08b0936121c24e8bb9030e0d0c51b91b5055a0b8c35987f70a4a127451b8ad30d0601a4aa58151222e126c62a82890c360a5a6a8c4571a750936792824d04a23762392c77d0e4934ce7248d8702e23aa240ac8151c69347668e8d33032a065c6d94d339b7a066472f4d1d9bde39cc0c98ea8882717a42fd841299d70e4c4a44bb98116126c243849d030e0d4491e93af0d661fdc1778bb8991b1acc3fb4bb9a8b60cca3fbc6c70db60cc4a2886828b7b16f438f87331772047c3fb80f91c2d2c961aa83a1070521160bb8d748f1b33ac71a475787ce353a0c3cd330a12445c0c342a18a8a3bb20c3c4870116127469983c311aa0a84646847301ca25fc3ab878d030e34c426687ec830f34745928c49030d1e36045849f0b82211477647578936451429242a18116126c243849d1a660f0c24f88d5225e1e341508d31099a135435987571ac90a860458d330786235424f82a1099e293a68ec4cf0fd9293e5278eea854334cc1e1808b0896235424f912f0a46126c3c68d1d062a13c425d82a1092a132c29a91791a7b354465d4d1d862a13c44bf8d511a011e3689783e109763474217897f108a1e32150ca4f054234f2699c08b1a6633ec26684c72a96127424f8d3118b134ce0458c9519f61334263849d093e34c46518d0b82e224525e5d4c314612a563fb800f0e711e3663a8d1d083634b21b3c04f0e22019438c878d06cd0b260fd8201152a0b247784b059b1205dc725436786aa0d9c1c142a18542012c6af8e291dda3b0c76c812d0fee07fc06a90a6830f061c6b08bca811734440454405899633f2045c08b160a0f1c6b18487080a22ac51b91b5055a0b8c35986991a1634cc341440581162c1451b82ad0d662c14aa584050105358e8b191b50ba12c167d884cd098e022c58284cd080a31ea66dcc99195631fc9108c4c960b34c41a88699247910166898cae8117358caa5808b099e3ec2045c40519f610146b1850701d6494c582808b12fe44bc9f0849519b510166b18507192603ac9298b05080a10c46898d2e9acb17047da4ac9994e2b24a234d639926358c28491169ac714246538163065640cca234d61886634726aec10323f5355e88c869508e6355c6464d598e522c463998b109a4731dc4a19080998f4884701444987ae128c6348d23195e13342688cc70891355e36e80e5201935567bd8e7b033237fa6a9c8c705b53546624854497e304d45f84ad38aaa2b4a562c60d15890bb609b82ec824704bc09148e58c1623926a6c1432a7d351e30394ca9a870bc438a4d41825a499260fc52b28152c460968b1094d707f460f48f382925532345c20d11e5080e1018a6a800704cc001456d8d1615b269fc6232029232635988c89a772ec42278b8e9a6b365c11b8f149a670a341994d319a16058a697d333015134b676d93211db1022e04580a89a571b1caa086b89a4b44640574d238bd217ec20b43598d2a458c36e84b706b217941da843e9a3f03bc23d4a8f9c9e3c3c7aa8a8f1ced340e72a8d031eb93476072948e9a171b2c8f34cd19f22334479f4d03854a3c5267dcfa724923d2a67cc64128f24e5a67bc69924dd2e4603d81ce963b2e4458e4cf59c5e416c3d14cc7a4d2331a678c0db019a37da630ccf118c2388c0b78e1298c333c40bc8c6099e338f4766816b1d41336675a8e5102d63b92663cd911d6a05b47724cbda31e1da24dfc3d70f8a103a0ddc0550376284a4d4d2730ca1260e4e68991139626fc4c189a885230a440ea4cb99b4234940b88dba861f463c1874187830e3baa656c0e522c1061e75d81871cf9329e7748d9502da3ae258ecb1d1725323e6788cb898ef0f1c2bf85c891bb0ffc46e4c3d878e3fb2617cc771d85002e647800a8037006c92145ab8b561c3a5f9c9fd13f640144fb4be981aa035c7a1407180e23b4a5e2ccf718e92d3e7b08a4f949e32f470b4b19932a0c744e7496596322d3a3afc17b02f234ea2dec135025e382224ac9651d75020e75c8e5302e2365200dd5570d621d7c00d84950106218c0b143bf978a3b4a041c01b25c61d7a00dc08324d21d7c041808d0036151c13980a880371d7c1df808308c616f466c86ad003647ea5a3c1b70c01006e1e386c9005e48ec34c8bf3003633e22dec3bf0ebe020c91887b305590efe3af8083077e151c139910c877f0efc2a6875f010602348878c92877f020c3af93e10b7a44bc3af93250f66331c1df8cad194d16f63af82732462020e6178c3d0ebe2d1c0499399185e0f849928d030a8e14c40b193bd04e6020c67a863d087644bc24d80bf10220a248d881cf196e09bc1a085c30b7a21166248cfb1b3116f62de8ee11db63b645f488449a071d7c5a39399185e10441df8cad288d32de11d81ea968f30bc5a38c3d8f6633625a3cb470a561d7c12b933f0a8e33d49928c3d1022329a61ed12f185d2d1e65b875f185e46dc2988257168e0f0c8978c3d22f233d4992818d0b8234066cc8eed19f705dc72b4b478c7a110c3d98b4699f30f1c9c24c2f985e058c3af4cf7992a05dc6514cf58a9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ee1ba8699101d32d610382de814316e4050453f8a7e0bda657c68f0391092e304824a991b06f47fa416585160592645c15b20ad31de24094a6920f19cc4834c658d6a07a4a394c558b622c8229fc6870a7d313e34392c12365312e625816f02e6389a625ce1502f23a423f7cea50fde3b42621c14d077130f6167826c9843316c64e4c179c863b4c0b58ea68ba7174c36a4be5893e3ec24a0c9411d7524865f2892097e71e3476146198c323dc25f2c92d1ab605e469b4bb9893e3dc248ac91518ea05b464a4a6b9d3a38ec0b88d76859329ac1648f0103ee3cc25c6c2f7171a49525c5c40d1a5d2d366518d0b19292ce67bd8e7b1eb63d240e28eb8962f1da41994af381964842569c6b106960b64102865e94333b8c50c8eb2959707cc0fe8f1c859307fc1644a8f800a0d8c565448989124252483c66b0cfe19f44834a89841a0732543c08100f211ea078cbe501e1255e2b48699247524964928eea89931324775431f92ae0c7a528c3c11285293e06a80cf1a4129363038b8a948f3a4c6e581971dad28660b68d8e92bf3df40c78e7c92af310c18b832513b925560ad8ea08fb716e43ed488b91160c9c1948a4c929f0bbca3b800c9247258c1a448d587fa2ce2445ca8906462c5a439c68f05161e021adc35b18c9209e07588272749211610988ad19160a1a413d18f07e91fde7d58e7b097e3e623a6d22f1fdd1cde9c9834e8e2f12fc54a47018cea12ba35ccf711dd205ec6ca46199dd205e472945eb8cd24daa2e1ca5114c20c8c57945b380fa4fb22d5c1e905ad030e09180c28b471a7491b45878c024ccca8a456385e60bc404244e38652291a26acb4d166a199c5ab42598c4a0962268ce471ea20a9478444c79b92066473444b7a4d202b49d280910889128672a8d9702ee3baa224cebb1b2e05c472a42ed8f6630dca6b82d682470bb419c8122880b07fc0fb81f11ddd0d9e0ef82d686b3008c0108161182d0cde028805708810bb64ec8337136d0ac63be82ec8543158c38086d283f7480c6ca412386762ae2078c9e9089a27e2061cb6d145e0cd4575408baa62255a01fc08b007e548c2b4856b062a0d041a2947d0b6603c40618d1081e3001401e85690ad612ec6608ce1195251f468281fb027601845c6845706ce101468b40c38ad630f4278844b0786235492c849f223215a42b584e3054100fe061808b01e2112401f80f101860cb40b186c70d2a133435c808b22324fc41a2849b0b5645144bf84a081e3030c01f80f10246446434a84870a0e1b741ac85e50bd634ac268843e8247030c045911927e20cb41a2849f02c6293a01fc0c3011600fc224803f0562132c26684cf098e030c36380f101160d1436c86db1a621ae4283852309364fc40918811228a1b1c30c824f19ba170450c8ede88931a5428485070996133426784c70d8e0d048b186dd274e17944a3888b05ae168c45b8716856314d401f4283908a38e201fc03f01861a54243850701160d14196911922c64fc414186b71a550a0e25b8377280e297201fd2bb007d048e1098c3d274e1acc2c382b10d0500fe04580c30a464fc424f83450a12141c078832d007e1354091828312aa1122091c49f068a058c4138cdd184100fe07880c30a46127c0458331065a4fc41a286950a12121c283831509de22dc6988c21150e048c01f8af928f6248a2d5c49b0d2a121c2838c3d191a4e9a224c7ed1856334a1c6c38d0065105631281868247354469d845316f9030e0458341068a030c2838509082a4fc40918051129e22dc8b085bc8247106c25d85251dd23dec6ca8dff03224d0c3908ac90e6e048c73d44158116030c2848507068a0d0420a8051129e313c45b897f225e49a48b084a1093e1122250ccbb171a17040d38f60882b030c1eb808b090e0d1407884150b5613342658973088632bc2508c7a8b57030c078841507ae022c1a28441088a13442f894ed195e4e4c63d441587c2022c06184870a0e106c1a280f10976126c24e85ab099e13342658d3112921f146968c3d0afe312420a45ab87ae106c25d8441088a1fb48f084d309a2179461e857f1a6206a62e084148187022c1a2834103524fc42d5894f00a2141c28488b70186024c2dec525194d16ae04581a927e20d1407885ab099a14d43648caf0a4a511a2d5c7ed18563b847d2849f199906a6283808b035201444138509116d13260c58f7c8353141c0458345068203c40d484c7099e133426585ab0d921f2c3d986f7094253b4074828703da082c657824f09e212ec2e18a8f09922fca250d3931a62128420c45ab8a6a06a2264d16d08a611542de946e8353022c1a2834101e2132495d84bb031a3bac7d38f7d1cfa38046788cb502461ccc3a681a908a627f44ff92210a8b181c86544c981164aec0a38053116e21cc269834501e21fb47b189fd13fe346477586071e5a226c4af44159cfe3bb46638ebc830f181c995928481e3142404583c3030e0d040788c4a830f133c7d884d5030e132424e8d30852f19bc16c4187830e022c1a28297029a31ea14bc08b07860a5c07888a101160d0416b4297830e133c2698d5701160f0c0c382d324b203c414b8333082a136e14a8cbc882b1b2c26a8415052a124a20ac3d7082e0b8e2f69076852f051c45084d528e5061e04583c324b2148c04583c324b20fec20082d3068a) (ReplayFast.packedGroup 6 0x364e03c807b11c6446411ac42902c608d4753891782b6245a6adcd93112246d46628d5a9b170c8c18c8a629ab7362c1038d93236a427c4488a371b5a11f429a85331b5e0c546ad81631a3a36840b185cf169a24f26d7c1631b42173c5a683050b862c4a6d6c2072232058c1998d6a9b27362c10386169b1711841a84c258b923094a2492e516c70204471493d97c628bc49e89d8883b19a420e461782c62d3a246c64108622d34061420782c6027c24686c9040e49a46c583331b260d0c3d98dad01d608eca3586b1055a446c37b8c590c4217bc88c8617049e1a54166461793d228444db89a10c2e03c45b14dad9b163496692833297eb118c5fa4baf93b228b44db89f9143608841e88bae9b2712341a891b501ce22446624d8b86960d3c4c1c0e72919081e1af848d1306456c3d9802d01fe08ec10386b105bd2c6e3579101114d260e4798350891b058c29a8533091a46d447980e7291a224490182d1231e0f5c01481cd0b021b1c30e90351636180432082a68b0349a419984291ada33a46738deb1d4e39c47f1840d2666064c3208982891b0d3c1998d6524d2058c6c592f9015e02b49d2802b0052009c048808f18f601ec0e6807d06661b1c299853502c61b6436d8487117a0ab42c08c59091a0c145f184cb099e1a8c9cb824f1b2506a62e481a89b574ebc6b785c886f70dec18241d5836e376c0ea437b940a0dec5164da98b821aec1824105825200b408292a69b4b08549c5437b938e0dec4ec4d5b8876356a6d0c48714f9356e35b8d5b05b529ae2e18a6a917722ec8a74a7d872629f26cfc43b26e1366e21888269b2728bc4db89c7109627626c8c0271aa50b2e255903f05960b7a45ac8b50ed1363e8dd8c168c9319247d0404783ea011a6c5d119066536261a18b4e9b0714942148f709aff10a460b4d7d8a421874a044d7b83f2080478b4b05960a3b626bbcd77293e3a4a6bbc16f02f6353a6bacec91aea3a6a25ec4bd192135d60b68d749aa71adc6a942839aee4e4c1414d79a9d21152141c2831d9135de87c8ec898d74e246af4b1ba8fa31ac58d4ccf999e05cc7494d5f80e21d7e3af8d5f02fa38a24bec487076e0ef4272866912f935ce0b78e169adf0dd434c84b48c9319247d74d6d9ca63ae40b98f70991f0f9c6474c47849a441a252c6c7094a127caa08c4698db31b464c816b195530661268f3b1e3a09546f040bd983239ec7ad8fab017a3eca6b5c429165d35a612688149acf0e941d58f809acb44645254d3981d2359269bc4871a6d12be27583b5095d32fe65f817302ea34e26b2cb8b27e5358e2cf94da988f1334623438386aa0e8498f8382817b1aec05e4d618d764d226adc68109d5355e25e88cc854f1adc1534c8b8d9651125f8c251229d295e19b838d088122e62738057117119b6334866d09d125d66bd8c8b1d41000e0258002903b04bc40e44e389c6355c7cf83ad1f0516662cc82ac89c70ebc6ad413797e225d409b44298852295c2714d519d96354474f4c578832315a09bcec5026e04ec7104d5b87520ec47c44d5787560ecc7c2450183fe14020f3c56b03cd32766138c9c9aa305b46bc4c4b841e07323f7cc4b0fdd2b5e2d885b915ad34f624394ab287134ee25384189a6f0d7c24f84e895fb0ebc02d4af995f22bf2697cea31c7e05c46be4af98a762be48f84d2d895631125c5c0e91715322e0b88e3c98ef38e474d81711ae92cbe5978ea6988b05248224b47a53e083c30d8b4697eb0fdc2584b2f9996390a590c1c30c22090a587c45718891f6680587d8849718dc356824a92df16c493b90611a8d205e811896f102e175494b4af78b520de440889d694930ca452448f984f6061a468c31d11a11f6e3ed948285d30ba459545d38ba6120447c44e38642138a540c015290515de2bb91d694cb3cbc77c82a51c651c869018a4b18f5174e2e990c88bc71c842f1442994ae10a457b4a5786460c641938a64802b20e441a80151075196e32d8329064e295a525c0ad29ca02ba429c48b2515208692782da901700a465d4663a592198a3f3d4f5173d1f3e81091668ea31a1c3478b0c8e430c9c1948a4a8b9718547f882191056208c7f385ca8d7b18544104663a10e46cc7e38a6e8cb72cbc1918aa48cab2c2c1918a788c8f08a486e46458d0e2a8a2f1cb0f06462a022eec83b290516d63438b2d0d1e304a2c6c60b043a056c63b83cf014a1912112c3cf0bc60c741124519a88e4b8c65344c587a20f3c59842418c1609ec10c8240844b195411244c19da636040b68ea688ab36547b8817d1ca511465fa93fa88530c6418e8a54883b19d425a437b8d0e1a9414585dd238d0896330865b0cc61462111cbef0ea246ca0edc5670c0e1a1c2d886a325aa2c8441588290fe61f5c3e4941f0b1a192ca0e86bd03e20dec22a841d027e1c4c3f3871b0442088c0ed40b586fa18b4355856709020f4464587d10f9e1ec43f9838f0852108c429880b0982131432384510b6a4e74a8094350e42089405a45dd9046426441484810bb9006610e80189a571a1c9674d238c0e4b3a246d11906ee1232690c15b1a0a175428b4cdd8902337485e4d0b84f62c8265dc61b1975080e10182c49a0b1b44411909902b6145c28a85e10cca1e02678c37d0491177e34792ce8a33177c28c4cdd8fa65172666c3d120ea439a663c68f1861)) (q (ReplayFast.packedGroup 6 0x47dc14e91588507000402082a705050ac620384b4854f3f7c4b190331abd0a0e020834e84ff03bc8164137864e0ca44c840bd85ae4ba40f54059808235e435c804180020cb41848307017a53a484f91b5068a0d0c0208525277a32ec0e685d1059200ec09b80590f660a0c65b924b28d214c413f86f304de4b7202cc001213e149409b93bd236a53a4183831502aa1b2c29a853304fa0f5c4bf803f192a328c5f48c0f054e0ac40f588930d6e01646a682da856312ec48e8cb109c20b62153cbe109c6129c8174137854e081a020c0bd000201040708a371a9a0d0ca7483071041010605e8343068a46d484f80410f66173c09b82b119260c147ad8fab0d763eca158c343026e427ca7482a7249e1bda09bd09f00020c1c09b4041817a0d0c1a2909f29d2000418383090d963dec7ad82b11f560cfc09f80071ca636547a48dff1f4a00e460081fd04a20ebc86783e917e21f1c20d8453008213f219fd37f1a3e0f5c46a84b08563427c09bd3252496133416d40bd80020c1c09b80fd206640c48fb8161013602f4255835112c608ec36585330a6a40bc44986411522110a05ec137206603f48fb92e320624ef403f81cd025602041a8896304760d7c2998535031a12ec2438a7d0b9e02f210ac305143651044e38a1b13421e6c516420788020fcc6454137a77a000419694470a4a32ec0e9830702aa081c10a8341026e51ac141c6af090e229c69d86f684ff1ecc31e852d07ae110c37b8819083909a68db8442826f149418a815500021b2c299853504fa0a0c24383d7007e04dc8fb939104d24de421d8103080e1ebc25a4137826e334c1e6803b000e33ac2e48d011af60ec462487131c5245441588ec0842b0004196835105c208543d985c9178a0c1400b89c7143626843f08a22842b0c542998535090e09f45e2803f0b6636ac10a9413115a18e435985a7059e29f213ec017138e28b42bb8a2e840f4ef4000832d288e149465d81d305ea4e6420083f3191610c429a8531248e1b9c3d988a3040e17244b2877917e609346808405067e1e2c3b8827f04fa312490743df85ee06341eeca11142a4d1450b43c9a7b204a41a8823b12c50e362e080f28123446404842ed982e333c6b98e2885cb0b9417643779dae39240b58ea884230d8c002821104e50b9617886b105c904160a1810485bf100c23942d3828649ac4b392ef11910a9e2188d1e854700a40e64263a3520f042584211899a124a0d4c72b054503fe26782a681231a548b1916e80f730ac5084041897614da00ec07b00fe48ca000c163000201041a38341044e0004020821106820d1c07480910f6603fc05480af00524ea400e911d133a19a43e5401da4d2058c63085251fea102420185c90352093c00e8395099e137c1e441a98b921fbc2e08d8e81ff0d7c8ad802d01fe0e32048c00101d201041a0834702c614d405480af004e456c630840d01221b1c88e866b1a7219044ce409182c635fa020c001035246d40768891198a02440d4800101da28dc4488345213e46d402081630a6a14cc6b586df223217449bf8da11ad61b7c5978c0d0b8632fc58e8457171902460d4800101da22448da8cc5012108d60ad89da812306a400080ed11220d148da804102c614d4054918f015e0a1c01480910c824ea42c086c7223a18743358600840f446ca44891905a506a60208163169e0d3400080e91a490106000804101da1182020c35f05da0d340208163194e14cc29a848706be0d3419984a514fa1b1c000804102c61b6436d8207050a19042548c25228a12ec20d8d75143203cc5c686bb097a0c14131824f0351081e299835f0002258c08c802f00463642079cd991dda05b475e40419aca0cca005cd51158e05ec0b78d488003058c103800b00023624000800b040e058c3ff948d01de0e5402087b3055a0dda020c06902c61ffc07080ef0a6a03cc36f85b3169a010453540f382c635aa000c00b040e0d7c8ad802f005a008c013848b01fe00041a1823500f60e5435b838d05be14d419986c70d2a12949458d5701e508d6005915b01fe00b41af8235071b0bc41ca86b705cb197c16f4235801600041a1831522b6122c0138023005e0d7c1038533046a1b1c34a84a51aae0b944b5937085cb14cc29a8a7d02c6245449e8d9f049d08d619980018016456c07f802302960d7c10382e5236a427c1ca86b705be000411a86c71a5a4a2211ad15b005a2a2411a42e5840e058c113cd770981002e10381631ab601ec03c80c900161e0c1998227169e03bc07095570f660ab40b18b4d060a1ecc11d86c7102a31dc606800703fa51ac61b88692236137c5f0911915f2020c17286d9117620c46b44227840e356c005878306662b4c07780e10a6614d4363806902c634cc02082ad0b66302c31c83930d26110c1ee83df090e2332020cb4d091a030c020827119f2089c434838c95a7081c00586168f07058c1a980ef06ee16cc36f8d6a86ef2d342e18b2e8017356c03c807b00fa081c0b1835f11c60464017802d091603fc569833322321a546c19025055a32dc3c1837706a203bc070823b1636492c1cc8d1d0016311c6688c950b82323a623c305188e26da6c1cd5b00f20464013802f06be01a46a9853295a7356c03c811901fe00b4103835301de03846c98ad30a6a14cc6c186c725561a542f3902f0f89) (ReplayFast.packedGroup 6 0x15cc672408b800a0d8c2b4856b2a5e022a1d6c0050ad2339c68d8c3912363302171c20d038f00141b18569038d0126024953d1985083600283630bce15bc10691de856f0adc9788ca48093013c0248c4085ab00141d483ab19fd0ade09f813d19350ace4f8876513c505ce6108c5b190205cc62942a7984e327460e8175190108de037806908f9073e000800920e50036820800d05ae1ad4a2641c582c648bc7fe404185de0032004c0410ade15a400481c5112246d407381cf0ad215ac2e4800506c60d140e3d52f280a1c3a030c06f00da2b52004c041000a00f41b186730bde19fc2b4856b062a000414f83310b9208dc1a095230dee0b145fb8ca928fa3384660952f00c211441d68d7b027600248f986d5038e34444118755093e3f043dc8dfb21b6171211bc0410ce617bc37b800106560cc40208315046e3444aa18163054d08de2b4856b0b922fdc086947d060a2f8c2288a970d4223f20e2c001008219cc9b6404180020a7c02081050be217ec3648345068622ac64c8cf319ae338c0e28c7f11222b3429a80e101de137c2214105808200041a1810504471adc2d184d92081041602085330f660d0c00091b5047621ec3588104820f1db498940f39b0e3c3411b8f3a81e34ec4398844681d3138426c886280f703c403d404180820f3407480f31a2600042548117093e045436486710bf617a415c939b020e4d841a892e128e62284232841324d225ca083c41b159a12ec33d867109d610ec66d40f380021a7402082b304461264341849f01d20f3415c810711360adc3d988a70de646dc1fc86010c36172407989891aea36a450c42b78082000415982230932000434e82d50d05088e000804101d20f341988315113621ec11142938d0e25ba111cca7113649a429a8d9b049e088c8cf84a3188626fa074c3cd00020cc407493f10b7903a6000829300830b8c00080410d920f7415b93f101d22e2c31f8287051a2d8215bc00106560f740b182e32a8601043649269020e0cc418a869d07720fe420684090c4218dc31f863d06a20adc166869b049e172462c8bae87bb31ec02082e300020caca0b810310f50ee602082e3000202bc03c8bcf10f50106000832b02c631b402042d58d6e14ca085c5b318b1041e2fa85fd0bda000408593e9020e0a4e15c8350820f042c8c780790002041c5e7800110f6041e149810b231e01e42fa85fd0bda50bc413926927d20004195869d07720f7416681070bfe17d42fe85ed051a168c16a82c504da161a1eec5f50bfa17b4a17869d26da19d496843b980f217fc2fa83b908864e6a149c10b231e01e40008293179e0004085887b052717b42fa85fd104e17fca17840f231e01a4934933300021a7429a844314560a4c8178532879b544c000410b8bfa000408582e3113621ea1d8c30509e62812171c0010656185a085c5fd000201060bf85328003042c02085f90cfe00043b492690ce617bc33f856b0ade1c2c9c9825d0135042e000810b1f9a0844196800084230844171438d95962a4a169c3231395084608580010e8a0004020810b0422039c26d421182160004020821101d2136a108c00104220d441699337095614cc247920685a70b4c18a8041000249a4085837706120844201894d06a22a2486a9077231e01f41c68da518b10c265238191031636f2108c21105c7042c7e6800085a70004020810b05050846000821102161d12141d44f01590846000810b05c600043658041021649a439085351b3607641eb8315081e0844479909f236a039c9a990a11979084663d835f0946467c1ef410b80824da4020800102160cb439b410b8216010466f87b3011a1ac411d82f105a5042e1418155008200043659269052a4f5c9c9910d27c20d3c18a8309044608448fd83f90a6a14cc13e8103021610e435b803f09d5088e1ee82f684230c5403c807d00021b2c8cf850f0772084401f89bf060a28b4517822313f10b4e4098160850701040469269212e0632020c2830cfe010400085f90ed10a9e61c8ca902da325a141c04100023f3416991b5008200044a6834305060d7c0a48119053a1da411480bc85070b4c0208345050600041968343062a46d484f894d0d96435483b8745017a17d411788c30286041c1c68b4d0b9e0a9c2e8438d860a28b451789a128ce26da169c04100021b2c16990ad0ffe0c343378677053a41148ad892285e712ac82242d3850600041968041042b2d3c1af894d0d96435483b85ed042a0d4438a80bc842b329c5a782f30956411425486b5101e08542e4838c85070a0c1af804105a611840708d1c85a70a0c1af804113110a0e020800105063f32158c0ed050d0a0e0208001050625341a18345236a427c36590d520ee02f42fa822f118622440a181070106005c5a685b30b9e0a9e35a869905a50a0e0208b4e813732d416d405981360582020c0410cfe17e4000830b065a1b2c02c8525151e17bc33983e10dee001429a8533083610b425d932119f9016602c94e908c5016646f8906808300040208283213e46d402c912b04b6174429a853312fe3f7c7f786b7102648ba02cc0010082016414182a7236a427ca7490f30a4a0f341d880ed116606bc4b1937322b214d43378681056223621e6c14f222e3fbc1ca8289094e2312153c2a725b90ec6020834a867f19541938a48854f))) (q (q (ReplayFast.packedGroup 6 0x85c5d0874b0d423f5a10bc159060a1a1c89888e71056208c23f865d0cca12043f487f321323fe43a584ad17a62ef49588c070d6e13941bc8387058e2db419088d323f22bac10b85db0c82164c0eb8642858f4714a2d8b2917fa519454f42718d4609c215bc1591d0212b428b83cf16e90a9e0ac8e81095a145c1e78b7d0a4e2e2210dcc1317460f3c28b87d3043620ec5b790db0222302413a8aec84970964a418b87106a0f3ca584247931e275a0d2c68724ee20a43e4882b0fae12ec3038911121a2df49588b9b0c4616c4802877527fe5074123864a834704fc57e406193d628cc3338a0680b301842af853b00b214a429381a3146228d44f680e3290618241e78ee1107220d43d483db07da05b428b41a3897605640d181a502c632641d6810c834b0564365907f06b20eb487b810d0d32074c9eb8b0519a60694256844f0fa617745d341a596f62c2c5da8a791206070c85841a382b2304c5d1898b130e2efc2568609089e1f447708fa10fae068c0d290b70a0252ea02cc55f00b214ac1538a3113da28244fe80e3079e439c15487d10496289a153c2c705ca058a02cc17300b20dda0b9ca350c4a0a9a02cc53902e6043412b82b71eca040c9ec808123ee01641a8896304ea0e649cb42b7800a04340c682b723ea10f421b848b1abe12d464586990c3d0eb6002889b07590b9683f8173021a0a54172810307910dde0b182c7821a05ce9e683ac80c3181c2af81730e1201842a2815913c227ac2938bf913c505ce2af81730a52149c16382cb85c60f3c16585b524ee20ac41187a92132145c0ac89ff1e72269a171cba513de2df4343815922d612b2165c32b0596055416241738c0e157c0b982e30a560ddc0b182ed100a0c54942882321320ee432b84811a0a2ccc2278b428773522c48443778c0e0d641bb83cd02b20ee441190991d0212b45ba43b9a4ee49c43438b0085c70b1c171830b946627bc8938a0a85c705648e285b524ee208c84c8e8105c62e220b9c6070abe4f34185852b0772058c0b98989079b27ac4f18d2b13c105ce303855f0a760f340b98ee11f423e1c73b8eaf02da0eaca7192de82e714ac0b9844f224e4dd21e6c159049e2b0475591f50ead0ee69e6860706b20ddc1d689e31382177c4f043ad831a26241c2c0fd23ed0dde3d983cf06ee4afc28b43778fa21f4c3d8882d24ee49c43438751161233c45914359a4320cac0e292f286170c2c163c353058e0c841658b4086a705644ac430b8c0e474432d85b50da2208c84c82e313de1fe45c442e3879e449428b82d582b2282a165c3cf0a2e1f4c416928524ee0ca432242c78c0e4a1441190990a2e14541e786571a0a2d02162cc1b044d0b064f787cf13990ade15b91f703190ade5a791f5049d0a9e50494f713d909c63119484803328b44f489d900322682106cc59038f4fc45a7417393d6113c4fd416ba90651fc568414b93de113c4ff4141815e2634156410d969e0ddc8fa830881c727f422789ec818b251c6a9409d863621ca045c31d0b19018e1e1897c80c3412c52f90c0809331c4628401d8ce21b12002cd11000a01a4035801d0a06018200ec005003a018c034802101520122030c00520f2018402b805500a615ac6868c7d2a622b9c67e406380c2015c02986730cfa15a42b584ef18061dfc49b892b125e16b468a4049803a0014035806900da01bc2fc867f00120a9c185890a803b0014030805700aa014c339867d0ad6007427780490aa61dfca904049800a00742af849f0a3a4be41ac401d8a9200140308547003a043402b80552a46022a00ed07900c2015c02985690ad624cc4ad896d2a722e5a002cd1701c60014076888d00c500160718005013a19fc000801d2a460b0200ec0490f86007404e94cd2a860eb200ec09d0bce19ac7f08049013a031400e40fb865a058a071c0e3000a179c33580091fc1038ea66809d0092038c1a587c301f5038ea66804901c6001424f810d060a37ec3e181c7000219cc073888d26d9031600285a10189038e04e8049000a127ca6683530f86038c07dd543038d038e2b4810d19222f745f58a8506520ee2062ca8f0a49012604e80050ad215ac2e480c50cfe15a42b7804903a5031633f82c7000102760048005800a152468b4005800a127c04e80050aaa451a04ec005093e0014062809d0aaa4e4c0b940c5800a127c2fc867f013a548c9f8939306820b142908b16813b0014a66810d0bde19cc61685550bf249a4138809d0a3a4f5a04ec5f90cfe1da40618ca118ba05ac6444049841a40e2002c51f0bf2038c0028049070a02747f78162813b0d7c07d86730bee17e433f809d05de0314a9e82d8800b038c00286730cfe05041a382da828315a42b5814b0b920b8a071c0050a3a480a024c00506860d140a54005809200141c2835f018a548c0204049809200141c28c330f8653341d640c586be0bbc0a54049800a0e142d0801d9952339c0b78c96800b0b5429d855f003a0e14165952306820adc0628cd517b630cc0a08f650976137c0248005007a3434660955319c1031600e838505960d042af8c330bee17e407d809d01c65494a7d80c4859717e433f814b05724cd458b401d870a147400e414b8ad215ac2e48c66803b19cc2f7867d0cf215a42b593f123ea172408683051bf60ae40a588f1003a0b2a1dcc0051966) (ReplayFast.packedGroup 6 0x109a0a0c4c91d75043617284270aa613c4366851d093a127c248814123a20c2c0d286b50346055410d810d04961a1c80281c914050506366816305aa0bb46368b4f021a08340a0833285cb109c2a3851d093e0b94250444fa4d21de2223c62911f110de86a89b6884f147c00b423582b225720b9c1590469016663582ec802f005c02c854924850186081806080b314740b98059002e15240b18ebb040f05640ad89dc800b001410340e9800a03a2111c0050445041600281048423001410841d5800a0752179c00505e510560029436882700145a3440f800a2e2a206c005188910260029044880f001431742b5800a0ad2202c0050b450fe6002934087ef001456443f5800a259a1f9c00511350b3600282cc82ff00140bf43ef800a0fda1f6c00511390fa6002864e87bf001444943dd800a4cf21e6c00511990f2600293828783001485543ad800a4dda1c3c00510c50db6002933286b300149b14313800a4bba185c00520010ba600291fc85cf00141fc42e3800a124a165c00507e9025e0028096858b001482442b7800a40ba159c0050c01085e002868282e7016400b8549056605cc225821705d227b451689fd107220d41e786090f520f6c1f68eeb02da12b210bc44b042e471435b95431a6e128210bc2b70fa620ec162948317a22a7424087e682e711ac23683c102e611b423585490896056410b87d31076158c1a882c50d42520c40d82ff15d2225c9d042c597462f5449d8aa08567016451a8159174e30441598bc1095a1f443d48f3915490ace02c8017089611ac23683c1174e2f6424094f51549016628e805880c3058404987ec80b3005c2a4844b00b2058c03082b3058a08540ad8387139d0b160ac83771d1e202459e84c51696184c28b86310fa21ea43d883ed084e05ec0c883588567005c2a480590565018602c8163002e152420d846b08da0acc11c8061090e158c35b831309ca0494217892903da0b1469b833305d90b16002829f02fe338c6878cab1932313409f82e7019a1c94909406184720434312806117f2278c4e9822513310ace1a9821582c63aea02cc0170896085402c82b304720b1416589e9244a2782165c76513f6270c4fc832722ce18940c3882b17fe09dc3d485a90b720d4483f834f252a27d4345836327450b1600286cb002e15241b6832b058a4e2412b8d5f1136495c27342b380b2112c15989ef0c260f3c16589cd22ce20ac3d483ed014a269a165c4bb0a760db41d642b382b20acc2da82cb16fa12b43e9882d23b629ca165c5b502b2196c61842b38896472415982e317410ace1e781590a2e1f443d882cb177a46fc57540598896016411c82b309022fe44f594f51345016618582b70fa620b48e285b523b601645394215802e11ac236821507830a542b186b706a20b6416d812511410eb64f78887146628bc160c04d14510856002801708da11ac22591c50ac6550c583834d06a20c5413b86d51056208c3d49099075a08540aa82c1082a04321d6cb0702b23a0411c8a8317120294a1140178a3a005a1bdc6070d0e0a0a174ca31290628b2169c12711710a9e34e828f11690a0e1908d0484730ddc0e3c0e3060904361828bf91409038e0ac8544803318943158c04802f006425384a9002e038c2949189223634f2071c55f0032005c0e382a702c614ac25487b3021a289c51680e3141227f451883d10551071e00b8019054e00140b1849709521ac411d82390dee04341bd8283169e071c10691f5185e0f049a8824c854f001400c84a7092e4af400b4283875a26b2112c15b044909f6190832914c5092e4f589c911ae281a09bc13705a626920d2c65b02e6178c5fc81a4843727bc51a8a0b079e12043314017802e157a0b9c1731459038e0718a2c8297052c5174017802e006410d84a905da071c9a583328437006400b84a903470a0c5a7401782c6006400b800527ae129c24b84a902aa0f343af8cd31abe09f4698869f0436149c07190b52182068a10dc173058242d486041a5864e0ba200bc019034a0f742af83c9000a129c24b920702aa005c1b18a71054e092c10d42a7974e2a9415383cf014a36720d2c1a500320f760b183c9895204320d2c0190952125c1e4853b07ba06941828377174106960ac8545174a0b8c343841b24ee06944118b8921323a021eec15906c60f3c30985170fa21f4c3d4882d235e24b47e343cd8656306c6af43c9802e181c25481590a8a0a9c3e887d30f5220b41e491d917490f263038363079e0fbc04f83c90656357a1e4c5b522610ee6110821913250eb64dc912713610b969eb82e4873318ac2d692b8870f1d944e8421b82b2086a1bbc6a10d0e3f5c3a5435982b230c432b865328950b968fa80ad015e1254013807902510b565058a35146627bc240868706a6239a160ca0b146a120416042c796de0c7455042178a2e3a041e78b86834727bc32d85b51861016632d914d05aa30c2026c68724ee20a43e4882b0fae181c80287751a7e4ffca0e804d03e211640d1401980b200642af80171459006602c83050d0e006410b89e9058e157c294914d14090b1e1938321138e0d644ec4217802e157a00cc059060a1a1c10b89e9145e44c45fc8765105620a450289f90fe61f2424385272562288c31586b7257216a42d68a1b28b64e8c0de8018842f01641828687002e)) (q (ReplayFast.packedGroup 6 0x9146b1418b8e4604f47618013213e46d40198e6d02763d14099804b222e06bc9918f43019203846b883af1bc2433c043932f10de0e347a08245036a358a09dc13d1d8600cc736801302a23d2409d8f33222e06bc7a180e101ce37846b8849f1c6a03dc44f87390e464d0c0c58f4a8277004c09e8ec31e92127c71a8983068604ec6b8418b8026106c9bd88a8828b036c7a5413d9e96004c0a28d7102f604f20a2cf4b0026051474c816f027905e62cb843924a10516009897b1c6a05e409ec0091e6d036e21985848067004c0198f4301de2242019c013112200cc06d80e71029036e0198e350286004caa68d7101b63ccc1a1813b82fa3cda06dc143002655346b8889101c246d406b9169235600cc71a82e1000e00e466b8f4b264a036c7a28efd0eda04961d7836c81b7088c63140c1878a250a009cf49002604ec7a24013802639b402984f10182109a015c10323ed004e7a480131e8615247a5401381b63d141d7813d1bc20494761802b1e9214ec21380571e8212fc009881e81b7036c24f8f48827b014406d81251e92127c21340db824a3b0c3c680db1e8a3d2409dc5471e95036e71a81251d86036c0158f4909e20ebc93484271bc2015c7a088a90e2d04d61d7881e824b3d24060c54b1e95013e1f083e7269a35c2015cced1e9604ec7a2813d1d3200ac29e8f4327320512015c13b1e8a00ac25d84df1e8200cc71a8039024a0e9402781350182016a092c0db01a603347a18d711be63782060c02b09b20ea466b80c11e660e34100876d1e9a20bc09283128183335c16682cf0d3a3c740f781f51dfa3d342bd92d68067335c1f9402b80563d0c0a28433275a08ec29c402b875204a409d8033005603040a2cde103223cea060cf45075e14f406d81451e664f3471a803900f201fc040813519ae02fc060841b08763d047dc804f031609ac1f481dd04021db47a685790b99077606d8e3500724f9c1f091f50f19062e7a0804f1f7209147a283af00fe020478e838d0e261c6c0ee85cf18f100ce1d4812900f2014c79d818b03223a646f08093273e45840f180328753040c74c813d83163cea09dcf3b03163a649928f4a826b335c09e813b025e04d47a28f331cda0f7471a42a39a820a7c15180a886e303dc16e82a5270d0db615288e886d7049435b850909d10d960ad88a511da197433287d30f7a4eaa191c1ad0356021218cc15b13ad0c2e5f584f306090ba6213855c85cb103c9f840178a96151c00b42e38d3a23148c542d580a61bc212dc17f00010616304941881b3188c62a405d84b60174114818521262e1a02ec185170e086c28f8b3301b22e244f18339170a0b5457d91a121c620f402e8b8285ab061434b8b8684b72b0c12d8afb030a2e1c10d8b8505aa42fc59942d581b22e24350884a84b706145c391cf043503660c28b8704b62ccc10d89e311ee21dc11d8b5515f62b0c5ba831901b1061616a8b89030a080e43d86b10ef651cc14682ef279a080a0c2cb8517060b945ba86270c0e0b8c5998afb06360b545c489e311f623dc0ed8185170250fc56142e59706181c1718b3315f60b545c489e3043614ac0c2913315850b8e5c1821b05aa2e243d98b81170a16c45aa8b750c4e4f1411d83151586342c53442d585aa29a430a89e3170a1a1ca8f86d085ab0ca453442c786421b5c10e92b506061f4c554421b84be2e1c4f1852502b20b1c59981630436002475a42c784be14947d8825f238a084213ecbb307e621ea12fca6917062e1412f82810662531c2f28b7f0b720cbc599831d00823dd484894ef1296172212fc19f17122e0c3128b850d422bec000832313c6406c7b9832d1665067e43b819b8002490a06cc3d10c6a02cc0cd8221066a057444c819d0f0a1e1c28d80d90ed61ec43a4848504be47a48df819f03e20e8c40e424b8b621bea11cc681093240e2006c2ef001908c613e82c682d71854368411b8d5241a424088328217147c34a86dd0bca3fec88c91290a0a13c485f833102c61dec08d810b02c608c40b5950914ce199c52d416b966e2d049048b3c82174e949f88a4b015e480c085411b82c608d475c40b98a3a119c9e183d708ce147405c84110496046c1b190a502d62b7c5758a4515de16e41948ac482d705ac3879551147505ae19490b5047205ac4db424b8a562d94950911b1031046e233851d017210441b18d7d214a2b74574811b16aa2bc208dc7fd15d9037e7f890d7014102e605c85e50be217d428e846727de0dc41b580df0a4e18e46428c1f2232092c85282e3023615849b49076823713c42e482d51f65037e28e846701be156c28282e88173321460f8c8527fa149c88c824b214a147405c854f26d2039c0d580a9231e009c08d82e3956a2af455f95511561046e36583ef17ea25e498e81188173321428e84670a760f8420d80b91a26102c08d40b99dd23e946ff8f8d17320ea422e87b70f6a1e5c38f80b906c9046e28e84670ac24a1c1b58c8527fa149c1eb8443086a015c1f7836d023608b4019829d0d6a0b8a08dc24b02350b5616a953915ca2b849048ae285ab2b6c56b8ad884970bd428e81630463056c75c421b8642255208dc1630a4e17b428e9409135632142fe85f50bda0db4118918f05a200b403c8129023508361fe83f10565003e0688421001d06962138505021b043492181a38a8e) (ReplayFast.packedGroup 6 0x24952418796d2088c43a8879089614ac43083d1055221f202ac223030e071c41f81f5059e219402a8b690a5607be43a8861016a07bc42a4055830e071c0fa82cf04460974426805500a2093414342cf84462214303806b00d201b403785290a4e2224384886084bb07d41118885038e061c035806900da01bc12e85290a4e2224912886084bb088c010802300a20154136827702c2061c0fa854d0a92219414382e304ba056c42a41f5844622140e3806b00da01a40379243111218940c3922510c2119c42c94f703ea2192143c22300d601b4034806f1112219435481c7110a181c22582ce838f088c43c4187844621e4034806f08f60a1c0e3844b044601ac02a805100da221444488550c0e189419080a7030e2c5442641c78446071c2968879110a215443286071a12414c93e42878896088c143825d10f222144268191108d0a1e034806f08f6112c1438315044601ac034805100da01bc43c88851112211c3128191030e213413b8176850f01a4037847b066a0a1c02c433580d601a40d7428780d601a402b802300a201b408c918b23920a1c9c794b3069d016602c8618858f056c163432d828a14ca189d1cf02310b8e02b80531d623ab425f8e5c85c30d0c4a342cf8c4a26a2166c6e728fe24fa151cfad15363e6a14dc06900de249c30e847684df042c2ae426b80ae014c3fb426992c220e212ec79112260f0211ec52b066d00ce028803300ae014c7cc8e7b1f4a3ae47748421244108ce02b805104d214c2111c05100a643cc68e4167804600840b341f58a0a0b520f7c2950d6241aa0f3c6272979079692791a70962139434c83b48213042414d815e83c7448c51641dd86f2112c5b241c780a2015c19b8d85046d06ce30d857e83230ca4223418b8c662d62059c18b165606cc059838905ed02ce059816315ea27240ab853b00023aea0c5c18b165a078c4e4818b165a02cc57a83350ef618f45848cef060a181c3a3418b81662bd419081908167062c55580b30002490c4e48001165a0cec7be418b83ba2cac05989c9000213b4596818b106a0f6c3a540b3838e02cc0f1c23b155502ce4e48b55161202cc8468b0d0f662c8c1be862d2105071e0ee8b2b1392071c5964191a16a06420eed0d10ae1076e2a581a283531f4441c82330a2506464e487cd15ea062e4e4811121b62aac13a8b228313139c3368487295a45ca0bbc64104b905ae0fe82010c9902760a28695227e051428f869502164574363912907e61adc04e41458d8e096a09eced703123aa2083c0092511027624384ae80eb284403a89d505ee04f41bd8a1480eb01d4436839505c6000203ac07513aa04f450a83211422181c04e89b3014e285c0839189141d041e508809d136618a409e8a1500ea2754190860710d6219c0538a170d620bdc6a281db13e5027609e8a1500ea275450886071336087408389c512a60272083c10718ca283a083d133142e1a9c508813d142a01d44ea83210a7d01d617b8a11027a28544cd83290c0e1a1c368882b0fd21ea403a89b3239227140508a0d020e27940528f3913e6190425b85251b29041e83f8cba80eb266c1948a110c0e1a1c368882b0ec2525c0838075191a279209eca1110da1a540cf8a170c4a04f419692a513ca53dc5468a00827b275450882f7033e285c35086251336087409e852329a227147e190e3107a1ba209ec9d5133628440cf8a170c4a08944f24107941a266c194868702d620ac3658107138a0cac5d983f3129d041e1948106827742240f341278d6e43740f48fb90c76079411583911192231c093904c820f1d843768a10809f19a43804033806601ac037806d00d254b2019c04f1b96349c0358023006604640bb8da6806700cc1778de6809f349c0198de700aa008c0278da722b60aec15c8dd31bd608f41a3801304da0934447404f8066379c1a1817d1bd500ce02982e11289004e09e8ec3006639b404380131d32065479d40139e963d2409e8ec3006639b404380132732041a009c13d1d8600cc736804f1c6a04b4009816302763d047a183a3028a0384934936f25ba52346b8843d239208a47998be904de0dc49758efc828b04f476180331cda041c043404f82763d0409e8ec3006639b4a5983850952127c7a18f3f1e8a22a40278c3a8277021c09e8ec3006639b447781079bc2066479d4087827a3b0c0198e6d02763d14099804b0026021c71a814911e6118488b8d71019203847a180371bc20ebc0a28f3706863ccc08394e902323a6401780f515e6227c6b0841b11521ce47a68397071a1c9a083c29f057a041a0a2c013027a3b0c0438e3511e635c40ba95491d31021e0438f37028a05f46b84145810e3cdc09e8ec3002600cc73689831e6603dc44f81a90e69021e09e8ec3006639b407b8039002646d409d8f4506863ccc6b0889f128e3d3439d87350e721df4395930f1dfa062c03c82a3007204f47618013068600cc4a3813b1e8a39b407b8f331ac23d3444f87390e761df49878efd0316427c6b880871e8606440a28de0832304f476180331cda03dc799889f0e721c8c009934308362a1a043c13d1d860d0c0198f331cda03dc79d889f0e761df49878efd0e721c8c3b9813b1e8a35847a680390266012c1d780d7219e0e340da80871bc205c474c92dd048a0cf417a8162810f021c997886f1e82)))) (q (q (q (ReplayFast.packedGroup 6 0x3349348dea85bf01a4a1642d59e9e07cc1008f230afa3dd215ec0d701963db406d8dea857715e484842a7874a0eac7b583571ed102062ab8f7080fb002468c4055a25e015434c837500fa19ec25a83c70c364b942e7407d80fa020415d407d8c361a641ba92e5225e01e4a21807d197600a415680a880fb0dd430d912f0d324b9403c944324d201547fa83d703960aec03e83c70776463c6b79397054e19d4a3942bb86ea1a640d94079878a11a4029405585aa148c30d869906ea4b948978079078a11a42018053022e052465d80550d960ccca438429193e321c0b68c2880ab3fd489783c50c361a641ba92e508d2014c08b814900aa0f5c209864127020d4203cc3751fea186c34c92e5288601e4471912f057a0aec1569269108a0d2a03cc079022e202c05442d58c361a641ba92e5225e3ef41e285ce859f4c6c93084bf164902161098084858b1bbc65c8975032e352c0be8e1284b71b2412d92ba820b1b24082827d000108f611e82c39102423a154c6b50532085a153cfd910a601ba14ec82b10720c0214dd06111290a3630d8106850f0b9421882de83cb121c0c4835f03c909be2ab82228253490435a93d30b564224a099415058a04a2123c48b053a085a101c2d7037745a416c410787ae0f7a04ac0951562120455d80b9156613cc2c889aa817302e44d5816302b2525400b8eba8173473c553810703762abc2958abf0172189455c40b9812a2ac405c8286837726ac04a8ab11576106c1e8853902b24b6c3e887f30f66275c66e951904de2af2083d4fd1355025604a8abf020e2acc4d5852929f9041e29d8095157e091c0cf8abc812b091c55e81070a3e02541238abd040620e40dd420395762ae43eb9163156a225488c8aac820f2aec55c820313ae16c404a8247157a2acc5f788390fae2404a0884870d2a041c5564203812a2ae43128abb0d660a345f78839048e2af455d8ab30fae504455a86930d8e080c55684870a464a941ba8217007e25e2146cabb15721a841238abd037620e441b87e90f92147c2438695296a09be8948ab4837702545f78aba812b2abc04a8527037652a44eb41bb812a2abc55c8247157a121c085862515761a8437488390fe6526c1bc86b704dd025655c8095157606ec41c94828377091c55e8695090e2aec2d88ab309761fa43f987d729364a4c9908aad24fe041e29192a5156a00fc8a5409595662abc55d8ab9048e2af436384bb13ae2adc3598639072642042d48209290620e43eb9293090e1a5455682172516148c1eb876f0376041c04a4247851a2acc55c860715761a1c24386cf105620a441187f30fae1f247e09483157e0a6c557852d048e22c4639429b8d0e1eac1498af71a8d091e357852d1162091a146cabb051a423455f428d86ee26aa143d4f7155909be29384e484d70a3434e93cd05860fe212ec2ef28e60b5c35b93cc849b05fc02e4203879e115c1f540e5a11a080a04bc5f50bda039404b423d8c66540a11bc5112005042634388168043008408441db8042076a093c021024d068e01081a284670084174422780420c8a00bc021002d069601081a4821b008408642238042109a10dc021054d0846010858283eb008462f41ef80420d820eec0211425076601083cc838f00843214167804247b20afc02108dd02ae01088c0813b008445f408580423eda037c021117901b601088b680d700843f2406980420f6202bc021115d0156010903c80a70084042405187920582019c68f224a27a493888232132426c1e5868f1a4644944f0882d0e1a20a41c789eb00663fac0ee921a80670a7c29d8000804b14ec7408517079e086a010c05100ae0154010844104462184010805500ae01447b1402388a62092010c023004214cc011822300ea2da443a802500a62182012c02300aa009402b80510f8a002495540258446008c03a803316d221d402988610c7a0092029c2230042219443c805500ae0f92019c021004614ca012c0250046008402a82330a4900960108223004621e4432805503b2006c135402380420154111806b00d201b4037802310f220fc432888916d208f40f7402380420154111805700a221e443286250d52008c43086e929ee20e442c87e9232e14749f78949214a0d8c43a887124f61a343488885239e2142011c0210dce2102010c22300ae014c01088790046139c04e82ce80471414010c05500ae008c010802500a200cc0048a5705aa00fc7b1891e806712ec19a80ab02ce015411180230042221403a815f10aa00cc19082ed093e440a0b3c0ab02ce061e365817e82cf015411180570046008401280510422295c3ca40ab866a088c034802100da01bc34a92ab223a1b7c2f280ab0ba21fc40b38187173a170443c418780d6008c197811882cf00840348695223a02ac19a8167044d015602a81c7030e051402a81c7046e18740c3869504460b5443c803f0dc9071e0c38055038e07d4137855305a907d60c3805500d2015c029806f0a9a149c3d7913f08ed071e0c385510ab20b520c3c055038e07d40c3855105360b843714187838e015403580230626061c010802302c207d40e38a5d19b24be4233853883eb071c28f8054838f015411b8523046e015430e90cd0446219443c806b00da01a40378187111251fc41a83db1a1221520c3d2430446219402a8187046e) (ReplayFast.packedGroup 6 0x29841948b6a808f14741ba91410c364b940af4037a4d200da01ec505031100de75c8f7b0106329c6898d9502ea00f401b829f05720fcc1a28b38806f05d401e8037029203841af811908c239ec01380f5068a0d0c0258195017e021c7ad81fd01aa04c444f8739219e0e7c1b382268087011c00780d31da5003e023800f008633a40388deb01a2032c0678f6d1b023cdc7b98551050e25a4258404780be14ec16a8e710086390c07b812d00b2003c7b782d51ce2019425f8f6b0976011c7b68f73075e010c721812d0072012c674872f219e01ac7a7837103e607f41008f051e463cdc7ba81b50b3e358c0bc82bb073a0984159406b85aa39c402580431c8600e4096800f1ede011c7b683af0e5e433c394873300ca12fc7b584bb00be3dcc8818347002607fc7ba8081163d019616a8e710086390c6ac82d51ce2010c721812d01ee017c29d8059823a3dca023cf730086016402f853b008e09fc7b54047808e017c29d800f1ede0b5473880431c8603dc096804b074a3dcc035808901de01947b480db07c20b8c07840db81de427c23a408980860162023c04705aa003c7b78e7101123dac25f841b1bd6010c72180db152a0efc0778f7300be14ec07b812d009601ac0328f6907021e7c395811d85c6044a06dc00f1ede0e947b58089885a3dca023c0471ee501961de8088808f017c00780651ed6011c881807180e2008604992dd02c6095c010915880e33a9c93480711b0102260f681f9029e014a023c00f1ede0b54738853b086648a406d8d81077a011a032c06500bd01c602181711c8501960078065023a440a02fc00f1ede010c16a8e7101123dcc25f8f6b00be04749348070823b010c721935711de0ba2032d39900c9017e16a8deb1ce2017c0218f73023a01d40ed8d6d26d2115208ec04305aa0efc30c81a300e90226044800f1ede0b5473880431c8604b427e8b110f8102260078f6f05aa39c40218e4301ee04b41d783ab07660a9c7b68f691eea016410881210e6a1cac0448fe31a8102269988a9907f61152040c2d51ce20eec4b88deb00bf06647b3400f801e0b84007854f1ee5003e7b9805f0112003c0a8954d1ee2058c7ee852509360a247f7400f85aa39c4769808100be3db4044804300e249a46f5800f02c614cc298863d08f209cc8c7408980860bb475380431c860544aa68cca8103063c7b3406b8072433c000872f26a9003e16a8e710086390c07b812d0976132c08f8f6b0e720e8c00740659d4e010c72182e51ad9017e0218cc900b1011e1e280648087073c0218f6d29663dca01ec2d51ce200f40ca8f66807b0b5473880f9039e010c7b680ef007a011c1e1812b0239011e0e780431eda0b547388f6f26363dcc7b5855104fd00f6189873505aa39c409980471bd6017c7b483ab0e7a1e9438c80f900863db401e83c5076e3dd47b584bf059e10942d684fe807b0b547388133008e37ac02f8f690756020401e8739039e010c7b680ef0292012c029806b03da433a040c0431eda02040e7406b80d649a46c0406b857a3dca02fc0431eda073c1de8f730aa2036a023c2d51ce203e40e780431eda0224023805f0196033c6c08f3700d63da41ff920280d7010c7b681cf029202ac7ba873b0efa1cd416a8e7103263c8c0d88f6b076e01ac9ae8f4e8363162c1674193839e010c7b680ef02920b54738804b19d2228410283b71ed60d5416786ff0b1206c40f5826704c20b2c9d2404781120b5473881330e721c8c39a80f9039e010c7b680ef0292012c694824503263cdc0558f75239a3c141058053077a0edc7b48f6b007a0d5416780470dfe162479181b103d5064e16a8e7102661c8c0e780431eda03bc0a4804b265a3c8c0608f75076607fc98287271ed225a46c040438086073c16a8e71038a3a9c0e880c901da038407380131bd636040c98bb91ede04cc1d782af083610847b5917d1ed2084c39a87390e3a1c8c393932904f234a2109c1c51d4e07440e780e11bd62ee47b782d51ce204cc10942af85aa28f4738421381f2064c08e41d19ee2073c0e88f72838b07140e74043839e010c0e2d4e901fa0712022c557222d010e7b981cf06463a9c0228f6b1ee2137426b82d51ce203e41808f6917723dbc1d581330976073c0a48ce905e60cbc34e82b500860adc78287390e7a0abc3d28f4f09fe0b7458980c9115a084c1a540459d4e0c047b4835505aa39c407c8bb91ede0eac09984bb039e0cbc021881f059e1cd439c873d0e321e843d2804506d20e0427f83e10b5a106c2268f751eda03bc37a432f839e0b54738819308c203846f543238a963dc2189cbb91edd0c062548f70839f3dcc0e782e19ee6068c7b840d381a60b846c042d585aa3dca174cccb1d4d0b96aa18cca85ab0b54081874d02c50b561728ce907e6390c7538d6d1996039c44641f99e9e07e416a8f0485cb33a41f982ed1aba357a171c29f0001019609984bf1ed23dd41d3803700960b8c79b82e9084a1e643c9878f0f3a2c941c085890b1616dc20d8f2305ca0192174c04b1eea3da425f813305c63cdc27883a7006e0ba43ce87c109fe2c4c2df870501a60d1c76942e985c63cdc1d38037164a0e042c4858b0b5a16bc20d8f2320be0b9698380cb1bd50b8e1d3803701aa07fc388870520be1c643ce84250b5a2c92095c12b0262014c1788f4e85c3)) (q (ReplayFast.packedGroup 6 0x292c0b68d96802b00348da92030026112469a814911c5002e19892a501160094363817f0016135400a8b511502097a00ac02509e6022c1988041037a1a8424085910fb2402c3ae89d90c4a51fc00a8259083e05b40b785e10baa090c52c400b81161b9c005895302c60cb475d400b81b6531c00582ef0662010436386b5131a08e4370400b804a13cc04582cd10761c341988041254a002c05680af00522e42005c33117660bbc0208697093e15040d0800b290e4df41a440db804a022c363817f06624a9412f86df0dce056c1e7823d11b629b4312862b159e2ea409486c08117036c090815701de2fb40ab80ef0ae22d6c0b980db1516089404586230c4e2f1c5f388cf176105ce07780db065a03d60ed80f482af03bc0ab8a9f02ae036c077860f134d055e06d80f501de15c4052815708ae0d4c0b18eaf2a86353a0abc57101de2db418e80db01ce28ba077c0db02ae03d206dc0ef01b5055e0cf811d83b6490a06dc0db22322e54894911901b62e54a638001223227bc08e81570ae2085208ec0db0ae22d7c5a08693227e4a442b8816306a600042918eb481b715c406d811d22322d0208ed119004a067c5aa87b3211a2cec59889d700ba273c2dc86fa81b7036c077c19f21d20e2206dc02522322e840778b0313de055c06d8a7281df473c88c8ba1004a1b1c5c7824d1a121efc12940db8516028410e831728e9009688c8fdd02e6009400080ee804b05cc17b8025298e0a0418285e50c06064c08e831d031215941e780db15460d9431281a905f2535206dc025032605cc17b830505021794301811d063a115c06d8a7f090241940bd8b0e823b115c53180a5079e508c3d387a9213206a48888b7116a6036e06d90ba804b05cc17b8b3d14de0c7410e819302b602cc1458fc313d61e1c08e87d30bb20f44012851516f2446c32e9155174905ce85f91cf0a3e042c89480b301ea06740b18173167a2e4c3ac81c3021e3a5461f8488833b03d453741938662010a0c4c31d0e1d05e60bc825114c905e66f18da3054a373a03cc11f00f245020bac02705a1053e0068012827b17fc117822d03dd04ee934824e82670c2409e410187e631ea078c0f10202147c07a911913d5040605980f101023f74518868f064e0a848e381c913f6208c5038fc129a6436c51240f1816600040788a310d1e0c9c15081c9216a436c4fd8a0702762892078cfdd01df058c0b98eba81cf402439f8fba808b16b40844021829e021c9b4808729d20d0c010800103b61152010c08702c6039c010808729d20d0c7ee8fef271e010c19f8455008a3d8a073c0e701de021ca748343001a03c40808043026610a2080c0f10686170c02140f1868603c47f785ed00864aac8d640f1868603c407380ef035a008404394e9001a41bc7f785ff088a010c08081338dbe16cc09941019116391419f40f181ce06b400040e785e2021c00681af00a622b41db94e9068605d409993272359008604383430041021e04380e701e20d0c187842902e903c604389830686021c82c9202810f0d0c02183431f9a003421485c30d8e03c48ad8101264e1a5488b80010552021c67d40f186863f34214817905e206840c49117008a057c078418986863f3421486df0b8600345a685b3264e06ba078c0f1058a2c620bcc3431f9a03840d78175264e10a20bac343008505c640d8cfb060905161ad84b0826732540be8ca28263088c2b0412b804e00b435b82d281ab037406a8d8c8243147c07a411fa25e0dd430d9141082e0f1492940f7a5d603da08ed07b0f1247e208cc6d71046426461a40fb8d52174a07bc5a72782169207ac3e10d2e03c40d080f701e2068407a8ca681231a5434b86c7081202441de804e81ef4f5c6b28c7a81e303c407a80a51d723f7448b40f581f64a22078c3e103f63ba2048c697023200bc245809081db359c7c583a11f290206199808081b714a40a240d38d9209f2067c14d080d025e2fe8096817f1b2c12340b7890e0daa044c55304dd021614c946280d70d2c006834c80cb0c84690400f96d606745dd400d81da00342308a37236a427c05f8345001e0d1c2f582d7043e033c04286df223a0ac404493f10b86120c03585ab016e01940be8da71cae38240cc85c0810b00340768347017e0d14230821f236a0214067d2e71fbe02f2065c9df063628d205fc143001a28fa044c3450dbe4e9a043c6df0b91017e7a98f790d763dfa006c05f068a4c9c00680858852003a040c429008501c6334829680bf017c0d58345068e0a5418682b128b206ec6a140659b0e05f4724400d868e0d1403280710d3a017c0d580ed008209741058a53119606d428586b5001a0fcc9e6867b22e60e2c0ed84e480e31a7481c8681182a155425a406581da06ac032807111420972038c065068a0dcc020903b04b901961a28347057e2f7c1488373044d017e02f80e500c9017e0d5806d00e20d1403293cf068e09dc02f851d2406010c0b1850b00b2020453880850b521e8c4018fc1290608c2042c231016e05d47598e9b0d763af202fc05f068a01949e78071046206ac036850b0d3a03b41a38d131eb63eac35d8fb3010a02ac90c8979009e156c1ac936c81032dcc5338321154901c61a2932680cb0d14993806480d7362c0594065868a017c7ef842880bf0d14021405980b20c8418e8a9c80b3) (ReplayFast.packedGroup 6 0x234a02ec0ed00ba01c60388bd70d62477405ac009279e0002038c1f301da1b9c05a80e480bb03b40338bd7140e07cc53f83290c2a01c402e8159198e4724059407183e6041c182861b0c4a01c43468bc881db2d4c53f82c703e503965038bd721b604440728bcc816b20d485c80b481cb09d456840b983e602d67df8a7e81370f6c85c9070810b1a1c93b8823213201944eb829313a101fe078830480cf08ec00d403780da0d4200dd08d16aa1ac437c81db003605640968d551d7246ac07b401b8d621be40ed801b0f6642345aa89b7144627e4502812d1ef637fc12a87068037423400d807f006e08cc1118085194d00de3a28067001a004c5aa908d003600dc3d980b51832075c04d820706321dd4072409b9d5209446de407f80fe02e40b14085a11a006c04d813100ce0034042409ba11a006c2a8807f211a1ecc1cd80eb16aa2374076855103b614ec07a8f7b1f563ae473d87f72a4d01fe846801b00fe088c2b093e1288d01fe846801b04461ecc9e6897b02c61ac483f86b9060e026a033d08d00362d5401b80ef026606340b1908d27b21ac43d9807f00cd03be846801b023a02e492185510d622d5401b87b30d92058c0068d1d07e60fd4965866f005a35b41a182d929b6324a05cc6b10f66423483f829501de1d1201bc0372402088a042c0850f6642345aa80b50172266413d801281732d5484687b3010a02d449a825716aa1ecc05c85670772181c009827b199a265a05cc9d7133e0b1c0e240b5817226c44da8849016a26ba12bc1e30025093e7748b671ef5093627980f1076103de07b8132828b2cf40568b41028a0ddc4e7424ba32615d44159321258502b60568b35167a093402e89cf16762d543d98b310496275a056cb3d049a017405689ce849b2cf459d908d028a1a1c4e78b35222a446c59841d98d320762041c0831a260fca040c5eb05ae294425a400b8016020209bc00b026d081e0058206801f002c00741e38016078a123c00b061508c600582308033002c00c42438016114211ec00b063d01660058058846f002c891422d80162f2a112c00b1439087e00591ac843b002c4414213801621fa105c00b1411081600589fc8403002c4dd41fd80162a820fdc00b174507e60058bbe83e7002c5ea41ef801628c20f6c00b16dd07ae0058bea83a3002c59341cf801628d20e4c00b13b907160058a26837b002c57641bb8016304a0dac00b145906c60058bd08353002c5fd41a380162eea0cfc00b15d106760058c108327002c5b54191801630120c5c00b0665062600589ca82f7002c52a417380162e7a0b2c00b13d905160058b3e827f002c5214135801629e2097c00b1349042e0058a9c8203002c50f40cb8016032c4e640e980161494282822281a337bc0688f76819b002c29240c581fa0582038c6d110463f04a3f882b0fae044486d8ad10c8e2f3201bd1212402158200bc00b0a4e005c29d80371156033407b85510a9e01c40628d5d07da1152062c10101ed01c607b825700e202346ae8343018901c60b1830701ee4dbc00388ab0976040426c84e107da03a410b8021001a01c47ad801325d63eac06a81fd007604fc57e8fa482034dbc6aa40f781ee0fdca238385031903de9148d5d03190336005803702aa14a429380cd146a27f446d8a30819b14a429380cd0fbe15143e9882d1f7e2682066c9ff07a2145c3e9882d00733efc4d34037801603dc01c80171cf6040400584bb01ee005c01c8e7b1d7203e401b8dff0a763ba40669235025e1d3a080ceb901f212ec29d85510a9e3e9409a8faa81ef002c01c8017006e201a01cc00b002e03d42a8800d0026133c27084d9097614ec07b835f00423e9406e8fab1eb600dc72981fd027e001c01c8afc81ef344c20240f59a260402056c48109e6164202fc615043a1e043118236804b1a6402f400b804a002a048c5331dd5022e9de8161020622e2043c0011ef9017e7fa803101ed0096043851f0216156c2b091190116473c89480250e1e3f7407a805f13ce0ce459b40258d8e473c28f810b0d2a021c2b0814506c6156c88c808b004a3f743fe809101590516258804f081902b607a8afe81230244043851f0216156c88c808b02c6245c07a8ea914b20ce44ca4091810e147c085855b2232022c01287db02c603d411a8ea913d20ce459d40878d2a44fc04491290216021c0a284b2810f02248e78d6501221544056405f8356058c043802500be4a7c00680f3240614847bd4157a39226f2078c0e501e2002400080251462010c19091c513b503c69218025146228cc14e87d70c4a181c0ab89b913460ca44708767140e1a9c0784157934628cc072802505ee28c4194819104f62384021844b0026281c01f800d124903c60938a2481cb039405991c501ca02cc8e789db14620b1c4d140e581ca28cc14f80f081cb0094518860701ca02cc19392430a52281c295893913f50216846808482a70ce40ae816482930cec134818a825b454c01b412985de01aa090c51d08ce4f0a042c6b10f660a543a284b9010a4ef4a1581ea81df46ac04d40db92be3baa01ac6d30daa195c32c85d7006a0c0a04ac23b012901fe7b2807f14e902be9e68bb2815b42fc0b18ca68123042c28f855b0aba05240484041807204b43ad401582a62d12005cfdd0016058c0008ebb2232245c00a89411dd6))) (q (q (ReplayFast.packedGroup 6 0x4ef404591fb052a312c04982d9021613444a8817901822944052819f18ae05ca048c1db288d007e00f819f0122067431981b1036a1aa419d86eb106a0f6c3fc40918362019c0f58247090216440da401f836206d4055819d012207440a9819304ea3f7c86a819100320c540858155277a0c1405781a90486070c30894650df61f8c3f581a321321eec3b1864125b620042f081d7003e08fa057d4f7197605ca055c0912266019c00040918122067443d913300ce00240574091836231940c886ab238a064c0da833900321bac41a8fe9200e042a036c06b06a200de004803680c306349928132806f490c01b8061279a003403693cd001a2502030c00d006e02440068061015625045f28fb1124a550c6cb816d1d7502ae1a082d7001a036c03080ab10862f94492807f109e206a055c00d00db4e4c2504061801a01d40a0806101b500de006803701fe050403a40378682003413b806d007e34647be80ab0a0e00dc061832b20fe03b44e393a90d6e033c68140ab8a1201b60068fb1124a550c055806d120a2a1c200810702c6062c08b8b4e80db02ac00689251f6201b41db80e9090e119417540ab8682003449280b7015609dc076881b00fd03fe00680ff00c201d207fc00d01b601d206fc0df01ea04448da8151035e038407f9117007e13c40d08305023a049c26984411ec62eb45de81a30d421a1c7ea412781be044435b91d32082062a08ec0f5001103fea4492bb0f6603fa022c07500ee281451180451435044607a837e820b3df470081991cf903d62a785551f61037e177802081b301dc0e740bb828226240ed80f4816301ac010834e81470a1405d817680ef028c3eb81b50476080406c81b500ce01d403b804d08a6028c3eb87b10476080431485a9045a20441bc84230baa078c0f34077816204040f7806700ea06d488d820b00ee059494681b501461f5c11d820101b3239409740b183de028c3eb81b50476080431486050b72078c32640a38146019c03a40a3836a028c229804d0c7a14ec01e40a38fba1f442a180a302ca0f3c87f8fcf0cc208ec10081b502da05bc42b812e8147028c0e486b128be41fc0c481b5047608043148237025e04dc65d860b0202194440686ec81471f440518d090415028e3e880a30a5a536402640a385ea081c10a405f8c7e00f60828fc48007019c00181b513d21d94517400380ce02c4001869d00bd000e03380b10c0e189c20d85050a7612ec06c814b13de00f40448fa11a0e00e441587a90fae4a54a1294df0c9619441b180a30b5209dc0ff90f700060fcc65840d980ce4894058405f8d0a1a6403f80d900be1d942b689e681b327bc510829b226102c60588164807b14148d380171a260fcc01e40b180fe073c5f788390fae1ec42828487049206141bc822d0d66005c27240a79416181c0268d2b00fd01cea79804c80bf1d944e0404d80e6017c02686b128be01ec4f8807513f209344fd8205000240148c489f680f7017c0c389c313f2017c102945b13f627d406f899680e727e4039820524ee208c7e089ff290627ea039c0730409017e102805f00e71a1c4fd405f93f2013403a820524ee20a441687c90e1a017c4f889fb04a6408c4fa85a9225e01ec7f5405f90463fe44e8805f135e088405886c902fe3f0c4e1405f840a02c44fc86070d922744026807510be216c12289fb0d0e49dc41588290fae1f24053902313e205fc4e1828b063601cc4fb8623200a03643ba805f0c9613e427d81f108b61d6a053c9fb13f216a42d880a6816302c44ff4073890e2744102863b03d249047dc899707760e447f881c700e617f411581d913e902c64e880b10409029e92089f6809b013403389fe809b0134053804d13e252748e2890f13a1029e4f88205195e270a026d49d040a27e4303853b10b612ec4fd812d1386047493883270a3a20ac4f087e90ec21f5c02689f70222049c4e880a7135d04b607b8204823b005c01e850513f208144e181e506be49c48a184b110561fd44fa4111a38a516c4e1899713ea51944fb827505fa26ba07bc18702fe03bc0b18235193103be1f1807e81cb414c01a40b9948a28e4150813e80e3329c07a813a804725dc898401f84ee007a00dd3f506be35ba009c07f0026006c55180e303f9006e00d82f7002607f401186b128be02cc00091c700fe35144168a770e1a5032011c01303fa181c5208a6301ca01fa00dc01b00262a8c009807103f9004e05c827b004601fc077801703b6004c006896301ee06349c8898881ef3d9407a40ef80fe02e413d80ed802600340a0805da7221fb2011c05d004606ec19480b904f60bdc02180130012111c006891912c6112c492803f0a1d008e011823101da1f3403f40ed804601c40f640238172471403f833b010e02e48e2807f067603b401180171ef903b603f833b01660864314827b0c1605243548b59277e021c67a8bb7107207e42d481d70ec248e4a4c8243214a07ea05cc05d15de06f4038c0e300fd01763d9805d0036066a02ec6b10d920bbc9b6947311960fcc2c74023940e07cc182802301c62f5a011c02300ce0bda011ca0703e6069c05c8ad100ba2eac0388b5306420c14303802280e302e4568853b00e102e650381f30172208c7fc88d316a620b43868fc102222f5c358945f0d6214ec00083051a8a50345d540e598de) (ReplayFast.packedGroup 6 0x18cc10090d5040d007e00f820b00e6036200fc01f02ca0364a7b820a803f106c10580d903de1a8410e821307c2007c08086890dd220e441b87d70f92003c95785b904a6181427b84f50d7e52ec3d1816b2a2d007e1f0801d041603640f786a100ee429489783750dd201d429985a9106e13cc1c787c90236130c36180f9113e1cd438c935b1f1d0076105801d106a0f6c740401d81b207bc350801d0392436c37481c50c6609d4100401d804a007417a801f047900961458189003f03640f786a123de080486d8c650389007606c81ef0d4200743ea90e30606176c374401d81b2082c0f786a10dd2176496d4019906a234409740158d0e1a3c0594011a8c2019c0cd400f8032007c01280311046426400a87f917a607045de800f02b23f3c0908ba0801f009400f80190062208c84c800f002a07040ac882d0e861c34414877710561fa44c2898117da069c3fd8fcf07a6145c28a8181030615041d780d708be009c1ea86570cca121409c87b71f961cb43818011022606fc1554019804a003c0148305236620b43a1870d1046426403386b1002a056400e81c11f9e14540d387fb08fe06040c1854108960e1c087809f09e2000495b91890dfa00645bb8d3d0832129c9264029804a00540078035006600a40238043005a208c3469099226e07040228b50806b0054012801f006200d45b640478052010c41587b1004a0054007809511fe019c5a88b5721f6011688d8b488087009436a800e806700540ae80250066003a01ac82321323fe461a4033823200d2014c00f0c1a184c01480ac803b003c0128015003a096c36a8bc3104642643fc4025801e0c84012800f0652007c54f9461043d009618a801f16da034c2e1401f801e00541bb8304802b005400f804d16aa00cc4ec8a2f002a013400f800f238a0c144d089c70d0e2fe41929087140a20ac41484870a4e534c35b945b0fe61f240128a2280670bd4517800f060a2fe450280f70015005600a89a08063003c8578fc7004d005600a800f0c2a00cc31880310652003a019c9b7047628ba018d3650609005600a800f060a28140188bf9145d00c6033801e802b0f4400f800f0006005450d95071056464a017c3d10642056c07293aa805b2d7400a8144803f003c00f809b106a00b401786d3104642640188a2f054223ac86d87df009a288c0aa80332112048a019c02d0d66121c458821b000100c600786d31046426401889d928c2271c88d807b07a2145c0aa89a10b9610da018c00f0da6208c84c8064803f00bc00f8823006228bc007803306422762019c00f28c20c9c4e3401f801e464c898801e80630c5400790991f821f7c475815505f63f344ec402f801e1a1c182402d940a00bc4ec800f046a0c84016402f801e28140178a2f01f60ca44d0402f940a01d40079461060a00044e3918900660054022402d81ca3422014c01516b9009e5d0801517f900961cc8a1a803f27a400a8a1a803b003c3068a4d002a2f7200cc5171d020f445d44015804e005400c8ff5225e083c1ba801d0a3a308c258850d0b76057c024401da25e006400a801f003a00942f985fb1fea083c0e681b7004e0dd430d80290b7612c2014c02d05ce087c02885311a5e41fc0c54025803a3fd4897820f002a073401483750d32186c0d982ad078a551200ed12f003e006400a869900624f047fa820f039a00b4641802706ea0f84007858900860c142978d191f363e3c1c1801d0be6165408f821709220a8c9de92cb128100761f08375008614bc897869900624f047cd85891f1e0e0c3528e551fea083c0db85a9004a007420e8d9709e205f4627401f87ae00547fa912f041e015431c801e804f009c8978ff5041e00bc2e7863907ae005400fc00f03aa1b2c8dc801e804f006400a8ff5225e083c64192eb004e00bc2e780430a5e346435a869906ba085c24c811e80871ab431b8024805f3fd4897820f002a2d8a013cff5225e083c00a801916c614747fa912f041e0dd42e78027009e053447140278a3a3fd4897820f039a00a41ba8025009231a423880a8802b005401380590a3a006489785a9001e00bc5ab82c7150900be00783050d0e46cc41488230f924264811806516a1009e7fa81cb225e083c1ba861b004e33dc258867b0916015c1e380692282105c075808f00a616ec2869035150d009e7fa81cb225e083c34c8115022e01a40238078802b1b2c00c912f0c36010c2e380150b3640dc2cb8387013a0aca00ac019225e0dd434c832b00be00bc01380bf022a48640fa8c230a3a005202fc61b1fea0dd489780190396010c195828f0d9601a409e81dd00de0acc18886370b2a02341c3841705be14e424c823904222482021c28f1fea072c897820f06ea173c2dd83c50776486416f813d03ba023498e4019a8b6450c00c805900fa010a00fc18b008500667fa817f225e083c34c86b7090e06e410b400f803207ac00f80a5033a446c0da81a70156003c02f819e815702940ce801928c2066a052c0a5032641fc0da80a5032600640f591c50216087c0e880e702e632ec0d481d300024b62052c365067206d200cc01f014a061c0528305003e064c846819d036a1a840ae8019033e0b0c17f40198252319418a801922a9029600f8505003e06d40e883050d6e005c1198159025654cc010800d035a06ac40d8ebb02c6)) (q (ReplayFast.packedGroup 6 0x4b7412281df029e089c7398f0d01e639247bb80dd073e012c0fb8040800f00ec03580d1000d003e8e28295000a00449b494e90286008410192eb0076003c009802b029e3dec5278089000d004e8e292eb0042050c0028d4d035e445c064800781be053c7868f79000e39247a98f7703ee0492008cd5d0d960fcc0028778801f040c3a640058006001400787ed238a004c000400580223fbc2f6906f000a1b2c1d6800f069d004600780130012012400980090006003c3f6802b00260cac00780010051003e009800f238a0002007c00f238a0084002801d00064b74082800d00d600749b48307000a4b7400991b5062a00440a191ab0206410c63182d927ca000c53a88cf003e430c05c4013800a0054011800f003606ac07a801d20fe00941838343004e040c82182d929b6206c009402780360054002801d25ba00ca012c00d238a02c200dc0150466005400e800f0046001401293af0035009600187ed000632b4013939118ea063c6584023804a008c00a8005005e1d040d68930805f00bc00186cb035600840b3826b020900be3f68002804b008c00a8343000600743f68003068600ac06d4023802a0074001800500364b74082806b002a0074002801b01ea06ac18391ab22d20b640f08227090e528200fc13501c629ea00dc00300ba0d4200ac015000a076c8e8800300e200e42b0803d190a146200ac0170aa2152c83f8003035a003400286cb052a47140108015197a00b400cc0831a3900568d580bd05ae0824649800e800b00448e4829521aa001400a801b002e028c01a800d035603d401094e923560d9c16d8043004500560028fdf21aa011400191c9004a1adca9980150032069400f4015804a1adc0028229239254cc86a800d035a4f7c0ef822700c601148e480051fbe0c5486a80250d6e08a407a808b0126003c3038015105a1d0c003814f001a06b49ef81df044e0e7ca99936925d600ec01081a1097614ec0aa827501aa0604607945b0b920b2402d8648804b001486a80032392009400681ab01ea06b401094e923560d9c08291d3044e44ec33a846b010205c2012c005008a4354001810d003e4e4c02787ec803f43543658047009e36d41f9801e800b003c86a8fdf016a00dc00180050d6e00fc0458093013209b401987ed0286224402691170b3205c2002d1c921aa3f7c01b8025016a000c017802101be46ac0028104805f472486a8fdf006e009405a80470941001600291c90042427c8da82290d960004019801d26de024c320802f051a4dfc0b8902706de0334131402f8ba208941068170800b4dbc320822901c24f7c049909f236a1b2c00281710b9e45d40b0859d12ad00169b7909f085600bc00284b0809f024c0628db4808b472400890d5006a003401094e926d20114015814322d221740bb8c6300364f94681817a808b3f7c06f90d5239253a4010800d04ea0a541b382db008a000420e924f019a0fec3a98170808b472414a90d500420b6c1b38fdf01be53a400681ab035a089c021c6750bd6107404088f5077a076c0b84035a3923f7c86a8045006a010a022c04500da4724022800121aa3f7c0018019009a036a022d0d51fbe000c00c8047008a0244024804d805630f2024c0db0005011e9348d5d003d011686a8fdf00060d4400cc03706824e4c00c94470056076c3f64035a3924354971897b01fa088c0b080930069007e001801102ee006c00f4043806e009201ec061026100e69cc855103b6093c0014035a88e22ac00183f30319005600a86d080670414001403182c60072017c42f076e1612016c7690bda17d41148414803b00b468c83f3003a49a4224401d803a3aea016cebb00063df40ca8e7c805305040014005800a49b2013c1471eca040c269802702d2051c7b28fef0a0a00fc00740278bea17fc0638097087d009681894e906a1008e1138350803f1eb4263401d80063df40cb8e00803714d400b853880330b5c132818c8007000c033801a8007003c00c801d003e27bc01c88232132000c8888a0a8007006400e801f13de221c00d853b0976000c02694d3058201fa00fc01d0036006428e800f0c0e007c50580a7214a119c2408a2100721a3441588230ec24264141851313be178401183630822269c04f8329164209040ab89cc8047003c00c801d0036007c01c882b0fd2029c85280231441007e007801b0a3a007400c9143002e288401c882b0fd2007c1b18023a4fe28ca00fc50522e6013c258869d2a65006e00d91c5003e00744d389df058e006200dc01d003e00644e6868f00ea28cc00d8a0b021244942d489ef225e28842dc800e8037007c011801d003628a400088ce8047006400e801f139a1a3c02683d100461f4441585170da6055418a8fcd0195008e026801d003e0f4400c801b145227348e3802f1046277c84c8275217a269c4de86610d79006e007801d003e28cc03a8019003e00744e6927110561fcc31186070d1e1a8c14990050b6209c427884f300460de450589ef0496121c35b801b1441007e00f804d0c7a00f200fc019001e03c4343801124ee20ac3eb80750836351c2d487ab06f22044042401d803203bc007401981b207bc350801f0dd2003c00c81c910721fa400e81ef238a04bc0c480a128b6040200fc01d01b218cc318862b0402013484481c4803b00740aa80d9003e) (q (ReplayFast.packedGroup 2 0xc0008162801f0024001800103b6058c0384007801600160018001a38a001400e8001000a41dc1178295017600740ed86cb005a0b4400c4005a38a0014043800f238a001c0109031000a113c0c64007801e0b5c003818d09060d42003c005000e155c7bd4007a38a53a49b4800d001e0b5c9758005000e) (ReplayFast.packedGroup 1 0x70252000c19580010061000e002818a80030024008800f068600340ed801700060004005829f16724b2c0ba80828023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30662 : (runProg 6 (evenMask 217) (s30662,get4 s30662 0) p30662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s30662 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R Z5022 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1964,(R Z5861 u124 124),Z1964,Z1964⟩,⟨(R u117 Z2752 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4114 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1208 u32 32),(R Z5163 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6234,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2944 121),Z7297,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4489,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u61 61),(R Z5360 u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2267,Z6666,Z2267,Z2267⟩,⟨Z3320,Z7520,Z3320,Z3320⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4717 u120 120),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨Z2608,(R (R Z6847 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3589,(R (R Z7802 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z5046 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,Z5978,Z1984,Z1984⟩,⟨Z2806,Z7077,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z242 14),(R Z4170 u86 86),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1299,(R (R Z5190 u86 86) u124 124),Z1299,Z1299⟩,⟨(R u106 Z2176 106),(R Z6314 u95 95),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3000 57),(R Z7358 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4542 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u14 Z1510 14),(R Z5408 u120 120),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2388,(R Z6722 u95 95),Z2388,Z2388⟩,⟨Z3385,(R (R Z7587 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z758,(R (R (R Z4917 u79 79) u86 86) u120 120),Z758,Z758⟩,⟨(R u4 Z1822 4),(R Z5704 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,(R Z6897 u46 46),Z2659,Z2659⟩,⟨Z3645,(R (R Z7836 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3950,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R (R Z5070 u86 86) u124 124),Z1100,Z1100⟩,⟨Z2025,Z6074,Z2025,Z2025⟩,⟨(R u117 Z2848 117),Z7135,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4242 u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1336,Z5247,Z1336,Z1336⟩,⟨(R Z2210 u47 47),(R (R Z6398 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3075 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4652,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1643 96),Z5531,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6765,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3452,(R (R Z7672 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z875,(R Z4940 u79 79),Z875,Z875⟩,⟨(R u68 Z1860 68),Z5752,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2683,(R Z6937 u95 95),Z2683,Z2683⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4080 u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1156,(R (R Z5111 u86 86) u120 120),Z1156,Z1156⟩,⟨Z2055,Z6146,Z2055,Z2055⟩,⟨(R u57 Z2926 57),Z7191,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4304 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,(R Z5303 u120 120),Z1394,Z1394⟩,⟨Z2234,(R (R Z6530 u64 64) u128 128),Z2234,Z2234⟩,⟨(R Z3207 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4683 u124 124),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1706,(R Z5577 u120 120),Z1706,Z1706⟩,⟨(R Z2506 u128 128),Z6796,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3531,(R Z7733 u95 95),Z3531,Z3531⟩⟩,⟨⟨(R u91 Z952 91),(R Z4991 u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1924,Z5842,Z1924,Z1924⟩,⟨(R u53 Z2735 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1006 68),(R Z5027 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,(R Z5866 u124 124),Z1968,Z1968⟩,⟨(R u53 Z2756 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4118 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R Z5176 u86 86),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6258 u95 95),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2948 57),Z7301,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4502 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1481,(R Z5370 u124 124),Z1481,Z1481⟩,⟨(R u106 Z2272 106),(R Z6678 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3333,(R (R Z7536 u47 47) u95 95),Z3333,Z3333⟩⟩,⟨⟨Z707,(R Z4722 u124 124),Z707,Z707⟩,⟨Z1797,Z5679,Z1797,Z1797⟩,⟨Z2613,(R (R Z6862 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3596,Z7810,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z5050 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2003 u47 47),Z5992,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2810 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4186 u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1308,(R Z5204 u120 120),Z1308,Z1308⟩,⟨(R u106 Z2180 106),(R (R Z6346 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3011 57),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4598,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u14 Z1520 14),(R Z5414 u120 120),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2433,Z6732,Z2433,Z2433⟩,⟨Z3412,(R Z7628 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R Z783 u32 32),(R Z4921 u79 79),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1831 4),(R Z5721 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,Z6901,Z2666,Z2666⟩,⟨Z3675,(R (R Z7842 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4053 u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1131,(R Z5077 u86 86),Z1131,Z1131⟩,⟨Z2029,Z6094,Z2029,Z2029⟩,⟨Z2878,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z334,Z4258,Z334,Z334⟩,⟨Z1340,Z5261,Z1340,Z1340⟩,⟨Z2219,(R (R Z6446 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7443 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4660 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5538 u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2482,Z6774,Z2482,Z2482⟩,⟨Z3465,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z890,(R (R Z4949 u79 79) u124 124),Z890,Z890⟩,⟨Z1865,(R Z5804 u124 124),Z1865,Z1865⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6943 u47 47),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4094 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1165,(R Z5129 u86 86),Z1165,Z1165⟩,⟨Z2060,Z6162,Z2060,Z2060⟩,⟨(R u121 Z2930 121),(R Z7199 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4394,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5308 u120 120),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2238,(R (R Z6568 u64 64) u128 128),Z2238,Z2238⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4692,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1736 u42 42),(R (R Z5581 u120 120) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6804,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3539,(R (R Z7747 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4998 u79 79) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1943,(R (R Z5847 u120 120) u124 124),Z1943,Z1943⟩,⟨(R u117 Z2739 117),Z6999,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R (R Z5038 u79 79) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,(R Z5871 u120 120),Z1972,Z1972⟩,⟨(R u53 Z2760 53),Z7062,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4126 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),(R (R Z5180 u86 86) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2163 106),(R Z6278 u46 46),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2955 57),Z7305,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z446 14),Z4511,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1498,Z5389,Z1498,Z1498⟩,⟨(R u45 Z2313 45),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3351,(R Z7562 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z713,(R (R Z4905 u79 79) u86 86),Z713,Z713⟩,⟨Z1805,Z5693,Z1805,Z1805⟩,⟨Z2636,(R (R Z6878 u46 46) u47 47),Z2636,Z2636⟩,⟨Z3620,(R (R Z7817 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u86 86),(R (R Z5054 u79 79) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2011,Z6010,Z2011,Z2011⟩,⟨(R u53 Z2820 53),Z7112,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z281,Z4218,Z281,Z281⟩,⟨Z1319,Z5226,Z1319,Z1319⟩,⟨(R u106 Z2184 106),Z6358,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7388 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4606 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1539 96),Z5521,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6738,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3420,Z7641,Z3420,Z3420⟩⟩,⟨⟨Z811,(R Z4928 u79 79),Z811,Z811⟩,⟨(R u4 Z1837 4),Z5737,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2671,(R Z6914 u47 47),Z2671,Z2671⟩,⟨Z3684,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4060 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R Z5084 u86 86) u120 120),Z1137,Z1137⟩,⟨Z2036,Z6106,Z2036,Z2036⟩,⟨(R Z2883 u64 64),(R (R Z7167 u46 46) u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4286,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1377 91),(R Z5282 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2223,(R Z6478 u46 46),Z2223,Z2223⟩,⟨(R (R Z3180 u61 61) u64 64),Z7451,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4670,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5555 u120 120),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2489,Z6781,Z2489,Z2489⟩,⟨Z3489,(R (R Z7702 u47 47) u95 95),Z3489,Z3489⟩⟩,⟨⟨Z914,(R Z4968 u79 79),Z914,Z914⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5812 u120 120),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6957,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4100 u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1179 u95 95),(R Z5136 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2071,Z6178,Z2071,Z2071⟩,⟨(R u121 Z2935 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4414,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5312,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2242,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2242,Z2242⟩,⟨(R (R Z3237 u47 47) u61 61),Z7501,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4698 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u106 Z1749 106),(R Z5585 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2560,(R (R Z6828 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3548,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u4 Z976 4),(R Z5003 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1951,(R Z5851 u124 124),Z1951,Z1951⟩,⟨(R u117 Z2743 117),Z7010,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z5042 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,Z5962,Z1976,Z1976⟩,⟨(R u117 Z2784 117),Z7071,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4154 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5184 u86 86) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2169 106),(R (R Z6292 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7342 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4530,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u14 Z1506 14),Z5402,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩,⟨⟨Z722,(R (R Z4912 u79 79) u86 86),Z722,Z722⟩,⟨Z1815,(R Z5699 u124 124),Z1815,Z1815⟩,⟨Z2646,(R (R Z6883 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3637,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,(R Z5062 u86 86),Z1090,Z1090⟩,⟨Z2020,(R (R Z6026 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u117 Z2844 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z304,Z4234,Z304,Z304⟩,⟨Z1326,(R Z5231 u120 120),Z1326,Z1326⟩,⟨(R u106 Z2188 106),Z6377,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3066,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u4 Z561 4),Z4614,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1569,Z5527,Z1569,Z1569⟩,⟨(R (R Z2453 u79 79) u109 109),Z6746,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3427,(R Z7658 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4934 u79 79) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R (R Z5747 u120 120) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z6925,Z2677,Z2677⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4076 u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1152,(R Z5103 u86 86),Z1152,Z1152⟩,⟨Z2046,Z6126,Z2046,Z2046⟩,⟨(R u57 Z2918 57),Z7173,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4298 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5299 u120 120),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2228,Z6506,Z2228,Z2228⟩,⟨Z3203,(R (R Z7467 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u45 (R u14 Z603 14) 45),(R Z4678 u120 120),(R u45 (R u14 Z603 14) 45),(R u45 (R u14 Z603 14) 45)⟩,⟨(R u65 Z1692 65),(R Z5569 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z6788,Z2498,Z2498⟩,⟨Z3503,(R Z7728 u46 46),Z3503,Z3503⟩⟩,⟨⟨Z924,(R (R Z4975 u79 79) u120 120),Z924,Z924⟩,⟨(R u117 Z1903 117),Z5816,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4108 u79 79) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1183,(R Z5146 u86 86),Z1183,Z1183⟩,⟨(R Z2080 u120 120),(R Z6222 u47 47),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2939 121),(R Z7288 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4478,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1449,Z5352,Z1449,Z1449⟩,⟨Z2259,(R Z6642 u47 47),Z2259,Z2259⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7509 u47 47),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u14 Z664 14),Z4706,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1765,(R Z5660 u124 124),Z1765,Z1765⟩,⟨Z2599,Z6843,Z2599,Z2599⟩,⟨Z3582,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5008 u79 79) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1959,(R (R Z5857 u120 120) u124 124),Z1959,Z1959⟩,⟨(R u117 Z2748 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R Z5024 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,(R (R Z5863 u120 120) u124 124),Z1965,Z1965⟩,⟨Z2753,(R (R Z7036 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),(R Z4115 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),(R Z5164 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6250,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2945 121),(R Z7298 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4490,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),Z5362,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2268 u42 42),(R (R Z6669 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3321,(R Z7522 u95 95),Z3321,Z3321⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z4718 u120 120),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1789,(R Z5676 u120 120),Z1789,Z1789⟩,⟨Z2609,(R Z6850 u95 95),Z2609,Z2609⟩,⟨Z3591,Z7803,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),(R (R Z5047 u79 79) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1998 u47 47),Z5982,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2807 53),(R Z7078 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z243 14),(R (R Z4174 u86 86) u120 120),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1300,(R (R Z5191 u86 86) u124 124),Z1300,Z1300⟩,⟨(R u106 Z2177 106),Z6326,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3001 57),(R Z7359 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4546,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u14 Z1517 14),(R Z5409 u124 124),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u106 Z2391 106),Z6725,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3386,(R (R Z7596 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z759 14),(R (R (R Z4918 u79 79) u86 86) u124 124),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u4 Z1825 4),(R Z5705 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,(R Z6898 u47 47),Z2660,Z2660⟩,⟨Z3647,(R Z7838 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3954,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R Z5071 u86 86),Z1101,Z1101⟩,⟨Z2026,Z6077,Z2026,Z2026⟩,⟨(R Z2857 u120 120),(R (R Z7136 u64 64) u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z330,(R Z4244 u124 124),Z330,Z330⟩,⟨Z1337,Z5249,Z1337,Z1337⟩,⟨(R Z2212 u47 47),Z6422,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3077 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4654,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1644 96),Z5533,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6767,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3456,(R (R Z7677 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z882,(R Z4941 u79 79),Z882,Z882⟩,⟨(R u68 Z1862 68),(R Z5798 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2684,Z6940,Z2684,Z2684⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4086 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1158,(R (R Z5112 u86 86) u124 124),Z1158,Z1158⟩,⟨Z2056,Z6150,Z2056,Z2056⟩,⟨(R u57 Z2927 57),(R Z7193 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4306,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1409,(R Z5304 u124 124),Z1409,Z1409⟩,⟨Z2235,(R (R Z6532 u64 64) u128 128),Z2235,Z2235⟩,⟨(R Z3208 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4684 u124 124),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1712,(R Z5578 u124 124),Z1712,Z1712⟩,⟨Z2507,(R Z6797 u95 95),Z2507,Z2507⟩,⟨Z3534,(R (R Z7737 u46 46) u95 95),Z3534,Z3534⟩⟩,⟨⟨(R u91 Z954 91),(R Z4993 u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1925,(R Z5843 u120 120),Z1925,Z1925⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6989 u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R Z5028 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,(R Z5867 u124 124),Z1969,Z1969⟩,⟨(R u53 Z2757 53),Z7053,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4120 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5177 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6266,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2950 57),Z7302,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1495 u95 95),Z5371,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2279 106),Z6682,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3335,(R Z7537 u95 95),Z3335,Z3335⟩⟩,⟨⟨Z708,(R Z4723 u124 124),Z708,Z708⟩,⟨Z1799,(R Z5689 u120 120),Z1799,Z1799⟩,⟨Z2623,Z6872,Z2623,Z2623⟩,⟨Z3610,(R (R Z7811 u64 64) u128 128),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5051 u79 79) u120 120) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,(R Z5994 u95 95),Z2007,Z2007⟩,⟨(R u53 Z2817 53),Z7093,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4190,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1310,(R Z5205 u124 124),Z1310,Z1310⟩,⟨(R u106 Z2181 106),(R (R Z6348 u64 64) u128 128),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3013 57),(R (R Z7376 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z546,Z4600,Z546,Z546⟩,⟨(R u96 Z1527 96),(R Z5415 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2435,Z6733,Z2435,Z2435⟩,⟨Z3413,(R (R Z7632 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u96 Z803 96),(R Z4923 u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1833 4),(R Z5722 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z6902,Z2667,Z2667⟩,⟨Z3680,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4054 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,(R Z5079 u86 86),Z1132,Z1132⟩,⟨Z2030,(R (R Z6098 u64 64) u128 128),Z2030,Z2030⟩,⟨(R Z2880 u64 64),(R (R Z7151 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4266,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1369 91),Z5263,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2220,Z6450,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7448,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4662 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5539 u124 124),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2484,(R Z6775 u46 46),Z2484,Z2484⟩,⟨Z3467,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z899,(R Z4950 u79 79),Z899,Z899⟩,⟨Z1871,Z5806,Z1871,Z1871⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z6945 u64 64) u128 128),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4095 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1167,(R Z5132 u86 86),Z1167,Z1167⟩,⟨Z2061,(R (R Z6166 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u121 Z2932 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4398,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5309 u120 120),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2239,(R Z6577 u95 95),Z2239,Z2239⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4694 u120 120),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u106 Z1743 106),(R Z5582 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6805 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,(R (R Z7753 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z966,(R (R Z4999 u79 79) u124 124),Z966,Z966⟩,⟨(R Z1945 u46 46),(R Z5848 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2740 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R (R Z5039 u79 79) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,(R Z5872 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R Z7064 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4134 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),(R Z5181 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2164 106),(R Z6282 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2977 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4518,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1499 u95 95),(R Z5399 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3352,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z716,(R (R Z4907 u79 79) u86 86),Z716,Z716⟩,⟨Z1808,(R Z5695 u124 124),Z1808,Z1808⟩,⟨Z2639,(R Z6879 u46 46),Z2639,Z2639⟩,⟨Z3632,(R (R Z7822 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5055 u79 79) u124 124),Z1082,Z1082⟩,⟨Z2012,(R Z6014 u46 46),Z2012,Z2012⟩,⟨(R u53 Z2821 53),(R Z7115 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z301,Z4228,Z301,Z301⟩,⟨Z1320,Z5228,Z1320,Z1320⟩,⟨(R u106 Z2185 106),Z6362,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3039 121),(R (R Z7391 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4608 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5523,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6742,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3422,(R (R Z7642 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z819 1),(R Z4930 u79 79),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1838 4),(R Z5739 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2672,(R (R Z6916 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3686,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4066 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1143,(R (R Z5085 u86 86) u124 124),Z1143,Z1143⟩,⟨Z2038,Z6110,Z2038,Z2038⟩,⟨(R u57 Z2914 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4290,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1381 91),(R Z5294 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2224,Z6486,Z2224,Z2224⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7452 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4672,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5556 u124 124),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2491,Z6783,Z2491,Z2491⟩,⟨Z3491,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R Z915 u86 86),(R Z4970 u79 79),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z5813 u120 120),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2721 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4102 u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1180 u95 95),(R Z5137 u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2077 u120 120),Z6190,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2936 121),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z384,Z4418,Z384,Z384⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5336 u120 120),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2248,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2248,Z2248⟩,⟨Z3254,Z7502,Z3254,Z3254⟩⟩,⟨⟨(R u14 Z658 14),(R Z4699 u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u106 Z1752 106),Z5586,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2576,(R Z6836 u47 47),Z2576,Z2576⟩,⟨Z3550,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z978 4),(R Z5005 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1952,(R Z5854 u124 124),Z1952,Z1952⟩,⟨(R u117 Z2744 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1030 53),(R (R Z5043 u79 79) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1977,Z5966,Z1977,Z1977⟩,⟨(R u117 Z2785 117),Z7072,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4162 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5187 u86 86) u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2173 106),Z6306,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2981 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z493,Z4534,Z493,Z493⟩,⟨Z1507,Z5403,Z1507,Z1507⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z6710 u64 64) u128 128),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3359,Z7576,Z3359,Z3359⟩⟩,⟨⟨(R Z727 u47 47),(R (R Z4914 u79 79) u86 86),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨Z1816,Z5701,Z1816,Z1816⟩,⟨Z2647,Z6886,Z2647,Z2647⟩,⟨Z3641,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1091,(R Z5064 u86 86),Z1091,Z1091⟩,⟨Z2021,Z6030,Z2021,Z2021⟩,⟨(R u117 Z2845 117),(R Z7128 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z317,(R Z4237 u120 120),Z317,Z317⟩,⟨Z1328,(R Z5232 u124 124),Z1328,Z1328⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨Z3072,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z563 4),Z4618,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1573,(R Z5528 u120 120),Z1573,Z1573⟩,⟨Z2454,(R (R Z6747 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3428,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),(R Z4935 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R Z5748 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,(R Z6928 u46 46),Z2678,Z2678⟩,Z3716⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4077 u79 79),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1153,(R Z5106 u86 86),Z1153,Z1153⟩,⟨Z2050,Z6130,Z2050,Z2050⟩,⟨(R u57 Z2920 57),(R Z7179 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4301 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5300 u124 124),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2230,Z6510,Z2230,Z2230⟩,⟨Z3204,(R (R Z7473 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u45 (R u14 Z609 14) 45),(R Z4680 u120 120),(R u45 (R u14 Z609 14) 45),(R u45 (R u14 Z609 14) 45)⟩,⟨(R u65 Z1694 65),Z5571,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u128 128),(R Z6790 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3505,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4976 u79 79) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1907 117),Z5838,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z6971,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4110 u79 79) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1186,(R Z5147 u86 86),Z1186,Z1186⟩,⟨(R Z2081 u120 120),Z6226,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2940 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4479,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1450,Z5354,Z1450,Z1450⟩,⟨Z2261,Z6646,Z2261,Z2261⟩,⟨(R (R Z3261 u95 95) u128 128),Z7510,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4713 u120 120),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1771,Z5661,Z1771,Z1771⟩,⟨Z2601,(R Z6844 u46 46),Z2601,Z2601⟩,⟨Z3585,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5009 u79 79) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1961,(R Z5858 u120 120),Z1961,Z1961⟩,⟨(R u117 Z2749 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R (R Z5025 u79 79) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,(R Z5864 u120 120),Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z7038,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4116 u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1216 96),(R (R Z5174 u86 86) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6254,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨Z2946,Z7299,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),Z4494,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1473 u61 61),Z5366,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u106 Z2269 106),(R (R Z6670 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3327,(R (R Z7530 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4719 u120 120),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1790,(R Z5677 u124 124),Z1790,Z1790⟩,⟨Z2610,(R (R Z6852 u46 46) u95 95),Z2610,Z2610⟩,⟨Z3594,Z7806,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1043 53),(R (R Z5048 u79 79) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2000,Z5986,Z2000,Z2000⟩,⟨(R u53 Z2808 53),(R Z7079 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z4178 u86 86) u124 124),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1302,(R Z5192 u86 86),Z1302,Z1302⟩,⟨(R u106 Z2178 106),Z6330,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3002 57),Z7360,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4550,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1518,(R (R Z5412 u120 120) u124 124),Z1518,Z1518⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6727 u46 46),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3388,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z760 14),(R (R Z4919 u79 79) u86 86),(R u14 Z760 14),(R u14 Z760 14)⟩,⟨(R u4 Z1827 4),(R Z5706 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,Z6899,Z2661,Z2661⟩,⟨Z3651,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4050 u79 79) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,(R Z5072 u86 86),Z1129,Z1129⟩,⟨Z2027,Z6078,Z2027,Z2027⟩,⟨Z2869,(R (R Z7141 u46 46) u95 95),Z2869,Z2869⟩⟩,⟨⟨(R Z332 u79 79),Z4246,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1338,Z5251,Z1338,Z1338⟩,⟨(R Z2215 u47 47),Z6426,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3078 u64 64),Z7439,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4656,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1646 96),Z5535,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6769,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3458,(R (R Z7681 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z885,(R Z4945 u79 79),Z885,Z885⟩,⟨(R u68 Z1863 68),(R Z5799 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2690,Z6941,Z2690,Z2690⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4088 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,(R Z5113 u86 86),Z1161,Z1161⟩,⟨Z2057,(R Z6154 u46 46),Z2057,Z2057⟩,⟨(R u57 Z2928 57),Z7197,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4310,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1410,Z5306,Z1410,Z1410⟩,⟨Z2236,Z6562,Z2236,Z2236⟩,⟨Z3209,(R (R Z7483 u46 46) u47 47),Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4686,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1734 u42 42),Z5579,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6802 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3536,(R Z7739 u95 95),Z3536,Z3536⟩⟩,⟨⟨Z956,(R Z4995 u79 79),Z956,Z956⟩,⟨Z1931,(R Z5844 u124 124),Z1931,Z1931⟩,⟨(R u117 Z2737 117),Z6990,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R Z5036 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,(R (R Z5869 u120 120) u124 124),Z1970,Z1970⟩,⟨(R u53 Z2758 53),Z7056,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4122 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5178 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2123 121),Z6270,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R Z7303 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z436,Z4509,Z436,Z436⟩,⟨(R Z1496 u95 95),(R Z5387 u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2281 106),(R (R Z6686 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3337,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z710,(R Z4726 u124 124),Z710,Z710⟩,⟨Z1802,(R Z5690 u124 124),Z1802,Z1802⟩,⟨Z2634,(R (R Z6873 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3611,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R Z5052 u79 79) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2008,Z6002,Z2008,Z2008⟩,⟨(R u53 Z2818 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4198,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1313,Z5223,Z1313,Z1313⟩,⟨(R u106 Z2182 106),Z6350,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3036 121),(R Z7379 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4602,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1530 96),(R Z5416 u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2444,Z6734,Z2444,Z2444⟩,⟨Z3415,(R Z7634 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u96 Z804 96),(R Z4925 u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1834 4),(R Z5734 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,(R Z6908 u95 95),Z2668,Z2668⟩,⟨Z3682,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4056 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R Z5081 u86 86),Z1134,Z1134⟩,⟨Z2032,(R (R Z6100 u64 64) u128 128),Z2032,Z2032⟩,⟨(R Z2881 u64 64),Z7161,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4270,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1370 91),Z5267,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2221,Z6469,Z2221,Z2221⟩,⟨Z3158,(R Z7449 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z587 68),(R Z4664 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5552,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2485,Z6777,Z2485,Z2485⟩,⟨Z3469,(R (R Z7687 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R Z911 u86 86),(R Z4951 u79 79),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1874 53),(R Z5808 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2716 u124 124),Z6953,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4096 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1176 u95 95),(R (R Z5134 u86 86) u120 120),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2065,(R (R Z6168 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u121 Z2933 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4406 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1420 u32 32),(R Z5310 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2240,(R Z6594 u95 95),Z2240,Z2240⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7488 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4696 u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1744,(R Z5583 u120 120),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6823,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3546,(R (R Z7758 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z970,(R Z5000 u79 79),Z970,Z970⟩,⟨(R Z1948 u46 46),(R Z5849 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2741 117),(R Z7007 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1016 68),(R Z5040 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,Z5954,Z1974,Z1974⟩,⟨(R u53 Z2762 53),Z7066,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4142 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5182 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2166 106),Z6286,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7316 u46 46),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4526,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1500,(R Z5400 u124 124),Z1500,Z1500⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z6702 u47 47),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3353,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z717,(R (R Z4909 u79 79) u86 86),Z717,Z717⟩,⟨Z1813,Z5697,Z1813,Z1813⟩,⟨Z2644,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2644,Z2644⟩,⟨Z3633,(R (R Z7826 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z1087,(R Z5056 u79 79),Z1087,Z1087⟩,⟨Z2014,(R Z6018 u47 47),Z2014,Z2014⟩,⟨(R u53 Z2822 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z302,Z4230,Z302,Z302⟩,⟨Z1322,Z5229,Z1322,Z1322⟩,⟨(R u106 Z2186 106),(R Z6366 u95 95),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7392 u46 46) u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4610 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1567,Z5525,Z1567,Z1567⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6744 u46 46),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3424,Z7650,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R Z4932 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5741,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2673,Z6917,Z2673,Z2673⟩,⟨Z3689,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4068 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R Z5086 u86 86),Z1146,Z1146⟩,⟨Z2040,Z6114,Z2040,Z2040⟩,⟨(R u57 Z2916 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4291,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1387 91),(R Z5295 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2225,(R (R Z6490 u64 64) u128 128),Z2225,Z2225⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7456 u95 95),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4674,Z599,Z599⟩,⟨(R u1 Z1663 1),Z5567,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,Z6785,Z2493,Z2493⟩,⟨Z3496,(R (R Z7722 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R Z916 u86 86),(R Z4972 u79 79),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5814 u124 124),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2724 53),Z6965,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4104 u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1181 u95 95),(R (R Z5144 u86 86) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2078,Z6206,Z2078,Z2078⟩,⟨(R u121 Z2937 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,Z4470,Z387,Z387⟩,⟨Z1447,(R Z5337 u124 124),Z1447,Z1447⟩,⟨Z2250,(R (R Z6626 u64 64) u128 128),Z2250,Z2250⟩,⟨(R Z3258 u128 128),(R Z7503 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4700 u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u106 Z1755 106),Z5654,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2581,(R (R Z6838 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3563,(R (R Z7768 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z980 4),(R Z5006 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,Z5855,Z1954,Z1954⟩,⟨(R u117 Z2745 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R (R Z5044 u79 79) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1978,Z5970,Z1978,Z1978⟩,⟨(R u117 Z2787 117),Z7074,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z225,(R Z4164 u86 86),Z225,Z225⟩,⟨(R u121 Z1280 121),(R (R Z5188 u86 86) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2174 106),Z6310,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7353 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4538 u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u14 Z1508 14),(R Z5404 u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u106 Z2385 106),Z6716,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3373,(R (R Z7577 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4915 u79 79) u86 86),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1817,(R (R Z5702 u120 120) u124 124),Z1817,Z1817⟩,⟨Z2648,Z6889,Z2648,Z2648⟩,⟨Z3642,(R (R Z7832 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R Z5067 u86 86),Z1093,Z1093⟩,⟨Z2023,Z6046,Z2023,Z2023⟩,⟨(R u117 Z2846 117),(R Z7133 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z323,(R Z4238 u120 120),Z323,Z323⟩,⟨Z1331,Z5233,Z1331,Z1331⟩,⟨Z2197,Z6382,Z2197,Z2197⟩,⟨(R Z3073 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4649,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5529 u124 124),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2472,Z6749,Z2472,Z2472⟩,⟨Z3430,Z7661,Z3430,Z3430⟩⟩,⟨⟨Z864,(R Z4936 u79 79),Z864,Z864⟩,⟨(R u68 Z1857 68),(R Z5749 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2679,(R (R Z6931 u64 64) u128 128),Z2679,Z2679⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4078 u79 79),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1154,(R Z5109 u86 86),Z1154,Z1154⟩,⟨Z2052,(R Z6134 u95 95),Z2052,Z2052⟩,⟨(R u57 Z2921 57),(R Z7184 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4302 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5301,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2232,Z6514,Z2232,Z2232⟩,⟨(R Z3205 u128 128),(R Z7475 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u45 Z615 45),(R Z4681 u124 124),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u65 Z1698 65),(R Z5573 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u128 128),Z6791,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3527,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R Z942 u27 27),(R Z4977 u79 79),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1909 117),(R Z5839 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),Z6976,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4112 u79 79) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1203 u32 32),(R Z5159 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2082 u120 120),(R (R Z6230 u64 64) u128 128),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2942 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4486,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),Z5356,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2264 u42 42),(R (R Z6650 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3263 u95 95),(R (R Z7511 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4714 u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1782,Z5662,Z1782,Z1782⟩,⟨Z2602,(R Z6845 u47 47),Z2602,Z2602⟩,⟨Z3586,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z987 4),(R Z5010 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1962,(R Z5859 u120 120),Z1962,Z1962⟩,⟨(R u117 Z2750 117),(R Z7032 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R (R Z5026 u79 79) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1967,(R Z5865 u120 120),Z1967,Z1967⟩,⟨(R u53 Z2755 53),Z7042,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4117 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5175 u86 86) u124 124),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6256,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2947 57),Z7300,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4498 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1479,(R Z5369 u120 120),Z1479,Z1479⟩,⟨(R u106 Z2270 106),(R (R Z6672 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3331,(R Z7533 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z706,(R Z4721 u124 124),Z706,Z706⟩,⟨Z1796,Z5678,Z1796,Z1796⟩,⟨Z2611,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2611,Z2611⟩,⟨Z3595,(R (R Z7807 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z5049 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2001 u47 47),Z5990,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2809 53),Z7080,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,(R Z4182 u86 86),Z251,Z251⟩,⟨Z1305,Z5194,Z1305,Z1305⟩,⟨(R u106 Z2179 106),(R Z6334 u46 46),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3010 57),(R (R Z7361 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4594,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u14 Z1519 14),(R Z5413 u120 120),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2432,(R (R Z6730 u64 64) u128 128),Z2432,Z2432⟩,⟨Z3390,(R (R Z7622 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4920 u79 79) u86 86),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u4 Z1828 4),Z5707,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R (R Z6900 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3671,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4052 u79 79) u86 86),Z88,Z88⟩,⟨Z1130,(R Z5074 u86 86),Z1130,Z1130⟩,⟨Z2028,Z6082,Z2028,Z2028⟩,⟨Z2871,(R (R Z7142 u47 47) u95 95),Z2871,Z2871⟩⟩,⟨⟨(R Z333 u79 79),Z4250,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1339,Z5257,Z1339,Z1339⟩,⟨Z2216,Z6442,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7442,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4658 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),Z5537,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2481,Z6773,Z2481,Z2481⟩,⟨Z3462,(R Z7683 u46 46),Z3462,Z3462⟩⟩,⟨⟨Z888,(R (R Z4948 u79 79) u120 120),Z888,Z888⟩,⟨(R u68 Z1864 68),Z5801,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2695,(R Z6942 u46 46),Z2695,Z2695⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4093 u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1162,(R Z5114 u86 86),Z1162,Z1162⟩,⟨Z2058,(R Z6158 u47 47),Z2058,Z2058⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7198 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z371 68),Z4374,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5307 u120 120) u124 124),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2237,(R (R Z6566 u64 64) u128 128),Z2237,Z2237⟩,⟨Z3211,(R Z7484 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4690,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1735,Z5580,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6803 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u91 Z958 91),(R Z4996 u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1937,Z5846,Z1937,Z1937⟩,⟨(R u117 Z2738 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R Z5037 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,(R (R Z5870 u120 120) u124 124),Z1971,Z1971⟩,⟨(R u53 Z2759 53),Z7058,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4124 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),(R (R Z5179 u86 86) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6274,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7304 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,Z4510,Z440,Z440⟩,⟨(R Z1497 u95 95),Z5388,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2293 u124 124),(R (R Z6688 u64 64) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3341,(R (R Z7556 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z711,Z4730,Z711,Z711⟩,⟨Z1803,Z5692,Z1803,Z1803⟩,⟨Z2635,(R (R Z6877 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3613,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R Z5053 u79 79) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,Z6006,Z2010,Z2010⟩,⟨(R u53 Z2819 53),(R Z7109 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4206,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1317,Z5224,Z1317,Z1317⟩,⟨(R u106 Z2183 106),Z6354,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z3037 121),(R (R Z7387 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4604,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1533,Z5417,Z1533,Z1533⟩,⟨(R Z2448 u109 109),Z6736,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3417,(R Z7640 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4926 u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1836 4),(R Z5735 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2670,(R Z6913 u46 46),Z2670,Z2670⟩,⟨Z3683,(R (R Z7848 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4058 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R Z5082 u86 86),Z1135,Z1135⟩,⟨Z2033,Z6102,Z2033,Z2033⟩,⟨Z2882,(R (R Z7162 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z340 4),Z4278,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1375 91),(R Z5281 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2222,Z6470,Z2222,Z2222⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7450 u47 47),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4666,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5554,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2487,(R (R Z6778 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3471,(R (R Z7696 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R Z913 u86 86),(R Z4967 u79 79),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5811 u120 120) u124 124),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6956 u47 47),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4098 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1177 u95 95),(R (R Z5135 u86 86) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2067,Z6170,Z2067,Z2067⟩,⟨(R u121 Z2934 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4410 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5311 u124 124),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2241,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2241,Z2241⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7499,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4697 u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u106 Z1746 106),(R Z5584 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6827,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,(R (R Z7762 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z973 4),(R Z5001 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1949 u46 46),(R Z5850 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2742 117),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5041 u79 79),Z1023,Z1023⟩,⟨Z1975,Z5958,Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4146 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5183 u86 86) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2167 106),(R (R Z6290 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2979 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4529,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1505,Z5401,Z1505,Z1505⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3355,(R (R Z7566 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z719,(R (R Z4910 u79 79) u86 86),Z719,Z719⟩,⟨Z1814,(R Z5698 u120 120),Z1814,Z1814⟩,⟨Z2645,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2645,Z2645⟩,⟨Z3635,(R Z7828 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R Z5057 u86 86),Z1088,Z1088⟩,⟨Z2018,Z6022,Z2018,Z2018⟩,⟨(R u117 Z2843 117),Z7123,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z303,Z4232,Z303,Z303⟩,⟨Z1325,Z5230,Z1325,Z1325⟩,⟨(R u106 Z2187 106),Z6374,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7393 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4612 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1568,Z5526,Z1568,Z1568⟩,⟨(R Z2452 u79 79),(R Z6745 u47 47),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3425,(R (R Z7651 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4933 u79 79) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R Z5743 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,(R Z6923 u95 95),Z2675,Z2675⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4074 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,(R Z5087 u86 86),Z1151,Z1151⟩,⟨Z2044,Z6122,Z2044,Z2044⟩,⟨(R u57 Z2917 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4294,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5298,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2226,(R (R Z6492 u64 64) u128 128),Z2226,Z2226⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R Z7460 u64 64) u95 95) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u14 Z602 14),Z4676,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1689 65),(R Z5568 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,Z6787,Z2495,Z2495⟩,⟨Z3501,(R (R Z7726 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z917,(R Z4974 u79 79),Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z5815 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),Z6969,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4106 u79 79) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R (R Z5145 u86 86) u124 124),Z1182,Z1182⟩,⟨(R Z2079 u120 120),Z6210,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2938 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4477,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1448,Z5338,Z1448,Z1448⟩,⟨Z2252,Z6630,Z2252,Z2252⟩,⟨(R (R Z3259 u95 95) u128 128),Z7506,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4702,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1761,(R Z5659 u120 120),Z1761,Z1761⟩,⟨Z2582,(R Z6839 u95 95),Z2582,Z2582⟩,⟨Z3566,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z982 4),(R Z5007 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1957,Z5856,Z1957,Z1957⟩,⟨(R u117 Z2747 117),(R Z7024 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1033 53),(R Z5045 u79 79),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1981,Z5974,Z1981,Z1981⟩,⟨(R (R Z2805 u86 86) u120 120),Z7076,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z228,(R Z4166 u86 86),Z228,Z228⟩,⟨Z1288,(R (R Z5189 u86 86) u120 120),Z1288,Z1288⟩,⟨(R u106 Z2175 106),Z6312,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2999,Z7357,Z2999,Z2999⟩⟩,⟨⟨Z515,(R Z4540 u120 120),Z515,Z515⟩,⟨Z1509,(R Z5405 u124 124),Z1509,Z1509⟩,⟨(R u106 Z2386 106),Z6719,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3382,Z7586,Z3382,Z3382⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4916 u79 79) u86 86),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1818,(R Z5703 u120 120),Z1818,Z1818⟩,⟨Z2649,Z6895,Z2649,Z2649⟩,⟨Z3644,Z7835,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3898 u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R (R Z5069 u86 86) u120 120),Z1098,Z1098⟩,⟨Z2024,Z6054,Z2024,Z2024⟩,⟨(R u117 Z2847 117),(R Z7134 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4240 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1335,Z5234,Z1335,Z1335⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨(R Z3074 u64 64),Z7409,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4650,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1575 u27 27) u32 32),Z5530,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6764,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3451,(R (R Z7666 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z866,(R Z4938 u79 79),Z866,Z866⟩,⟨(R u68 Z1859 68),(R Z5750 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2681,Z6934,Z2681,Z2681⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4079 u79 79),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1155,(R Z5110 u86 86),Z1155,Z1155⟩,⟨Z2053,Z6142,Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4303 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5302,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2233,Z6526,Z2233,Z2233⟩,⟨(R Z3206 u128 128),Z7477,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4682 u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),Z5576,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u128 128),(R (R Z6792 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3530,(R (R Z7732 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u91 Z948 91),(R Z4978 u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1913 117),(R Z5840 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z6980,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4113 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R (R Z5162 u86 86) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,(R (R Z6232 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4488,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u61 61),(R Z5359 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2266 u42 42),Z6654,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3319,(R Z7518 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z4715 u120 120),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨Z1787,Z5674,Z1787,Z1787⟩,⟨Z2607,Z6846,Z2607,Z2607⟩,⟨Z3587,(R (R (R Z7796 u64 64) u95 95) u128 128),Z3587,Z3587⟩⟩,⟨⟨(R u4 Z989 4),(R Z5011 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,(R Z5860 u124 124),Z1963,Z1963⟩,⟨(R u117 Z2751 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30662 ok30662)
