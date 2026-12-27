import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s27422 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 1080966172666970166) (lf 12550758563) (lf 12550758563)) (node (lf 14698602707) (lf 1022431476971077688) (lf 14698602707) (lf 14698602707)) (node (lf 16175194321) (lf 936853186433122330) (lf 16175194321) (lf 16175194321))) (node (node (lf 13624254603) (lf 117656670355510) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 9150666026733141884986) (lf 11879702673) (lf 11879702673)) (node (lf 9150593986187843141784) (lf 122055186415628) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2039929) (lf 990882084149493796) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 1035953267681312868) (lf 1677910037) (lf 1677910037)) (node (lf 139650796044462) (lf 1135043460169924698) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 1044957168870948878) (lf 1859747) (lf 1859747)) (node (lf 3293443) (lf 1044942872669356092) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 1135024765384966188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 124805307432980) (lf 1663171) (lf 1663171)) (node (lf 893003) (lf 720658407778156566) (lf 893003) (lf 893003)) (lf 3440955))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 1117012562409111606) (lf 97318390292621) (lf 97318390292621)) (node (lf 134155184259268) (lf 1044959921273897028) (lf 134155184259268) (lf 134155184259268)) (node (lf 974947) (lf 792721499374354464) (lf 974947) (lf 974947))) (node (node (lf 3154255887) (lf 1080966174210916410) (lf 3154255887) (lf 3154255887)) (node (lf 4094107685) (lf 1080987063388209228) (lf 4094107685) (lf 4094107685)) (node (lf 9224362949183415074970) (lf 8117243010447808053262) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641238745) (lf 936853187238428710) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972878685320454294) (lf 1117024657909678192) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14161600707) (lf 1144052858850623584) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 936836688792256532) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 8560181070686570725444) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120682653817520134) (lf 1135032461966475308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947084) (lf 1022435872735952918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056431) (lf 792716001816215574) (lf 2056431) (lf 2056431)) (lf 3227975))) (node (node (node (lf 1171591) (lf 837764097616855084) (lf 1171591) (lf 1171591)) (node (lf 11142328842871013457958) (lf 138554572144694) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 122609976631495) (lf 738667307118788620) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 122056528592928) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 16912056325) (lf 9731956877) (lf 9731956877)) (node (lf 3825655849) (lf 139654889193548) (lf 3825655849) (lf 3825655849)) (node (lf 17114603743) (lf 8117288046444081840142) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703836) (lf 990888681219260464) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 120957017735308) (lf 139654889267326) (lf 120957017735308) (lf 120957017735308)) (node (lf 13490512067) (lf 1135043461646319728) (lf 13490512067) (lf 13490512067)) (node (lf 1908841) (lf 104465416192020) (lf 1908841) (lf 1908841)) (lf 3277089)) (node (node (lf 3825541157) (lf 1116988373153005614) (lf 3825541157) (lf 3825541157)) (node (lf 1071978771065159878) (lf 124807321747488) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175177957) (lf 972859988790181910) (lf 16175177957) (lf 16175177957)) (lf 3227993))) (node (node (node (lf 1253509) (lf 1144008872278605868) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 9150566947541339553850) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691792317210438467608) (lf 6789140486433576091660) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523817079) (lf 855775199671664676) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 138553095569413) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 9372062999808240975958) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321433) (lf 1044913185855340558) (lf 15101321433) (lf 15101321433)) (node (lf 17114800369) (lf 122058139205688) (lf 17114800369) (lf 17114800369))) (node (node (lf 1297089471455625232) (lf 8486340038001930223660) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047094345) (lf 124809469067276) (lf 7047094345) (lf 7047094345)) (node (lf 136904835916005) (lf 122058944577556) (lf 136904835916005) (lf 136904835916005)) (lf 3260721)) (node (node (lf 1400875) (lf 9150566940944269787182) (lf 1400875) (lf 1400875)) (node (lf 15101206729) (lf 1044959919126413348) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 6125039693076896153626) (lf 17114718439) (lf 17114718439)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 117653516156982) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 15235268668) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856689) (lf 999913476820959258) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476885643) (lf 126452763508790) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 9372062984415078187066) (lf 16174686381) (lf 16174686381)) (node (lf 12765696388745191374922) (lf 675618010907705358) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 13872496543863466164280) (lf 990896382632755236) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 1117018060839911524) (lf 2214797333) (lf 2214797333)) (node (lf 1564833) (lf 8855464099248444571744) (lf 1564833) (lf 1564833)) (node (lf 107598678076773038304280612) (lf 828744798566531092) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 1044949469739221052) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 8855419034664868462636) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698504331) (lf 15234203668) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 7969714098252183502870) (lf 909387) (lf 909387)) (lf 3309885))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1080987063388209206) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 1022435876628267088) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 999895885037305888) (lf 811059) (lf 811059))) (node (node (lf 783705509597364358) (lf 138550947823623) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4093943829) (lf 1035953265466703948) (lf 4093943829) (lf 4093943829)) (node (lf 191321265094732) (lf 6493947546356924235790) (lf 191321265094732) (lf 191321265094732)) (node (lf 16712016057) (lf 999907980068044838) (lf 16712016057) (lf 16712016057))) (node (node (lf 10404369013426299748362) (lf 138554572144647) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11953940559313576148996) (lf 9150666049822886068324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 792723697592205332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 1044957172494827588) (lf 3277077) (lf 3277077))) (node (node (lf 127005338427555) (lf 1135033561478119468) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027415695) (lf 1022405086678351898) (lf 14027415695) (lf 14027415695)) (node (lf 1859755) (lf 7674638250666331865110) (lf 1859755) (lf 1859755)) (lf 3440973))) (node (node (node (lf 204817) (lf 1026915281966759980) (lf 204817) (lf 204817)) (node (lf 97318524510351) (lf 139654889193526) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804653068439) (lf 6493929530858903093260) (lf 135804653068439) (lf 135804653068439)) (node (lf 1728691) (lf 1044939577892864032) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 139646903238732) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 8412724221582542372950) (lf 66524279136281) (lf 66524279136281)) (node (lf 17114587351) (lf 8560027918612425900046) (lf 17114587351) (lf 17114587351)) (node (lf 210015244730486) (lf 972881984928546864) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 14765260940) (lf 837764092583657516) (lf 14765260940) (lf 14765260940)) (node (lf 127008023044291) (lf 1022395190134030348) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 972878680487821332) (lf 62129454243913) (lf 62129454243913)) (lf 3260711)) (node (node (lf 7046897705) (lf 7896044228741662457902) (lf 7046897705) (lf 7046897705)) (node (lf 1071978771065127054) (lf 1022435873407041568) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15906676909) (lf 936853186164686870) (lf 15906676909) (lf 15906676909)) (lf 3359067))) (node (node (node (lf 1384593) (lf 1008901982968873006) (lf 1384593) (lf 1384593)) (node (lf 62125695672361) (lf 8855446063959214129210) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691900407449987383320) (lf 855775198061051916) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800679) (lf 855780697229885476) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243006692703223812) (lf 1035951068523839584) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 102816351084699) (lf 9150593986731289870426) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305049) (lf 990896381156360206) (lf 15101305049) (lf 15101305049)) (node (lf 2072825) (lf 122058542874680) (lf 2072825) (lf 2072825))) (node (node (lf 15100813457) (lf 9371783753541599313964) (lf 15100813457) (lf 15100813457)) (node (lf 14564270279) (lf 1022405085873045518) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915945) (lf 127558247841812) (lf 136904835915945) (lf 136904835915945)) (lf 3424565)) (node (node (lf 3154468899) (lf 8855464071760653877294) (lf 3154468899) (lf 3154468899)) (node (lf 16174948497) (lf 1044959919260631078) (lf 16174948497) (lf 16174948497)) (node (lf 17114718383) (lf 855771900465643546) (lf 17114718383) (lf 17114718383)) (lf 3457381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 136347495530550) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832836805) (lf 16846143548) (lf 14832836805) (lf 14832836805)) (node (lf 16175145169) (lf 855774099891585056) (lf 16175145169) (lf 16175145169))) (node (node (lf 9887652990688889487364) (lf 16912523318) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 450611) (lf 1117010363385823308) (lf 450611) (lf 450611)) (node (lf 12765696388194831515674) (lf 122055320305678) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16712130777) (lf 6789194543922755797030) (lf 16712130777) (lf 16712130777))) (node (node (lf 5972959257) (lf 1144039658604183652) (lf 5972959257) (lf 5972959257)) (node (lf 1450145) (lf 8855473106447699329120) (lf 1450145) (lf 1450145)) (node (lf 134705812644037) (lf 720660604922314772) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260681) (lf 127558247841852) (lf 3260681) (lf 3260681))) (node (node (lf 1026915284114751620) (lf 8412724198492798189612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140421) (lf 16846143508) (lf 51132727140421) (lf 51132727140421)) (node (lf 614443) (lf 6789140491931134230550) (lf 614443) (lf 614443)) (lf 3424579))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 8707655931444491223180) (lf 1080989262411497526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419007622332438) (lf 1044959922616074328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 7674674284960909033504) (lf 2056437) (lf 2056437))) (node (node (lf 3288473615) (lf 125353251864652) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751540088852) (lf 1144039658134208588) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 16980353243) (lf 7231817309306648477710) (lf 16980353243) (lf 16980353243)) (node (lf 1040507) (lf 8117396151526836600880) (lf 1040507) (lf 1040507))) (node (node (lf 14698111115) (lf 138555109187704) (lf 14698111115) (lf 14698111115)) (node (lf 15369576645) (lf 9372063007504822370404) (lf 15369576645) (lf 15369576645)) (node (lf 135805324288167) (lf 936838887815544852) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162395) (lf 999920078051573848) (lf 3162395) (lf 3162395))) (node (node (lf 1035923583082487942) (lf 9372026947921477763116) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14966988943) (lf 138003608715290) (lf 14966988943) (lf 14966988943)) (node (lf 9224444023323630321834) (lf 828744798835245078) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3244369))) (node (node (node (lf 598041) (lf 1080958476085460999) (lf 598041) (lf 598041)) (node (lf 96218744414351) (lf 1116994970222952506) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076770979996205891734) (lf 855768600991186956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991349) (lf 7674737335355692335136) (lf 991349) (lf 991349))) (node (node (lf 14027202705) (lf 1080981567239487574) (lf 14027202705) (lf 14027202705)) (node (lf 16711622825) (lf 1135032464785047638) (lf 16711622825) (lf 16711622825)) (node (lf 53332555800609) (lf 855780695753490446) (lf 53332555800609) (lf 53332555800609)) (node (lf 17114783967) (lf 7969885249331675054128) (lf 17114783967) (lf 17114783967))) (node (node (lf 1812127759) (lf 1026915279751790636) (lf 1812127759) (lf 1812127759)) (node (lf 4899528773) (lf 1022407284762116108) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 114354578489364) (lf 62129454227529) (lf 62129454227529)) (lf 3440941)) (node (node (lf 15637749927) (lf 9150422825756193669166) (lf 15637749927) (lf 15637749927)) (node (lf 62127843418185) (lf 1022413883442593828) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523751535) (lf 1044939577221775382) (lf 8523751535) (lf 8523751535)) (lf 3490139))) (node (node (node (lf 1646761) (lf 1080959577006932014) (lf 1646761) (lf 1646761)) (node (lf 91882494582086001678942224) (lf 8855464078357723643962) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384921) (lf 7674638245168773726220) (lf 14564384921) (lf 14564384921)) (node (lf 7986667575) (lf 855785095276462116) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 1117015860944044037) (lf 5838921751) (lf 5838921751)) (node (lf 1126002723126591642) (lf 9150612001129799385178) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709622460577) (lf 8117459183229922230286) (lf 123709622460577) (lf 123709622460577)) (node (lf 16712081633) (lf 999907981276004408) (lf 16712081633) (lf 16712081633))) (node (node (lf 11476967587) (lf 1080958476085723180) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 1022418280012775438) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 6789095455934860443670) (lf 136904835899561) (lf 136904835899561)) (lf 3424567)) (node (node (lf 3959775243) (lf 1135033561612337198) (lf 3959775243) (lf 3959775243)) (node (lf 5839151171) (lf 138000520937520) (lf 5839151171) (lf 5839151171)) (node (lf 62129454063665) (lf 855775199000576026) (lf 62129454063665) (lf 62129454063665)) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1117010363385823286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1098999269854691524) (lf 16846143678) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8892402629997261095088) (lf 6789149504627947126816) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11610988683) (lf 102263641702458) (lf 11610988683) (lf 11610988683)) (node (lf 12550824083) (lf 1117012562409111628) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 6789077437138304417806) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775325369) (lf 999900283486535718) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563877015) (lf 1117019160485757030) (lf 14563877015) (lf 14563877015)) (node (lf 97322144410151951708749891) (lf 1135039062526001248) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074085041039229124) (lf 828750296124751892) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 122059750883408) (lf 3244301) (lf 3244301))) (node (node (lf 56628540137507) (lf 9371954890327439704108) (lf 56628540137507) (lf 56628540137507)) (node (lf 59929625468941) (lf 1022418280549646358) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056429) (lf 8560027923010472411158) (lf 2056429) (lf 2056429)) (lf 3260741))) (node (node (node (lf 122887) (lf 3506559) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 1080990361923141686) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 855762003921321996) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 104464342548512) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 136347495530501) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968695318) (lf 138554572144716) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1843421) (lf 6789122473134578204686) (lf 1843421) (lf 1843421)) (node (lf 2089211) (lf 882802288551755824) (lf 2089211) (lf 2089211))) (node (node (lf 14832378011) (lf 1144050653720461432) (lf 14832378011) (lf 14832378011)) (node (lf 12027664485213765386246) (lf 9372026979807314968678) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266394278) (lf 104464745021460) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522847)) (node (node (lf 3288670247) (lf 837765192095285294) (lf 3288670247) (lf 3288670247)) (node (lf 14966939791) (lf 792721501991600160) (lf 14966939791) (lf 14966939791)) (node (lf 7584194605) (lf 104463671459862) (lf 7584194605) (lf 7584194605)) (lf 3424599))) (node (node (node (lf 1253511) (lf 138550008184837) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 8855401027962940342330) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769431) (lf 7231844329804901122060) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 999917875270189088) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 1144031962022789206) (lf 1812111379) (lf 1812111379)) (node (lf 11585104750433446281258) (lf 9150666042126304673878) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1585320401323098144) (lf 855785093800067086) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 17114587327) (lf 999917876343930928) (lf 17114587327) (lf 17114587327))) (node (node (lf 157231907782670) (lf 1144008871808253996) (lf 157231907782670) (lf 157231907782670)) (node (lf 5436416069) (lf 124807321583628) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642281) (lf 127550328635412) (lf 66528037642281) (lf 66528037642281)) (lf 3408175)) (node (node (lf 12416589993) (lf 138550142664750) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192777) (lf 1022425978070679588) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735087) (lf 999913476552523798) (lf 8523735087) (lf 8523735087)) (lf 3318163))) (node (node (node (lf 2885804043) (lf 138550142418951) (lf 2885804043) (lf 2885804043)) (node (lf 11879702701) (lf 8855473085556978401338) (lf 11879702701) (lf 11879702701)) (node (lf 16711950553) (lf 7674674273965792755724) (lf 16711950553) (lf 16711950553)) (node (lf 17114783975) (lf 8560118002699601379364) (lf 17114783975) (lf 17114783975))) (node (node (lf 963853893275631750) (lf 138553498271749) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819325103) (lf 1135033564565127258) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 8560226076996030562318) (lf 843875) (lf 843875)) (node (lf 1144052860462170336) (lf 999917876880801848) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 12013887651) (lf 8265105209906579554348) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 124809469083662) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 999883789738131478) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227961)) (node (node (lf 11611234443) (lf 9372062977818008420398) (lf 11611234443) (lf 11611234443)) (node (lf 1761491) (lf 1044959919931719728) (lf 1761491) (lf 1761491)) (node (lf 13577312605488242360368) (lf 855785094605373466) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3359083))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 12550758539) (lf 1116994970222805046) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 1022435875017654328) (lf 14430134467) (lf 14430134467)) (node (lf 16175194289) (lf 972881983452151834) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403045515) (lf 119855693643830) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 1135039059975864378) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 1044912086343712780) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 122056797028388) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214797335) (lf 1080989263820882020) (lf 2214797335) (lf 2214797335)) (node (lf 12819308705) (lf 9372063002007264231514) (lf 12819308705) (lf 12819308705)) (node (lf 1876069) (lf 693636807732150292) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 972891874627551292) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552483) (lf 9371909854331165917228) (lf 95119098552483) (lf 95119098552483)) (node (lf 1794251) (lf 124805575901204) (lf 1794251) (lf 1794251)) (node (lf 892971) (lf 855771900197208086) (lf 892971) (lf 892971)) (lf 3473723))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 138553095569462) (lf 95119232770189) (lf 95119232770189)) (node (lf 134155184308420) (lf 1022431477910601798) (lf 134155184308420) (lf 134155184308420)) (node (lf 974931) (lf 855780696961450016) (lf 974931) (lf 974931))) (node (node (lf 9961448974183116652550) (lf 1116994970222804997) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4094107669) (lf 1117015860944044108) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956382669815962) (lf 999881590177972238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 990896382766972966) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 1117024658043895920) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8855473108646722584676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 972865486348091412) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 7969930296323065118788) (lf 3178773) (lf 3178773))) (node (node (lf 96218610196643) (lf 9371972904725949218860) (lf 96218610196643) (lf 96218610196643)) (node (lf 100344827939109294114897932) (lf 124809469149206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958091) (lf 855780696290361366) (lf 1958091) (lf 1958091)) (lf 3293511))) (node (node (node (lf 1237127) (lf 94563100622855) (lf 1237127) (lf 1237127)) (node (lf 11142328842871013457934) (lf 1144046255204073526) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 122609976631447) (lf 882782497342128140) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 936853186835775520) (lf 2056371) (lf 2056371))) (node (node (lf 10805715087) (lf 16912523340) (lf 10805715087) (lf 10805715087)) (node (lf 3825655833) (lf 8412697199984778100822) (lf 3825655833) (lf 3825655833)) (node (lf 14967070935) (lf 999887087736193038) (lf 14967070935) (lf 14967070935)) (node (lf 2089087) (lf 122057602334768) (lf 2089087) (lf 2089087))) (node (node (lf 14765260954) (lf 8412499018511429255212) (lf 14765260954) (lf 14765260954)) (node (lf 14430052551) (lf 9372063014101892137072) (lf 14430052551) (lf 14430052551)) (node (lf 62129454243941) (lf 122057602236436) (lf 62129454243941) (lf 62129454243941)) (lf 3227941)) (node (node (lf 7046766629) (lf 138550142484526) (lf 7046766629) (lf 7046766629)) (node (lf 999913480043151502) (lf 1022424878290599968) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16980517101) (lf 122055857504278) (lf 16980517101) (lf 16980517101)) (lf 3277145))) (node (node (node (lf 1384581) (lf 95666437718062) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 1135026965347778618) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498008) (lf 738667308729532428) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147495) (lf 8560036937906308562980) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 138553095921754) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 1144052858179534934) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179297) (lf 891817189354029070) (lf 123710025179297) (lf 123710025179297)) (node (lf 2089209) (lf 1044936275599523896) (lf 2089209) (lf 2089209))) (node (node (lf 1319065) (lf 8855274919476792344620) (lf 1319065) (lf 1319065)) (node (lf 7047159881) (lf 1044959917515800588) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803303) (lf 122059749982228) (lf 136905372803303) (lf 136905372803303)) (lf 3309873)) (node (node (lf 3154485291) (lf 1135026964542472238) (lf 3154485291) (lf 3154485291)) (node (lf 16174948553) (lf 1022418281623388198) (lf 16174948553) (lf 16174948553)) (node (lf 1958119) (lf 6493974574551758274586) (lf 1958119) (lf 1958119)) (lf 3375461)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 33538124898341) (lf 123151745384502) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832836819) (lf 124807723647036) (lf 14832836819) (lf 14832836819)) (node (lf 16175177937) (lf 6493992592248802672672) (lf 16175177937) (lf 16175177937))) (node (node (lf 13624369291) (lf 126452897726518) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 1144052856300486714) (lf 16174686377) (lf 16174686377)) (node (lf 12765696388745191374874) (lf 693632409685622798) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 13872496543863466033208) (lf 122058542710820) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 1117018059967332359) (lf 3825410069) (lf 3825410069)) (node (lf 12416589985) (lf 9150612004428334268512) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076771388835266596) (lf 82467398795284) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 990910671452045372) (lf 3178761) (lf 3178761))) (node (node (lf 774711505958748292) (lf 9150566939844758159404) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 51132727140427) (lf 124807723646996) (lf 51132727140427) (lf 51132727140427)) (node (lf 909355) (lf 8117288050842128351254) (lf 909355) (lf 909355)) (lf 3326269))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 130303739076749) (lf 1117015860944044086) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104419557713788998) (lf 124809469624400) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 679987) (lf 8560081971703559094304) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 138550948454458) (lf 1187857) (lf 1187857)) (node (lf 7852236821) (lf 1080989262411497548) (lf 7852236821) (lf 7852236821)) (node (lf 191321466445900) (lf 6789095451536813932558) (lf 191321466445900) (lf 191321466445900)) (node (lf 16711884985) (lf 999913477626265638) (lf 16711884985) (lf 16711884985))) (node (node (lf 12550627475) (lf 138554572333168) (lf 12550627475) (lf 12550627475)) (node (lf 11953940561512800755716) (lf 1135039062794436708) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563297027211302) (lf 828752495148040212) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326229) (lf 999917878491414608) (lf 3326229) (lf 3326229))) (node (node (lf 783718705347707014) (lf 9371981911925203976236) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14966988999) (lf 1022418280818081818) (lf 14966988999) (lf 14966988999)) (node (lf 2056395) (lf 7969786155846221561878) (lf 2056395) (lf 2056395)) (lf 3457357))) (node (node (node (lf 335889) (lf 1026915279751708679) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 1026922976333365306) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061571270) (lf 675616913946230796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 7305793446681575456800) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 1008923973201428566) (lf 11879456909) (lf 11879456909)) (node (lf 8120639529) (lf 8855446079352376918102) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621479638) (lf 855775198195269646) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 210015244730478) (lf 990896383438061616) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 2214813719) (lf 94563100704812) (lf 2214813719) (lf 2214813719)) (node (lf 15503909063) (lf 124803965157388) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243881) (lf 122058139172884) (lf 62129454243881) (lf 62129454243881)) (lf 3309863)) (node (node (lf 11342766245) (lf 8264979110216524578862) (lf 11342766245) (lf 11342766245)) (node (lf 1071978770662473870) (lf 138003608764448) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16980484269) (lf 972881983183716374) (lf 16980484269) (lf 16980484269)) (lf 3391835))) (node (node (node (lf 1646737) (lf 1008901983103090734) (lf 1646737) (lf 1646737)) (node (lf 62125695672337) (lf 9150593969139103825978) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272279) (lf 6789194529629104635916) (lf 15101272279) (lf 15101272279)) (node (lf 8523800663) (lf 999895885305741348) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 1135030266030194778) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305041) (lf 122058542530574) (lf 15101305041) (lf 15101305041)) (node (lf 16980517089) (lf 7674728341350577111096) (lf 16980517089) (lf 16980517089))) (node (node (lf 1843361) (lf 981879282807177260) (lf 1843361) (lf 1843361)) (node (lf 15638012103) (lf 1022407284896333838) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803301) (lf 6051225692985136201750) (lf 136905372803301) (lf 136905372803301)) (lf 3473717)) (node (node (lf 3959808043) (lf 1135032462100693038) (lf 3959808043) (lf 3959808043)) (node (lf 1080987069898621072) (lf 1022418282294476848) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1958063) (lf 8117288053041151606810) (lf 1958063) (lf 1958063)) (lf 3506533)))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 1138821) (lf 1138821)) (node (lf 33538393350157) (lf 16912056374) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443482329) (lf 127558583386172) (lf 16443482329) (lf 16443482329)) (node (lf 16175145137) (lf 7231862355198526914592) (lf 16175145137) (lf 16175145137))) (node (node (lf 9887797105876965343236) (lf 16911876103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 483379) (lf 138552827101260) (lf 483379) (lf 483379)) (node (lf 122610379350227) (lf 1044913185855012878) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712130745) (lf 792724797909237798) (lf 16712130745) (lf 16712130745))) (node (node (lf 5973155865) (lf 1144039658738401380) (lf 5973155865) (lf 5973155865)) (node (lf 104465954111648) (lf 9150621011627589025888) (lf 104465954111648) (lf 104465954111648)) (node (lf 134705812644005) (lf 122056125661204) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 122059079794758) (lf 3293449) (lf 3293449))) (node (node (lf 1026915284316102788) (lf 8855446056262632734764) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535388872717) (lf 127558583386132) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 738672806287671318) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178821))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907596) (lf 1117018059967332406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110882003) (lf 127558584352872) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007267) (lf 7969822190140798730272) (lf 2007267) (lf 2007267))) (node (node (lf 5435957263) (lf 125351037075463) (lf 5435957263) (lf 5435957263)) (node (lf 11363716799950563344404) (lf 1117019159478976588) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1810651) (lf 999883789201260558) (lf 1810651) (lf 1810651)) (node (lf 1007707) (lf 999900284157624368) (lf 1007707) (lf 1007707))) (node (node (lf 14698373275) (lf 138555109081095) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 1144052859119059044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 990882084149297172) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408159) (lf 1044957173837004888) (lf 3408159) (lf 3408159))) (node (node (lf 1035923583015338118) (lf 1135043457082916908) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730767) (lf 1044959918455324698) (lf 16040730767) (lf 16040730767)) (node (lf 1941613) (lf 855785094336938006) (lf 1941613) (lf 1941613)) (lf 3260753))) (node (node (node (lf 598057) (lf 1116987273641295877) (lf 598057) (lf 598057)) (node (lf 105015105904783) (lf 138550947971130) (lf 105015105904783) (lf 105015105904783)) (node (lf 9076798002144061472918) (lf 6051252709085342334988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958565) (lf 8560181050895361425440) (lf 958565) (lf 958565))) (node (node (lf 7674638256168252850316) (lf 1117010364258517078) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 9371972927815693402198) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 7674638246268285353998) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114783935) (lf 7969930285327948841008) (lf 17114783935) (lf 17114783935))) (node (node (lf 157232310468630) (lf 1080958476085542956) (lf 157232310468630) (lf 157232310468630)) (node (lf 5436416071) (lf 1022413881831981068) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227497) (lf 118753161871380) (lf 62129454227497) (lf 62129454227497)) (lf 3457325)) (node (node (lf 11879653541) (lf 1135009372356165678) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 1022418281489170468) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 999906879482658838) (lf 7584210991) (lf 7584210991)) (lf 3539291))) (node (node (node (lf 7379454317793767374980) (lf 1116988374025961518) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914795126800) (lf 9150611983537613340730) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136903762043081) (lf 7969786150348663422988) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114800375) (lf 7231952429390097743908) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546404981246148614) (lf 1117015861816655968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227823600260169882) (lf 1135032465053483098) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272225) (lf 8560181040999756775438) (lf 15101272225) (lf 15101272225)) (node (lf 2040049) (lf 8117504242315940200504) (lf 2040049) (lf 2040049))) (node (node (lf 12013838499) (lf 1116987273641558060) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 1022425976594284558) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579048063176) (lf 693636810013884438) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473719)) (node (node (lf 11745468587) (lf 9150666020136072118318) (lf 11745468587) (lf 11745468587)) (node (lf 5839151123) (lf 1022431476434206768) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488510992464) (lf 792718200839471130) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 138552827101238) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 120960776290500) (lf 127558584090728) (lf 120960776290500) (lf 120960776290500)) (node (lf 958563) (lf 855775199403229216) (lf 958563) (lf 958563))) (node (node (lf 11611021453) (lf 963872583764852794) (lf 11611021453) (lf 11611021453)) (node (lf 102266595197074) (lf 138553095569484) (lf 102266595197074) (lf 102266595197074)) (node (lf 9224371956933029675210) (lf 675618013457858574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712114409) (lf 8560118003799113007142) (lf 16712114409) (lf 16712114409))) (node (node (lf 12416458905) (lf 138553901228134) (lf 12416458905) (lf 12416458905)) (node (lf 13356277955) (lf 9372026976508780085344) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 87964957016084) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 1044949475510779984) (lf 3260685) (lf 3260685))) (node (node (lf 56628540203047) (lf 8486529189186280128556) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 104463671779350) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941707) (lf 855775198732140566) (lf 1941707) (lf 1941707)) (lf 3342661))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 26941189349415) (lf 1117019159478976566) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415303) (lf 7674485122781442850828) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 936836688792485920) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 136348368306252) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968597014) (lf 1144046255204073548) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2072797) (lf 720654009731645454) (lf 2072797) (lf 2072797)) (node (lf 2056411) (lf 891809487940714544) (lf 2056411) (lf 2056411))) (node (node (lf 14832328845) (lf 139654889193477) (lf 14832328845) (lf 14832328845)) (node (lf 12027736542807803314182) (lf 1135043460975231078) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8781695141208057757862) (lf 122056931065876) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178785)) (node (node (lf 3825541159) (lf 963865983540707374) (lf 3825541159) (lf 3825541159)) (node (lf 14966907023) (lf 1022413883174158368) (lf 14966907023) (lf 14966907023)) (node (lf 7315693645) (lf 882787994900594710) (lf 7315693645) (lf 7315693645)) (lf 3490135))) (node (node (node (lf 1384583) (lf 138550008913964) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 9150548933142830039098) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287348761) (lf 7674566187574735667212) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072821) (lf 999920074293477408) (lf 2072821) (lf 2072821))) (node (node (lf 5570224147) (lf 1008926172224684122) (lf 5570224147) (lf 5570224147)) (node (lf 11585104750433446281242) (lf 1135039061854912598) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1585320401323032608) (lf 999900281875922958) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 140204310257855) (lf 999920075367219248) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1318945) (lf 837764093791649836) (lf 1318945) (lf 1318945)) (node (lf 5973286981) (lf 1022425976460066828) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 114361960628244) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457327)) (node (node (lf 15637815465) (lf 9150548926545760272430) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192721) (lf 1022431475628900388) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 999917874599100438) (lf 16175194343) (lf 16175194343)) (lf 3375457))) (node (node (node (lf 9597722763) (lf 138550143148078) (lf 9597722763) (lf 9597722763)) (node (lf 97318524526737) (lf 9150620990736868098106) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101272217) (lf 8117396131735627300876) (lf 15101272217) (lf 15101272217)) (node (lf 17114783959) (lf 104464610983972) (lf 17114783959) (lf 17114783959))) (node (node (lf 117657945956486) (lf 138553498574944) (lf 117657945956486) (lf 117657945956486)) (node (lf 17114325179) (lf 9150666044325327929434) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 8560262105793049591822) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 1044957171689521208) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 8412679162496524402732) (lf 1351717) (lf 1351717)) (node (lf 5167996995) (lf 138003608616974) (lf 5167996995) (lf 5167996995)) (node (lf 9150666052579047833768) (lf 6125039690877872898070) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277113)) (node (node (lf 11745452195) (lf 1144052855495180334) (lf 11745452195) (lf 11745452195)) (node (lf 1794259) (lf 124806918275128) (lf 1794259) (lf 1794259)) (node (lf 13577312604388730732592) (lf 999900282681229338) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3391851))))) (node (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (node (lf 6862972516324592599178) (lf 138550947823670) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134419) (lf 138003608961080) (lf 14430134419) (lf 14430134419)) (node (lf 16175177961) (lf 122058542628890) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476787339) (lf 123154228576310) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 9372026955618059157562) (lf 11879686313) (lf 11879686313)) (node (lf 51133398278219) (lf 936853185493598220) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 1044925280483246116) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410071) (lf 1080989262411497479) (lf 3825410071) (lf 3825410071)) (node (lf 1564857) (lf 1144052858447970394) (lf 1564857) (lf 1564857)) (node (lf 57731139018789) (lf 720658405899026452) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 990906273405468732) (lf 3416479) (lf 3416479))) (node (node (lf 125905424130211) (lf 8265123224305089069100) (lf 125905424130211) (lf 125905424130211)) (node (lf 1663115) (lf 124806381305876) (lf 1663115) (lf 1663115)) (node (lf 909411) (lf 7231844335302459260950) (lf 909411) (lf 909411)) (lf 3506491))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1144034160575987766) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 1022435875957178438) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 7674638256163890004000) (lf 974899) (lf 974899))) (node (node (lf 11745239183) (lf 138550947823621) (lf 11745239183) (lf 11745239183)) (node (lf 7852236857) (lf 138553498271820) (lf 7852236857) (lf 7852236857)) (node (lf 1810525) (lf 8559964868217642598414) (lf 1810525) (lf 1810525)) (node (lf 136905641107641) (lf 122058542727206) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107127819) (lf 138554572144645) (lf 6107127819) (lf 6107127819)) (node (lf 1613893) (lf 9150621013826612281444) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 122056528363540) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195157) (lf 8560226106682844512324) (lf 3195157) (lf 3195157))) (node (node (lf 127004935774371) (lf 8855473077860397006892) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027415751) (lf 138003608682518) (lf 14027415751) (lf 14027415751)) (node (lf 1958059) (lf 7231916392896497319958) (lf 1958059) (lf 1958059)) (lf 3342663))) (node (node (node (lf 1368199) (lf 1008900883457245228) (lf 1368199) (lf 1368199)) (node (lf 11142328842871013425166) (lf 138555109081142) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 135804653068487) (lf 122055186087948) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859795) (lf 990896382364319776) (lf 1859795) (lf 1859795))) (node (node (lf 11879456911) (lf 16912056327) (lf 11879456911) (lf 11879456911)) (node (lf 8120639543) (lf 8855419057754612645974) (lf 8120639543) (lf 8120639543)) (node (lf 140202699612375) (lf 6789140487533087719438) (lf 140202699612375) (lf 140202699612375)) (node (lf 1720444884832141422) (lf 1044931877553012784) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 120957017735308) (lf 8855220876281263800364) (lf 120957017735308) (lf 120957017735308)) (node (lf 14430036163) (lf 1144052859924365424) (lf 14430036163) (lf 14430036163)) (node (lf 66527500755045) (lf 104465953128468) (lf 66527500755045) (lf 66527500755045)) (lf 3260709)) (node (node (lf 3825606697) (lf 1144009971319881774) (lf 3825606697) (lf 3825606697)) (node (lf 1071971074081079438) (lf 1022425977802244128) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175177901) (lf 1044917583901851670) (lf 16175177901) (lf 16175177901)) (lf 3293529))) (node (node (node (lf 1646725) (lf 963865986695086126) (lf 1646725) (lf 1646725)) (node (lf 62125695688749) (lf 8412724206189379584058) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691900403601495359512) (lf 855774098549407756) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 6789194542823244169252) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 138553095569415) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 8412724223781565628506) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321425) (lf 936853185627815950) (lf 15101321425) (lf 15101321425)) (node (lf 2089201) (lf 936853188446388280) (lf 2089201) (lf 2089201))) (node (node (lf 15100813465) (lf 9150422824656682041388) (lf 15100813465) (lf 15100813465)) (node (lf 13490512069) (lf 1022399588314824718) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 1044949469739221012) (lf 132506789404873) (lf 132506789404873)) (lf 3375413)) (node (node (lf 3020251171) (lf 9150593962542034059310) (lf 3020251171) (lf 3020251171)) (node (lf 16175079633) (lf 1022425978204897318) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 6789122479731647971354) (lf 16040911023) (lf 16040911023)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 125351037075510) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564352197) (lf 124808529051708) (lf 14564352197) (lf 14564352197)) (node (lf 16175177905) (lf 6789140497428692369440) (lf 16175177905) (lf 16175177905))) (node (node (lf 7453250302387237781643) (lf 131950321729590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 1026938369496236108) (lf 16174686353) (lf 16174686353)) (node (lf 12765696388745191309338) (lf 720654007852498958) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 113643491687329514818043960) (lf 1044939578161299492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5972893717) (lf 138553767010404) (lf 5972893717) (lf 5972893717)) (node (lf 1515697) (lf 1135032465456136288) (lf 1515697) (lf 1515697)) (node (lf 130307766132933) (lf 104463671148564) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211529) (lf 122060286918716) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 1135026964408254508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 42336231399437) (lf 124808529051668) (lf 42336231399437) (lf 42336231399437)) (node (lf 811083) (lf 999887088273063958) (lf 811083) (lf 811083)) (lf 3350935))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 792728653582860428) (lf 138553498271798) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104419557713788950) (lf 1044959922079203408) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 111830139851395718072385586) (lf 828750296393383968) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 123154228576332) (lf 1140973581) (lf 1140973581)) (node (lf 11363716799950966112292) (lf 1117018059967332428) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 15101305051) (lf 693632411967373326) (lf 15101305051) (lf 15101305051)) (node (lf 136904835801273) (lf 828759092486406192) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698111123) (lf 1144046255673950320) (lf 14698111123) (lf 14698111123)) (node (lf 13490495683) (lf 9372026978707803340900) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777063) (lf 104464610787348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162391) (lf 8560262142076933308496) (lf 3162391) (lf 3162391))) (node (node (lf 8486285992611741450374) (lf 9150666019036560490540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027382927) (lf 1022431474957811738) (lf 14027382927) (lf 14027382927)) (node (lf 2056363) (lf 999895884366217238) (lf 2056363) (lf 2056363)) (lf 3490125))) (node (node (node (lf 598033) (lf 1026915282100977708) (lf 598033) (lf 598033)) (node (lf 105015240155279) (lf 1035930175722324026) (lf 105015240155279) (lf 105015240155279)) (node (lf 8191327264458147414166) (lf 855766401967898636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 7674728328156437577760) (lf 2007157) (lf 2007157))) (node (node (lf 14026940557) (lf 1026938371845161046) (lf 14026940557) (lf 14026940557)) (node (lf 8120639513) (lf 9150593984532266614870) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 999890386271125518) (lf 1843297) (lf 1843297)) (node (lf 1720444884832141422) (lf 122058542809136) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214813711) (lf 981879282806997036) (lf 2214813711) (lf 2214813711)) (node (lf 8486466154191170060422) (lf 1022399588180606988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1044936275599491092) (lf 66527500755017) (lf 66527500755017)) (lf 3326247)) (node (node (lf 11879653543) (lf 8486340039101441851438) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 1044959918857977888) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366828) (lf 990896381693231126) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3440987))) (node (node (node (lf 1384601) (lf 1026916381478387758) (lf 1384601) (lf 1384601)) (node (lf 11215841098488869093392) (lf 1135030263882711098) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384969) (lf 792710504258076684) (lf 14564384969) (lf 14564384969)) (node (lf 8523800631) (lf 8560081973902582349860) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691192343) (lf 1080987064797626464) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078618) (lf 8486529214475047567450) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101304993) (lf 1044939576684904462) (lf 15101304993) (lf 15101304993)) (node (lf 2072817) (lf 8117450199120411656248) (lf 2072817) (lf 2072817))) (node (node (lf 2617548835) (lf 1008900880974053420) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 1022408384407977998) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388489) (lf 6125012669280108625942) (lf 132506789388489) (lf 132506789388489)) (lf 3359031)) (node (node (lf 3154468875) (lf 9371972905825460846638) (lf 3154468875) (lf 3154468875)) (node (lf 1728595) (lf 96763667513392) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 999887088541499418) (lf 1974385) (lf 1974385)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 139646433067062) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443449541) (lf 124807724646468) (lf 16443449541) (lf 16443449541)) (node (lf 132506789224625) (lf 8560027928508030550048) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 81000834017446539126980612) (lf 16912539702) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 1144031961552699468) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 6051207674188580175886) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775456473) (lf 999895885439959078) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805780631) (lf 1080990363466727526) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 1135033564967780448) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 738678302235164692) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 972891881472720976) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 9150593961442522431532) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 1022401787874983958) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958125) (lf 855774099220496406) (lf 1958125) (lf 1958125)) (lf 3195205))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (node (lf 1062944631225090188) (lf 138553766740022) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 5903597691702104670220) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 999900283083882528) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 131950321729612) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 138553900974156) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 6125039686479826386958) (lf 16980353243) (lf 16980353243)) (node (lf 1007675) (lf 8560118009296671146032) (lf 1007675) (lf 1007675))) (node (node (lf 981886983751221386) (lf 138555109204088) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1630279) (lf 9150666050922397696102) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 122056796831764) (lf 131407143297191) (lf 131407143297191)) (lf 3440927)) (node (node (lf 1384489) (lf 9372062976718496792620) (lf 1384489) (lf 1384489)) (node (lf 14966939847) (lf 1022407286104293408) (lf 14966939847) (lf 14966939847)) (node (lf 7584194661) (lf 7969822184643240591382) (lf 7584194661) (lf 7584194661)) (lf 3342673))) (node (node (node (lf 79791760605869320014184452) (lf 1116987274514333740) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 1144016568389828666) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798001593970114710) (lf 6493974566855176880140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 999913477223612448) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 138552827486294) (lf 1204243) (lf 1204243)) (node (lf 136351858360472) (lf 8855473100950141190230) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332287299617) (lf 7969786151448175050766) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114718431) (lf 999913478297354288) (lf 17114718431) (lf 17114718431))) (node (node (lf 157232310468622) (lf 1116987273641377836) (lf 157232310468622) (lf 157232310468622)) (node (lf 5973286983) (lf 1022418279878557708) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 120952453562388) (lf 66527500738633) (lf 66527500738633)) (lf 3522861)) (node (node (lf 12416524453) (lf 9371783754641110941742) (lf 12416524453) (lf 12416524453)) (node (lf 53331750395921) (lf 124805576097828) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735143) (lf 999907978994302998) (lf 8523735143) (lf 8523735143)) (lf 3195229))) (node (node (node (lf 1006739467) (lf 138550142418949) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914795094032) (lf 1135032462905999418) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136903762043033) (lf 999895883695128588) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 7674674287159932289060) (lf 16712130791) (lf 16712130791))) (node (node (lf 118207768879251) (lf 1117015860944044039) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124077) (lf 9371972930014716657754) (lf 4094124077) (lf 4094124077)) (node (lf 8302034753247350751392) (lf 8117504219226196017166) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2040033) (lf 999913478834225208) (lf 2040033) (lf 2040033))) (node (node (lf 11476983971) (lf 138550008447020) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 1022431474152505358) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063144) (lf 855768601662275606) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506487)) (node (node (lf 11611234467) (lf 1135039059170557998) (lf 11611234467) (lf 11611234467)) (node (lf 6107586627) (lf 122057602654256) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 855780696558796826) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3457383)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1026940568519524406) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134155184308434) (lf 1022425980218163268) (lf 134155184308434) (lf 134155184308434)) (node (lf 958547) (lf 8560036935707285307424) (lf 958547) (lf 958547))) (node (node (lf 774698310208405636) (lf 1026922978548154426) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094107699) (lf 1144034160575987788) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956933029675162) (lf 855766402102116366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114393) (lf 104464745201702) (lf 16712114393) (lf 16712114393))) (node (node (lf 14563942553) (lf 138553901244518) (lf 14563942553) (lf 14563942553)) (node (lf 13624713411) (lf 1135043460572577888) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 104464342319124) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326221) (lf 990910678028746840) (lf 3326221) (lf 3326221))) (node (node (lf 88858040197222780681601030) (lf 8855464070661142249516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344237589254090412032012) (lf 1022425977131155478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941675) (lf 7305658333195195957270) (lf 1941675) (lf 1941675)) (lf 3162439))) (node (node (node (lf 319495) (lf 783720902088310828) (lf 319495) (lf 319495)) (node (lf 26941189349391) (lf 138553900974134) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441649815) (lf 8559928838321111941132) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 972865486348320800) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 136347495530503) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 138555109081164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321435) (lf 855771899660337166) (lf 15101321435) (lf 15101321435)) (node (lf 2056379) (lf 936845484885508144) (lf 2056379) (lf 2056379))) (node (node (lf 14832377997) (lf 139654889250942) (lf 14832377997) (lf 14832377997)) (node (lf 98531217821732469624815622) (lf 9372063008604333998182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 828759092217905172) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211553)) (node (node (lf 7046766631) (lf 1008901980485500974) (lf 7046766631) (lf 7046766631)) (node (lf 16040648847) (lf 1022418281220735008) (lf 16040648847) (lf 16040648847)) (node (lf 7315693613) (lf 891795194289553430) (lf 7315693613) (lf 7315693613)) (lf 3539287))) (node (node (node (lf 1646727) (lf 138550008184839) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 1135024766324490298) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526963769417) (lf 999887087601975308) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007269) (lf 8560280130087163756576) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1008926172358901850) (lf 10403111059) (lf 10403111059)) (node (lf 11585104750433446215706) (lf 9372026971011221946454) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1585320401054597152) (lf 104463134588942) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9408965512754617893054) (lf 104465953161272) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509830169) (lf 8264979109117012951084) (lf 6509830169) (lf 6509830169)) (node (lf 7047028805) (lf 1022431474018287628) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 120959030493204) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3211569)) (node (node (lf 15637881001) (lf 1135024765519183918) (lf 15637881001) (lf 15637881001)) (node (lf 12396644407632368042000) (lf 1022435873675477028) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1974511) (lf 8560280124589605617686) (lf 1974511) (lf 1974511)) (lf 3408225))) (node (node (node (lf 10403029131) (lf 1144009971790233646) (lf 10403029131) (lf 10403029131)) (node (lf 132503030849709) (lf 1135033562417643578) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885001) (lf 999900281741705228) (lf 16711885001) (lf 16711885001)) (node (lf 16577781975) (lf 882795691481989156) (lf 16577781975) (lf 16577781975))) (node (node (lf 117657878806662) (lf 138553498591328) (lf 117657878806662) (lf 117657878806662)) (node (lf 17114325167) (lf 1135039062123348058) (lf 17114325167) (lf 17114325167)) (node (lf 1892579) (lf 999920073085517838) (lf 1892579) (lf 1892579)) (node (lf 3195139) (lf 120959030493244) (lf 3195139) (lf 3195139))) (node (node (lf 6778331173) (lf 8855401020266358947884) (lf 6778331173) (lf 6778331173)) (node (lf 6107537483) (lf 1044959917650018318) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052578913616040) (lf 6493974572352735019030) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359035)) (node (node (lf 12550791339) (lf 1008908577555300406) (lf 12550791339) (lf 12550791339)) (node (lf 1728707) (lf 1022424879901212728) (lf 1728707) (lf 1728707)) (node (lf 16175194345) (lf 104463939895322) (lf 16175194345) (lf 16175194345)) (lf 3457387))))) (node (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 1144016568389681206) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1044959920468590648) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856721) (lf 1044939577490210842) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624270987) (lf 125353251864630) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 1135043458022441018) (lf 11879686289) (lf 11879686289)) (node (lf 51133398278171) (lf 122058542514188) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543863466164312) (lf 936853187104210980) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893719) (lf 1117018059967332357) (lf 5972893719) (lf 5972893719)) (node (lf 1564849) (lf 8486529217773582450784) (lf 1564849) (lf 1564849)) (node (lf 107598678076773038304280644) (lf 738672804676943892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 122059749982268) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504387) (lf 124806918242324) (lf 14698504387) (lf 14698504387)) (node (lf 1007727) (lf 7674566193072293806102) (lf 1007727) (lf 1007727)) (lf 3522875))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 1026943867054456886) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106587159) (lf 1044959921408114758) (lf 48934106587159) (lf 48934106587159)) (node (lf 811091) (lf 7969786161343779700768) (lf 811091) (lf 811091))) (node (node (lf 11745222795) (lf 138550948438074) (lf 11745222795) (lf 11745222795)) (node (lf 3825508373) (lf 1144037459110920268) (lf 3825508373) (lf 3825508373)) (node (lf 53332555817037) (lf 6125012664882062114830) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712016089) (lf 999906880556400678) (lf 16712016089) (lf 16712016089))) (node (node (lf 6107389979) (lf 138554572316784) (lf 6107389979) (lf 6107389979)) (node (lf 11953832472922519257092) (lf 1135033565236215908) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 1044923081459761172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227925) (lf 8560262135479863541828) (lf 3227925) (lf 3227925))) (node (node (lf 127005338443943) (lf 9150620983040286703660) (lf 127005338443943) (lf 127005338443943)) (node (lf 14966989003) (lf 1044959918186889238) (lf 14966989003) (lf 14966989003)) (node (lf 1859787) (lf 7305703369191469744150) (lf 1859787) (lf 1859787)) (lf 3375437))) (node (node (node (lf 1630343) (lf 1008900883591462956) (lf 1630343) (lf 1630343)) (node (lf 11142328842320922066958) (lf 1144050653250650166) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122609976533143) (lf 5903633720499123699724) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 122058542678048) (lf 1859763) (lf 1859763))) (node (node (lf 14026940559) (lf 16912539724) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136297) (lf 1135026967226826838) (lf 66524279136297) (lf 66524279136297)) (node (lf 17114587355) (lf 855774098683625486) (lf 17114587355) (lf 17114587355)) (node (lf 1720444884832141422) (lf 936853187909517360) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14765211788) (lf 1135002775152082988) (lf 14765211788) (lf 14765211788)) (node (lf 15503777987) (lf 1144052860461236344) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 936849882931986452) (lf 66528037642343) (lf 66528037642343)) (lf 3309861)) (node (node (lf 7046832169) (lf 837765193303277614) (lf 7046832169) (lf 7046832169)) (node (lf 1071978771065159822) (lf 1022431475360464928) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16980484325) (lf 882809990636142614) (lf 16980484325) (lf 16980484325)) (lf 3342681))) (node (node (node (lf 1253521) (lf 981880385204600878) (lf 1253521) (lf 1253521)) (node (lf 62125695688721) (lf 8486511182484352008250) (lf 62125695688721) (lf 62125695688721)) (node (lf 103972048137830297584074776) (lf 999889286625263628) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147447) (lf 792723698397610020) (lf 8121147447) (lf 8121147447))) (node (node (lf 945853788618670227) (lf 138553095938138) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015911211163) (lf 8855446081551400173658) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 972881982646845454) (lf 15101321377) (lf 15101321377)) (node (lf 2089185) (lf 990896383974932536) (lf 2089185) (lf 2089185))) (node (node (lf 1319057) (lf 1135009372221947948) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 1022401787338113038) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404841) (lf 122060286918676) (lf 132506789404841) (lf 132506789404841)) (lf 3391797)) (node (node (lf 3959791659) (lf 1135030263077404718) (lf 3959791659) (lf 3959791659)) (node (lf 15101206673) (lf 1022431475763118118) (lf 15101206673) (lf 15101206673)) (node (lf 2089199) (lf 720660606801412122) (lf 2089199) (lf 2089199)) (lf 3424613)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 131948912148534) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832787653) (lf 15235530812) (lf 14832787653) (lf 14832787653)) (node (lf 132507057660081) (lf 738678303845810208) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155085) (lf 16911876101) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 1080981565829988428) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 104576584816600607743361050) (lf 104463134261262) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130793) (lf 999913477492047908) (lf 16712130793) (lf 16712130793))) (node (node (lf 3825475609) (lf 138553767026788) (lf 3825475609) (lf 3825475609)) (node (lf 1515681) (lf 9371972933313251541088) (lf 1515681) (lf 1515681)) (node (lf 130307766132901) (lf 122055857192980) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227913) (lf 1044956066809086012) (lf 3227913) (lf 3227913))) (node (node (lf 1026913085091496068) (lf 9371927868729675431980) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132458688525) (lf 124809065988116) (lf 51132458688525) (lf 51132458688525)) (node (lf 811051) (lf 8560009908611962896406) (lf 811051) (lf 811051)) (lf 3547567))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 1062946280693907620) (lf 1144037459110920246) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12618104419557713690646) (lf 124809469689944) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023669) (lf 855785095008026656) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 123154362794060) (lf 2214731791) (lf 2214731791)) (node (lf 11363716799950966112276) (lf 138553766740044) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 15101305051) (lf 855768601125404686) (lf 15101305051) (lf 15101305051)) (node (lf 9187586568371679461560) (lf 7231952435987167510576) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627467) (lf 138555109081093) (lf 12550627467) (lf 12550627467)) (node (lf 15369543875) (lf 1135043460841013348) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288199) (lf 882795691481792532) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277079) (lf 999920077514702928) (lf 3277079) (lf 3277079))) (node (node (lf 1035920284480454790) (lf 1135039059036340268) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040845521) (lf 1022435873004388378) (lf 16040845521) (lf 16040845521)) (node (lf 1663147) (lf 8560081966206000955414) (lf 1663147) (lf 1663147)) (lf 3211601))) (node (node (node (lf 335897) (lf 1080958477495304236) (lf 335897) (lf 335897)) (node (lf 131403519221903) (lf 1080966172667117626) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798002144061571222) (lf 999881590043754508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 8560172043696106668064) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027071633) (lf 1035945571099918422) (lf 14027071633) (lf 14027071633)) (node (lf 11511308765289750265880) (lf 1135030265761759318) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555800657) (lf 792711603769704462) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114783983) (lf 7674737344151785357360) (lf 17114783983) (lf 17114783983))) (node (node (lf 2214780943) (lf 1008900880973873196) (lf 2214780943) (lf 2214780943)) (node (lf 1646665) (lf 1022405085738827788) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 12751175700) (lf 66528037642341) (lf 66528037642341)) (lf 3375405)) (node (node (lf 12416524455) (lf 8855274920576303972398) (lf 12416524455) (lf 12416524455)) (node (lf 53331750395977) (lf 1022408385884373028) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211047) (lf 122058542596118) (lf 7584211047) (lf 7584211047)) (lf 3473755))) (node (node (node (lf 1646745) (lf 1035923580867362862) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795126824) (lf 8486529196882861523002) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711885015) (lf 855780695619272716) (lf 16711885015) (lf 16711885015)) (node (lf 7986798647) (lf 828752495416639524) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175955) (lf 1080987064931844192) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998013082) (lf 8855464095949909688410) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272273) (lf 8560172033800502018062) (lf 15101272273) (lf 15101272273)) (node (lf 2072801) (lf 999906881764360248) (lf 2072801) (lf 2072801))) (node (node (lf 11208532131) (lf 1026915279751970860) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 1022413881966198798) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388457) (lf 6493947550754970746902) (lf 132506789388457) (lf 132506789388457)) (lf 3408183)) (node (node (lf 3959775267) (lf 8855473078959908634670) (lf 3959775267) (lf 3959775267)) (node (lf 6107619411) (lf 124806381404208) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913457) (lf 6789140494130157486106) (lf 62129856913457) (lf 62129856913457)) (lf 3359079)))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 1008923970718318646) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443482309) (lf 15235530942) (lf 16443482309) (lf 16443482309)) (node (lf 16174948529) (lf 6494001599448057430048) (lf 16174948529) (lf 16174948529))) (node (node (lf 9887797121270329483268) (lf 139646903238710) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550824099) (lf 1026940568519524428) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 6124994650483552600078) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775456441) (lf 8560081975002093977638) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416393367) (lf 1117019159478976519) (lf 12416393367) (lf 12416393367)) (node (lf 5570601027) (lf 9150666047623862812768) (lf 5570601027) (lf 5570601027)) (node (lf 130307497435301) (lf 792721498568917012) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195149) (lf 990906279982235728) (lf 3195149) (lf 3195149))) (node (node (lf 30239724216359) (lf 1135030262943186988) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 1022405086409916438) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941731) (lf 999889287296352278) (lf 1941731) (lf 1941731)) (lf 3227973))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (node (lf 1062946280693858444) (lf 1144039658134208566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653084887) (lf 6493893502061884063756) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007219) (lf 8560118000500578123808) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 131948912148487) (lf 3288473613) (lf 3288473613)) (node (lf 11437512781245968695334) (lf 1117024657037197388) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16980386013) (lf 6493974567954688507918) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 104465416290352) (lf 2072827) (lf 2072827))) (node (node (lf 10805797005) (lf 1144050653250650117) (lf 10805797005) (lf 10805797005)) (node (lf 56630687899719) (lf 1135039062928654438) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 1044925280483049492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490079)) (node (node (lf 2751782949) (lf 1144052855360962604) (lf 2751782949) (lf 2751782949)) (node (lf 13624729743) (lf 1022408385615937568) (lf 13624729743) (lf 13624729743)) (node (lf 7584194637) (lf 999900282412793878) (lf 7584194637) (lf 7584194637)) (lf 3408215))) (node (node (node (lf 1187975) (lf 1116987273641295879) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 8486466146488078221370) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777753) (lf 855771899526119436) (lf 1777753) (lf 1777753)) (node (lf 2040053) (lf 8560226086891635212320) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 138552827502678) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1135033564296691798) (lf 1531963) (lf 1531963)) (node (lf 1585320401323098192) (lf 999895883829346318) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17114718399) (lf 8117540266714912718896) (lf 17114718399) (lf 17114718399))) (node (node (lf 157232310435854) (lf 138550008266796) (lf 157232310435854) (lf 157232310435854)) (node (lf 7047028807) (lf 124803965485068) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 14898659348) (lf 66528037642313) (lf 66528037642313)) (lf 3359023)) (node (node (lf 15637749925) (lf 1116988373153185838) (lf 15637749925) (lf 15637749925)) (node (lf 62127843418129) (lf 124807321780260) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 8117504223624242528278) (lf 7449927727) (lf 7449927727)) (lf 3342685))) (node (node (node (lf 1812045835) (lf 138550143131694) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914660876304) (lf 9371972912422530613306) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101272265) (lf 7231952416195958210572) (lf 15101272265) (lf 15101272265)) (node (lf 16712130775) (lf 999900283352317988) (lf 16712130775) (lf 16712130775))) (node (node (lf 83573018345606) (lf 1117015861950873696) (lf 83573018345606) (lf 83573018345606)) (node (lf 173726931304492) (lf 9150621008329054142554) (lf 173726931304492) (lf 173726931304492)) (node (lf 827491) (lf 999913476015652878) (lf 827491) (lf 827491)) (node (lf 1974497) (lf 8560226100085774745656) (lf 1974497) (lf 1974497))) (node (node (lf 12013854883) (lf 1144008871808434220) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 1022435872199081998) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 7231817313704694988822) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522871)) (node (node (lf 12550774955) (lf 1135043457217134638) (lf 12550774955) (lf 12550774955)) (node (lf 6107586579) (lf 124809469362224) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 999895884634652698) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3309929)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1080983764853276726) (lf 97318390292645) (lf 97318390292645)) (node (lf 134154915823812) (lf 1022431477776384068) (lf 134154915823812) (lf 134154915823812)) (node (lf 958515) (lf 6789194540624220913696) (lf 958515) (lf 958515))) (node (node (lf 1171471) (lf 1080966174076698682) (lf 1171471) (lf 1171471)) (node (lf 4094058517) (lf 1026943867054456908) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029609626) (lf 7305586271203111387150) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114361) (lf 122056931246118) (lf 16712114361) (lf 16712114361))) (node (node (lf 14564139161) (lf 1144040758250029158) (lf 14564139161) (lf 14564139161)) (node (lf 13624729795) (lf 9372063005305799114848) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 882793492458504212) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162383) (lf 122060287754328) (lf 3162383) (lf 3162383))) (node (node (lf 88859811084653856798556166) (lf 9150611975841031946284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827885064449117683724) (lf 1022431474689376278) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958115) (lf 999890386807996438) (lf 1958115) (lf 1958115)) (lf 3211591))) (node (node (node (lf 581639) (lf 94566925910060) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 1117024657037197366) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 720652908340871180) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 990879885126238240) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 136348502523980) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 1144050653250650188) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 7674566188674247294990) (lf 15101321431) (lf 15101321431)) (node (lf 16980549869) (lf 972874282441343024) (lf 16980549869) (lf 16980549869))) (node (node (lf 10738679948) (lf 139654889193479) (lf 10738679948) (lf 10738679948)) (node (lf 12027736550504451858438) (lf 1144052859253276774) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870067985174806694) (lf 96761050169364) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244321)) (node (node (lf 3288670245) (lf 1080959575597170734) (lf 3288670245) (lf 3288670245)) (node (lf 16040845455) (lf 124805307662368) (lf 16040845455) (lf 16040845455)) (node (lf 7315497005) (lf 936831191234347030) (lf 7315497005) (lf 7315497005)) (lf 3211609))) (node (node (node (lf 1187973) (lf 138550008930348) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715618958) (lf 8486484160886587736122) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691900407449987498056) (lf 8560009903114404757516) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023543) (lf 1044957170078908448) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1117012563281772634) (lf 12013723795) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 1135043459901489238) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321437) (lf 122055320633358) (lf 15101321437) (lf 15101321437)) (node (lf 2089213) (lf 936849882932019256) (lf 2089213) (lf 2089213))) (node (node (lf 6509830161) (lf 8412553061706957799468) (lf 6509830161) (lf 6509830161)) (node (lf 5973352521) (lf 1022435872064864268) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404901) (lf 14899724308) (lf 132506789404901) (lf 132506789404901)) (lf 3244337)) (node (node (lf 8560118009301034123428) (lf 8855419035764380090414) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396716473473078722576) (lf 124809469263908) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 1044957169407819798) (lf 16175194287) (lf 16175194287)) (lf 3490145))) (node (node (node (lf 11476770955) (lf 8926101558) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 9371981919621785370682) (lf 11879702697) (lf 11879702697)) (node (lf 16711884953) (lf 104463000371212) (lf 16711884953) (lf 16711884953)) (node (lf 1144050661371723990) (lf 936838887815741476) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1253401) (lf 1144037459580928096) (lf 1253401) (lf 1253401)) (node (lf 140200551866543) (lf 9372026973210245202010) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 8560280120191559106574) (lf 1859779) (lf 1859779)) (node (lf 3260675) (lf 14899724348) (lf 3260675) (lf 3260675))) (node (node (lf 6778363941) (lf 9150548925446248644652) (lf 6778363941) (lf 6778363941)) (node (lf 6107521091) (lf 124804636262420) (lf 6107521091) (lf 6107521091)) (node (lf 909421) (lf 6789122477532624715798) (lf 909421) (lf 909421)) (lf 3391803)) (node (node (lf 11745452171) (lf 1026922976333217846) (lf 11745452171) (lf 11745452171)) (node (lf 1728659) (lf 1022425979412856888) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 882809990904578074) (lf 132507192074449) (lf 132507192074449)) (lf 3506539))))))
set_option maxRecDepth 524288 in
private def p27422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ec28d451f89f6147a29ec4fd0a7914ee27e853a8a7313f429c453789fa14da0c5c0350315064e01a8192831f00d40c74191806a0642199c03706650bb635e82ec85df1af417742f18d7a0bc228ec4fb0a39148627d85208d831adc3604d8b806a362a28cc5c10a3139462e2902c8ff301143fc46fb806e3942043c6fb002102160548085010e16c282bc403080a00a282ac5a90b4e02347d250539d263ab415a8da0a0a305240a1807d0139413e2ea8528a09b0104022825aa0971acc35a8a629f1f3e3c12350498b7a05fc10c50478d661ac45824fef8cee177427e85631fdd4116023844c8d9b175c33486cca08713dc27c8b26a08319a43358ad6a07f17642ea89f0a07b0fe420f4deb8cae0fec3254d8b80b6006c0c74cc19bd6362c0a88cc0a0773ce43f1503989f2175c337819b0a513e260858f88a06f00dc81b47718ce203c4410877105711d4e4058752a06f11e420d503587de122a819c29b0c9540c635a81eb05b140be14482368fd30fec210476b855a1fa4405876aa05b00cc01a827d03e608c2815c75b0f05204641083ed10213da67b4862ca05306dc5f4501ba0360152813c5db0a71409647187c987f612cc210456b8f9220c43ed84d68a3313ec32a856b0a31408e2538fe6a043202c3f447b18baa149a387c8190e1e01521efc3df0f62015280fc11700e51cb6414872c901f20b4407862c8e231c4402a47258f7e1c5e4158724888b1c5c2228276a03b0154048901ba0161c323e0c7c11032406639f8160a02f046407b501590421dc2809c65320232084408c8110c591d9e4168766a01f20643e0471f90521c7a806c7f50f05402e4158716a0130ad47c450078082011c1e247118e2203a440087289f0f01547c387c28f631c3c40c87b08e8720643a149139222244c0395005818e01ca801c11f00e54006146828b00e53ffe2ef825c88471adc25d8f368837106c31a84229ffb0c8418d84189ff71e1c3c787d29ff31ad479a4fdf8ce23f7a3dcc8210f713fde3c787869feb09e412c4ff384f209727f8c7730feb202c3fa4f958d6a3e527f7c34b0a6d3fb633586c49fd70df47f34fe987de12227f3c6b5024e12327f2c1331f913f8e0998f489fc30e0c2d84fdf81e20af27eec5eb0b613f6e35e8133096a15d27ecc4b31f531af420482f10aea0a5c14c8fa88e6320a43984fd79f0e0152204c6bd0b5e080410184088ef320643bc4fd583ae15ea7e9c3ef08591ff63fe85929fa317147e7c3831f693f362ef82589f971af424e864905e53f2635e81fd05f20bba7d9cfb30f713f1e31b864908390bae35e81fd05fe17a4175863f0db93f1622b841c9f8720c43e446cb8d621b2a7aec6bd1eb91f7e0788dce8e0f1c1c3ef4fc181ba03f27dfc5d11ed53ef632d841c9f770ff41ff80289f7303c40cd8d9a88a71af417d86dc889b114c31e844c9f6f17647b54fb58bba16c27d9c82110693ec61c2838100511b1e35886690baa1b1a295c4f90a553ebe27e85e3069619f429f4fad83a2072c28d4f918b4e07440e58f908ff313f428081ac8e131c243fc85928fa31c1c3e84fab88f601ca3e5c82d0f953ea61c4838700511c1638287ca9f4f150c29447f38fe620d27d2c4ff0a0200a23d5c80b0f553e8e79c88028eaf16e47cc85f50eae20c44014fa18ba21b127c8c59b1f213e7e0bb81b29f3b07f412e4f9b89f617247bf47f390421fca7ccc1e304ca09023fdc7fb0b253e5e2c987cf10161ff27cac29505b13e4e0f5829505c13e4632e851a8d8b1ac4362475b90161d6a7c7c75b101620da7c6c1ab0bca06ba7c5c045035617947b74f89859e01543bd8f8790021c427c2c035039605bc0c74ef18c7e19242254ea99de206ec7544433886610dc3254f819f02387c0e48e2a9f0307140e38e369caf05bc0c64e5189f613fc1994e4f839a072c1174e4d9f02393c1ac8e569c97392c1a983511c99392e72883591c953e0e7c18e5306a2393a7c1c35706ba392a7c0c36106ba39327bfc6bd03ee16c27bec1b9038e38727bdc033045602727bcc1c70386382a7bbc045039e01ca222c82b0eb9110622284410c953dd630883ea9ee7011c1b580729ee313f435c86790c951aa61ba86a90c2215ea7b7c1cb008a05bc0d7479d808a07340d8477f90521e72399c2e102b21dfc41687329edb0b4416980729ed71ac433686cc9ed3204441087809ea30fec25686bb097a3d427b3c5eb07951df6418877c9ecb1ac414a866d05c22c8c3634f639eae135a382c70510653d2635e8f489ec3172c1194f4d89ee194c2de8f4c9ebf13ec28c4f5d85da0bbc31b859d0d813d6e0918142905f20bc59a86e9166d3d6609382e09eaf3ce43ed4f5581e2054a7a9c6bb0802130c7a8c38309353d3e35d840109860e0c2514b2390662b56416877e905f2cdc417864f1646171c3268a398d6e12ec360482f9672198435886c9105e1c2440d8b3715aa1a2c1628a3895ab20bc38487e30d6e115c22c8ad50cb60fe425d86c1083216cc2e385cb064a2c8c4d284f71e9b05fc2854f4b8d7a0baa7a4c1f705dd3d1e35886c910661c143e5837d0b7e3d1431384889e8b1ac42ec8f4383c63d063638f3f8b2620cc3fdc82d0ff53cf614a82de9e770a5c0d74f39906220ba79bc65b0d813cd633686c88aeb128432482f0881312842038409005115ce2b980710ae9) (q (ReplayFast.packedGroup 6 0x2024246848915b6048c1f6867708de113c7e4844b01d627d415e819b06962cda875c95305f6179c36e867b21d62b6a878c705091943be0cd8fdea1db3ec42d850eba1961f7a874c4b90df1426e2f1909aa117195484550e78b1a1222872c07b00513f6e2f48fdaa1c719bc3338b34a1bf19d429f50638972418a4f7c5d913dd428e338866715b1418e83184cb094a254c57e8b19168a19b486f8b410ffe20d441990150fce1f2c56a90d115060fe455c837d091a1224091861d0c563f244fa8f47135e07dc178863f058a1a2c15c82b708ae03ac0cd90a2a1bf254c5a284a515720df486f8a83052a3f9c870c7d30fa23fdc41c88170b163daa86fc37d08de195c33b8953168a19b43ff883710661fd43e5848d02463f244fa8f47135e07dc7a482f1060a0a5c3578541207220bc2f1834b0ad206ac29f50dd8cda1f343e89011107216147b547f38fe640e286dc67d0a714366337819b20723fc67f882b6a1af1644246506392a62bf43718ab916322d0483184c915b5418e33380f107de11648318808a1ab080c17750d38a8214e2831d0630859434614a812705c216447f350cf8fce1a2a866c1f304f208ca865c0fd1f82037c17650c9852a3f7a863c16700e543162d782329fa703c43388fd2a1870a5416d50c1823203ea85fc06b066542f632e90bb86ca0cca85cc3f9083942de1008f4aa16b05ac0a150b387f642a2858c5e70db942be03383eaa15b19ac36450ab8cf61b72854c383093542962f383c6a143045407b4fdb85fa1b72500c5c90a4126fe2e586c092a729044df90a114860fec25890a5147e1984211859b0b3a172c2508fdb12a6048c50081e70d9220cc56a82f505b94266210811d06de120250fc1f71e9526fe84c89bf0dde29024dfca1f145242844df84a7141d26fe5218a1f141e0df48528a3f0df2198425d86c10b96254c854848d1fce048c5008fc91e8e26fa854ca430cc2429e3e888390d9142963748a40a14720bc1a58450a1431b7c520509f8402080c7dd509d8cfa0d2c1fc846b0895422e33a908aa1370d2c1e050998cb6290284bc2f920bd42567d9842ca117158429b853d0b2a17947d6908b0355424e1fd8418a12305cc0c5508f82663ea2846c5cd0b61422e0b7851aa113052c21647918f761e42843c5e10cf20da41bb8536a10b178433c853f0a6e07442be508387f21062840c1d1035541fe25d8418a0fb1f2c244507b864e1e6c02a50798c9e141a83bc085078941d63d9881aa0e71ac414986c5101e20ca838c7d10f2141be04180a8a0db0374835c11701ed41a632785450d11419e0fb82f0a0cb07742bd50638f721f32830c7630e1909d6386876304e9417e0fe8f4aa0bb0e0c1fd905b8966126a82cc65d1ebd0a06140827f00e52026253837d1011413e2538fe8a06b0a4c170502f886a1202816c70709ad3fa61be84889f33074c0c94f5983b615da143c287050a01ca79ec0dd01ed3cd61be848c9bd71c343b18276880b1134225840501ed20c622c8686905b07ac170482b83b615ea414c7b908550f0e2d183c290430c6c1a6481f8a8a1a1a40cc0870e051cce35a8732810b0104042475784ca1d5a2bac6bd0ae9205e35a8f58902b13e482746cd8d621b32409c6bb1bd51ec627c87b0901b1714817480b8d6240d2404c6b31fd120062e98f988fff1ac479a47ef826e346a16ec6b505b9141e27b85068a4f13e42934181805e0602193c031064d0ca60188328812b00ac04a409180560242049c02b0125025e015809681e700ec07940a38072028a0cfc03d033d068601e81a0833b00f40ce432b80620caa074c02d01d11f9635a8f3c867700fc19d433d807e0cf219cc03f06710cfe01f833e8d931ac4364452989f214a23f0c82d0fc91c4e41887128f6720c43f7476d90621db237fc8010dfd1e6640087988e9320043a4474590021d1238dc8010e351d8640087608f4320043d9479790321e5a393c8190e4d1e3e40c87a08eef1e3c3bb47558f1e1d5239cc78f0e711eee3f087ba8f5b1f843d647378fc21cda3fec80b0ff91fde40588088633208418c47e79042207a3b4c8210ed11f5e41087e68f1b1e343eb479b8f1a1e6a3e3c78d0f8d1ed63c687b48f4b1e343d247d98fb21fda3c4c7d90f111d8e3ec87628e971f643a547478fb21d1a37ec82b0df91f5641587d48f2b20ac3ca40879052021a316c8170c591e4640a862c8e2b204c3164713901a18b22c9c7ff0b250c663c8831880ab1c5402a470d8e260152385c70d00a91c0e385805480231c0c00846ff8dfe0042380c70100211bf637e80108f0f1e1c3c7883b0d893e9e2e784f91f4d0b6635a82d885c31ad417042db8d6a0b6a16fc6b505bd1236359848c89231acc24844898d661222245c6b30915123e359848e8a1313dc284450b89ee142a80bc043202d409e27e90269f3f01147cf4f8b83963e2a7c6c0451f193cde35b8f369f5b13ec7d64fc180863f0272bc1cb1cad3dee0668f7a8d53077435441ab808a06aa0d6c045035906be02281ae836701140d9434d808e0d3236ec6b90db906c602281b0831b00d40c64f3b808a3cea24fc6bb093d127635d849c85e71af417944a38d76128a24dc6bb0935128635d84a0864713fc191453f89fa14fa07cc04301f103f602180fc81f7010c07d40a9808202a204ec033013903de02180f68a37) (ReplayFast.packedGroup 6 0xc7419947438cee19d41a6400980a6084400481810e861d1438c87290122001c074524d83ba15e2925c8212493178c29c52478212451203fc07f010216c2922c4392479000e01681610e7a1cfc38b870f000603a28e9c1cb23a5490e03680fa8e2300b43885241805a04341af8710a47f0c54292833a812b01d41c98094a47b0464885523b87f21152064c033019201ca8a8c37322a148e619387950f3d48662f59218a46f0edc1de85b0849f092412785b0a46b03648b052338e4603a2918c0cd010202728ecc06d00de14cc2bd400d86e20032289c5131f091c9608680e90e4a1182221c44323b148be06e9016a45b007c054522b87f211bc32b841ea45300c41ad8fd6974f10a45d347e18a121f843f852278be2480a912c0831f49488e5d784d517592fee2d4922297132e245e98bfb05522e1a5bac0af16e9488e11a9139046540a62f88bc6984304345e44a398b9618cc51c4c1f8a862aca5f0cc1f18420d646164bcf979e40a45f05221822204245c7521f9c9e06ba90ec72901d1486e060921980f602a290bc035006608d290ac077012144e627d850122712e2690a8b8905422e0a90ac2a3054e2f52909c4eb23e92f3e0e181bd179d307e1b0835d183d484605a80bd16b9483e2cf85a7078147f661684d5186130be1b491fc985730ac26a8c2ea41b2e3c26a8b8ca41716d4588520989f614048f752078a8a151c5844bc38a0a2f0a902c7990e5d2e7601f803b1739480e05d8deaa403164424751ff87de122a3ecc7d90e1947f627e84ff086a0d328fdc36d066547e602a879b065547de1b691f5819a0faa8f9d06104d947c67c28258a3df07540c751ed977a2ed41538b80a3d701bc036857685b71f4c7fb82daa3d3196436051e7826204b401451e58ba2478e33086c49f0f3e1c23051e18b2a167412e51df82ee0a6a8eecf8523a6476e2e48f5ea3b30ffc07c51d787060f1a8eac1cf035d474e0b7818aa25f0fbc89751d1831e3e140eb8538a16f0a5c85b51cf8a7e420429b51cd8a42075c7af51918c9e4642640cc811d06084476151cb86261a4c34f864aa393185c18951c7818641ba8e2c3ef0921433e8678834a387045407c51c18c92124c24b840905e51c4e14886710e2546fe1a59103236e115429f901703a246f601181aa898b131436e51bb822e03ea8dcc06701ed46de1a5867d089546d624b8fa8a0331c3c80c51b38b9208ca8d8c54f0d0d46be2588f36a35b02dc136809120161d728d5d18f0d0d46a634491a78fce201a3f5c50707361eb43f551a583ae064a8d1c2910e2546861b88332a20b1eac3a9839b220a08628cfc5d10b6e46761e985f285b3079c16c519b82de06aa588c5d10cc2153c58886c4a31b463441b51998a2a107a8cbc7e1100944c68988834a32b153c8c9c509231e1a228c8c54f0a0d463e3f0881ca31b1fdc2fa518b8c7a1aba8c4cfa30d892c467d185f2905f20bc588518787d6031c1e5518581be038434ac6a10d2a192a8c1c0f92303038406f864a8f1f02cc04987190f1e0ce286fc57721be15f28bfc29704020bc28b0c351062a03a48b08326a2fb007c0138333013a19748bdc18722f3172428d5177822e073c16a514f86e20ea48a785b0a2eb14bc21d834ca2e702d4015803b01ae1c428b8c1dd0d5b047c35645ff86ea0fac30385ff0b6145be029804f00960f263e0846082fb05f419443c387860f226eac03f007637523b1c5e10db909c6386876304e145b6193871d8f361c728b5c57b22d301b424051678816192a068c0d107d545960338480a2c718bc31e841ca2c31e6c395515f823a12028aec3570e1d456e2cd85af045d45660e0802f007604147eb5157821a035c21480f2a2ab120432b86750c95454e20684150c95454627783eaa29f14341995135818244d28a6c5150665452e071864aa293035c074514782e6063a889c513031d003628a857c801301440268009001a444a356c6ad05a9444e048911301d1451606c80e8a287038407e51418e2e03a2288c5110665068615a816d034144fe2e485b10446146a89ec075014544ee3628b2305b144e60e9818ea22f3ec488b51378a4615e21efc35f09aa02f41ef513580f60272899c401089d44c63f38688a25f199422c842aa25b1acc3588b02a25702c40578e24a25302f40598cb6a24f0d7c6165125a0ae113a891c63f0c92113a410c365104144863f38834a23f08940c6511d97260aa45f0511b8d963d5c26d47df89661f7a88cc11501f51f7e3ef84bb15f9445e2f185b0997b054465e511583863f5a889c71b0e5144367eb910ca2231984364510f90721ffa886c7c308c9442e06e80f8a2130a4415c510781e20ae2882c17b064a14823efc4bb0fbd18963e987d11fee20e431251038bc619f41a58536a2030ddc2be50ff82fe194c28450fd852240423efc4830fbd43ee2c882e0a1f320cc56a88168c4b1b2c364858b0c4a0b8287bc5d90d9543d60f58816a1e707cc11950eb83e60972870c12705bd418e0bf82ac8fbf12944a98afd21d62a0c14a81270fbe2d147f5848d0b22162440b8b231ed53fae14a90e08fbf2bf48758a83024e254c8318feb05fa3f6c702867b1f821f7c56d4feb9506049c35984a513ea3e4c3c28ab90fa23faa875cafd20c6254c87584b9168a19b436488330f9620d480a84a50df22c641488ab906fa))) (q (q (ReplayFast.packedGroup 6 0x6400a80e9025202ac02680b5017202b47108ebd199e0dd490280731d7e046e08a811b24be36841ba872b0f8e1c8c396801d004600945f78bf10852455c11b846520a60c5434080a9079209448a78eb8825331b406a8d3f01d21ca438d87230e621cb489b80951cce00b4027801d00320054011802517da2fbc5f88711069e144c8cc845724820d6c1aa8eb91d760ccc7dd841d0a1a129422091810c9636840718df3252a01dc749809102da085c10686ff06f60e6c88287a90f060c641f883f501e63e54094444197de2fc431f852f069a110476151999a7e02547338c6d0a2644dc06a804f0e220d3c75f91991d7249ac2088ebd240a05228ccc34f06a20d6475d8ebd240a4a6a289d13701aa013c388834f01d21ca438d8019002a00945f78bf10126002c03b80751be6333c06e80e501c6368432585131d7e45d475d83531d7a031c03986db823e14c61538eac8a27035402780e9248208dc92f8ebc87cf0ddc36d423786aa4662116c22d0b3a08da04acd3f012a368494191370a26388408a83e7009e035400c80150a621c4475c80ab00e63dcc1ba8ebb1d7a4a868b080b9253f0e446369293827a3b02941cbef17e204340858ebf1d5a461494191cb887e4a4289bc02323953dee01f87108a2734fc08483e7009e035400e802317de2fc489b85131d7a472c38880b5015e31b46678f7b01520ea42f585b1044602728e5c03f007a3aec94a8e928a270f9c69f80bd0212013c06a8512a26f34fc08483e7009e035405585138e2200fc01c91cb1d750f9e04a8da101be03840128bef17e20d3c89b8ebb0a623ae41ad83591d7e3af408c843d24ae0d341f39154812b144c75d85311d7202541ac9292a40b04740679256812b144c75d85311d720dac69f8101007600b402780190046481494f806701561c3c38c92691c42032406780c318da3af46678095040e062a94fc0151ee64a7608e929b9c4249a676183bb24f948162898ebb0a6234fc080803b01d6013c06a8015240a4a6c7b981210e2249a409e841aa4d331b405c80ad24d14a6e080803b009e035494cc0ab0e214816080803b009e03549028710a4ff019c06480cf18da0e4c75e5205802a02ac7b9811b1c4202f405792688a27009489b85131d7e481475c926386e24532922c0b91d7948162148023062a063c281833986520ce43c9519988521c8c19cc77f0671144e89b85131a7e008c1bb85311d7248148cc818ea40b03ac00c8015004602ac039811f023a414c71081ab015e49128ccc503062a040401d802d009e01543cd8328a26f0d442988eb88a2734fc080803b005a013c2898ebf06ee14c475c83151d8644dc02a879b2332140c19451998046063a89bc019002a02ac039811d1c4202f405792651d7914c601180528a27008c89b8eb900a714540c7404f804606d402985131b42013c75681c10392399c762853106d60ddc1b88ebb1d7e3ae469f82c1226f063c281831522ae481419446db823a0322298c019002a008c00e8fbb1a7e013c75681c91d8a070473381bb1d2606d40c791130a2a107c0d79263009e3ab40e08e6703923b1428a8eb90a06006400a8023003a3eec0dd8e9300a62fbc5f885230a6614c42b08ebb0c960c5407183291be61e4c3cd877f0e560cf4923842522be3882296c02303e606aa1e4c52d035a177c2bd404f9a7e013c76281c31cce008c0da818b031e17240de8e93035607cc1198f8d0cba4a2c19883c90db6046c7108ebf24fe3b0a36dd25701820c1487543c9836a047c35582d482fb1b6c75f404f80320054011801d1f7606d469f804f1d764a5474981b71cce1ab40c791132331013e00c8015004600747dd85131b4206d43568ebf0852013c75c841f0d46444c32e82d51cce01bc89b817c809f06d43568ebf00a6013c02580d507921a047bac46522821efa1e4c3710d5a3afc16a8067023638841e484d5099a3dd475e47958a2a15e20bec31500a610a419e879f0f2a05f294bc1af1f1a14da94ac533035d4a4e75e83ab1d8505f6029817ca523047c1bb928fa4c61202946c65d031d4a2e0c591db031d472e76183bb199d144e06f80e1036a144c756811705aa0c3c5f78bf1060a472a944c42501f5144e0da802317de2fc40dd81c103923a4c7338ec5035e14c42899180a50f1a948c05245a48a333a942c30f1c414a0e011911323014a060d78e92a4ff043406a80e90e2e1cf4025816109aa3af41d8927d999e49ee0a7814d1b4203746f9527981720e4c04952738d0a49ca93bd18101ed49d633d84c9216149ce1878eaca4e30d4c19c526f896649b61fd84a0a4d70e541c98ec108223ae2934cebd24cf0eb4667525d8722458236dd1830db5491612a8eb6a3070c2475b46db9a7e3884761925d17de2fc436d8149028601f49228da10076053c06b8ccf1d6e03041dd80a907723aec1df83b104aa094c75e8e930b620d4c05e80c10e2206dc04e822b1ccd1b6e7108ec324ba498c208841309663ae426586db1be649149338da11d7a053c93246db9d862fbc5f8814b1b423adc36d81192305499e09d924518da36841c9814f01ae458466783bb1d7549961d88ccea4c7138476152618e7a058292fc3ad1d7549760848d3ea4b70fec24e525986e613c4240515d807e457292bc015003201ca92ac1730535494e009801700e549461a983dca49f) (ReplayFast.packedGroup 6 0x37041b08dc51a16364c39186ad0db51c8e685871b83ba1b6e1538db08d430c6c1a786a50d4236fa352c3ab1b851a861b0914d1b891a568b1841d083642f422845ff83aa08b212fc06b22c9095e12f85a504ad156e2e982428a631304516452f8b8e47a2296c59d0d81138e41d86ca87930c2485842379eaa1ce441d8f6a825304a40aa417d8ffe3d54094c737107103ce1418ffe81bf07ac7b2409582024522027c095009e109407992431b41013e69f8095079204a475f82371d76037c0be8d3f005a025402780d501d23dd439486851d5a073c749803d09c63f5a220c5c10a3504a611b8ebb01e6368404a806d00e200945f78bf1087a4a3c3a186572301037e0798da101be02540368071004a2fbc5f881291d8a0d8c1ae8ebf1d7210f4947874322a504a669f8129012908de0798da101be038404a806d00e22fbc5f8823706aa0d441ab8ebf1d723b1434a8415251e10fc8c042379a7e025411b8e93039e3ab40e582a71ccd0cfe1038190846f34fc04a8237067e14941e4cec50253075c0ee8128846f05f469f80d522821e7a0bec0f31b4234fc04a806d00e22fbc5f8810d02163afc756823723021a9494784391d8503ce1e480f282371f642ad40f381e6109408d817c863349241a640e581ca452a08dc0f30076013c2148ebb1d860c641dd83ab199e3af41af84411be634fc016870f0e3249ec08d8e2087cf01d41f3444181e63b0c2148ebb0776054466740f381e6460c71043e7815a024a1e4c1011a7d046e09c8ec1026e31b41ca8075012503ce01d80eb012a01a402780d5004a040c0a58df301ca038c69f802d07923af405e811b1fae1c0c397877f01e649ec7618eb7199e41bc12a83bb1d26414c75d81dd067e1494762437b86d201ca08dc34f06c20d4c7628ebb17de2fc41ac835f1d723afc20a91750c950326903882e812b013c06a8019002a34fc04a8ec50192046c75f836308820dec1f381150a5a3af4067807306ce3dec75d452d88820f9c08a837b012a3b1408d8ebf06c6032469f804f01aa006400a871101d200fc01c8001000a1ca475d8ccf0e361e64061807306ca3ae493c929f064d0f9e1bd80951d8a046c75f8363019234fc0278e2107ce3af426a80028a2700fc80c45118f6a0f721f3cd3f06f60254762811b1d7e0d8c064804f01aa1c4401f803924ce3aea1bdc0ab0882006400a83e700e6045471080bd015e0dec75e43e7812a3b1408d8ebf06c6032469f80d507ce3af405e80b91c4231b409e8ec1099e03a439587c724e611a21f3c06f09c63aec04a8ec502363afc1b180c91a7e0354011836d1d720c54919877f0a220f9c19e4511a5121102271c3191d85110604a8ec502363afc1b180c91a7e013c06a8da100761c4422084291d860c6475d444181d21cac3e383631eea1184342815f250a3ab21f3c5230a4a4a0218cc3ab07763af40598cce8237046c710831924d23aea18cc11b1c420c6475e83c9a4f60dee9328ec28633032404a8ec51a7e013c08d8e21017a0d5c01f8318842f1a7434891808237032404a8ec51a7e006400a811d07923af408d8da10076085c75d90c701aa0dbc75c92a106c2013c18cc0d50e21085e08d8da1023a006400a802517de2fc41b480730186333c0a88df301ca038c7618369023a10d427191550699046e08e8019002a00945f78bf101c2037c08d8ebb06d210f4039834d02d2455208dc0951d8a0f2475e8361023a032469f804f01aa006400a803f02363ae41b7929900e5046e01f80dd1be60d84016804f023631b403b80b9203649e208dc0dd1be6046c91a40c99a7e03fc0288109020204340858e211b423afc75680dd1be60324636807706323ae41bd8ebb062a085c75e83c986e648121bdcbef17e20da421e8237250e4a3a18cc0df17de2fc41b79153046f1a6421f928e842f0e4c8b69278819334fc0868ebf0212388402880ff012a3b1400c802301920da41b783731d763ae475e8315023648e418a923f06763a4c29181ae82370e4494940959a7e006408d80950212043471083e71d7d025608d80951cce34fc00c8015042e3afc1bb83e71c421b6c03980c124f9085e69f9137023608dc06a80e90e521d1422b804f06323af492080bd1c4204f4760821706d60dc475d925d1d71085e08d801d027a027404a821708350c6604a811b1a7e44dc11b801d013a456c06a80e90e521d1422b804f06ea085c75c9229003a02745f78bf1083604f425c8e210bfe02bc0f980a9199d085e01283330a06143410b4237809e035405580cd24823af210bce67009e081c11781810a5a05b4749420d9a7e04a62988e66823734fc89b8c6d0252083475f810d063203540748729009e009411b821724ae3afc086804d016a02e40568e211d7a046c6674319809e03541a78375248a1c4211bc0d5021a03a43949137009e00940558217a452144475c420da26e013c06a8019002a0ddc35084151d7208346d08101042e01cc94780ab0e220d4475d84351d85085e080804f023a4a747108ebb06a245ca106c377226e013c06a8019002a046403980ab041a1c441a88ebb087a4a3a106c0dd1be601dc00a83770032046403980510212042c7108ead240a49fc06192911d7a333c212843d1d760c543c741299a7e2fbc5f88129020204340858da11d7e3ab48c291cb230104a66368d3f01aa)) (q (ReplayFast.packedGroup 6 0x2b1a193c555064d4c061928420a5ff193c2dd8508a5fb07cc11752fb88b2135a3c2cff710761e143e883ef0d8a162424852f98b5e096a97bc3fb07064b127e2cfc50d154bd61e9920a891f189c24752f386961152978c1f304b54bbe1dc85b0a5db19f42f28538a5d701a403382d4a5d3087c11385b0a5cf176c29d40df8bb2037a972d10315f1490e34385f308ae490a971c753043546ce0fb91b2893f04cc24f47b18a8e1ec2257c4af1ea54b861629108a5bf151c0cd8756a5bb078c132821aa5b70f5c8f951958cfa4652949c29505c1486633e9292a4030a5435981272396486490052d98b46096a963cb1b258e264a96bc4fb0b923f8296ac5e10cf24652969c76905594b4625a908e9fe717a47f94f9789f2175c7cb52cf80ce0a3a573cae515ce41a44c252cd868a0c8a965c67d24f54b2695b91e4a58f079c962c2950942048c96286c88f53079c3d4500d8a8e31b480690388d1b0ad43465201a4020b828d5c54f235636fa962cb2305c14b0e33e834b236e48bc22a52c1833614a27b4c5910b1a3da440b51cb852a049c8e545278a8e149a95fc80b0e0b1c147f652bd8ba23fb2873c6b30d8a20d48738832a27717640f5913aa57740443e68488a5730b7c3bec77d0fc52fd61328bf4a56f20cc56a82d8a56b0a4c5758127239612442c4858d20e520a64148834a567169411952b18b823d7a40ac54510294abe2e28232a55b151487f52ab8baa14aa7c7cf8f0d892c1e2a78b06a553050c0a4807d02694a9e0e6828ea54b07cc7f052a382e6192a950c0c720dd4a7e33d864aa53b04cc7a7529b896a3d4a94cc4c72161131633d84c4a52b0d2c33e85e3239d4a4e1a591cea52317543cf528f9c46368c0a78cd0a5130cd41e552878c7e1b72942c55f22054a0e09386250915439e80887cb21cd4a062ec86c4a4ff3ce48f250dd8bbe437293ec55f0c3149ee1a491cea4e726742a289a4a4d7056c0a0526985fe417a8d1c6672345499e2f08536a4cb0f341e1525f806e00d4290525d8cf6112a92cc541220549163d5839a893f12bc24f5243879a13d2899c6772265462e31a918aa20f19c4883524186c20f7291fc347247319d429b4245807a00e412252358c6e18fc3575233808a011c29f51838b9e460a914c19b100114a62e785470cc614a24e6c5470cc61a22380c9c92206273225ec74b0e01127e1c184bd093d40ce012802720653f862f58fe098f317ac1e0439198f20e4463b5197a32e17ca90cc781091e481e2c69010a1a71d6c3fb82410bea065486952058bc219e429c51e9877609828e5c6b50f9a1f4c8088ff70b1e0b828dac5c9030e08ba8d4c0990289466e2cd85af0469466601a8033045946560ca8538a323009409a4ef381ca04d263dcef3072631ea87ec66721f9409e33e9026a31b032c04e4def9b86337e0a78cde8f3338d43cc8db6998b37bc0a68cc4a30b066c8a051838a8e17d28bac1fd05dd45ce5958545166d45b62a78b3a88bf13e4337819b08bd45ae0bd82b0a2cb16d48ca452d8a5a0bc28abc5d30be945562b0914f8cea14e28a6c149019641425fac5b90ba6078c5fa87fc8a23144402a411b86c2046a1a4c047069200a23d9c7b31005452e2f58258a0ef16942d485af20ed3f2e7e585af093d4526778901708a9450633185cf0a8e14a483a8688a27f14848e6818aa0fb3fb41f7907d106544f60f58295226f066c15b82410eb61dca898c5410be944ae2e2912983ee08ba88fc54f222f44c48f251138ba216d48f2854f23193fc60cd8ff1220b151481c50dd83e617142d850c78ca6153c7ff50bda35217d2834c5bd0ca6153c7ff918f21fd414e2a7901a8fc316d42a187e12005406e7ff912123c9400e2a1903885b30a4c17a82d89fff0b143338688800704240014f9389fa445a3cfc6b10f3d022e2d5808a8d2b0fe434a4f8b89f644fa1efc11107bd3dd635890dc8f5319b43d4409786b2025a7aac10322e53aee1bb916a8927124c8da47578ba61d5a2ffc1d90bfd3ae61ae923e9d2704240744e578cc641a2195c1d70655014e0eb80529be7075c8894dc5823a4962006c1d7001937060e892949b7f16d48c84bfb8b2e2fea6dec0ad227936ee0e9911e9a7f02cc8954ccf817e44a240ac66910291ec633487b098db1ad47c94c4b818248625f8c1cb23351d8e33c876297db05bc7c547b5806a395a3d4c7871f291e7e27c8f3f0d8d022e072808b02691e660a78cda8f2f09f48794795896a14ba3c7c1d920051d86199802101391d160e9818a8e630dd430a846383b615f222fc80f0ede0ada028c45f00a2118a38ec65d0a3d0cae1b88794812f02e41c9832b0e3a025a0c0c16d03011cb632a851a8147002c05147238bd60f12352c5c50c31001601887970e1e001419346a1818a41ba004c0091b760d446de83590d4a36fa1aad0850ae500263508dbd06a636fc1aa8dc109de002238dc5950b4a08ba004c6a11b7a0d5c6e28d0b0e5a364c38d86a11b7a342c3968d9306ae37141a98dbf0e46140c30886a11b7a0d4c6df8051009a0d3c8fb80d10012312a391c6a11b7a0d546e083571b8a0d4c6df834f0e451cbe3b087408e5b1a846de83571b8a0d4c6df83551b820d3c28a81d70e471844353857c8db7033404e46ad811602242d844418cba1102067c0cf07d500260048da08d431a943508dbf06be) (ReplayFast.packedGroup 6 0x1fdc3d585830b1616440f881e7135e26844ba855907a617dc8d683a1073e1294192865d0fd10b1e06d881125ea230416343278ca20c9c1ea8ff9084e204433380db1ff220d43f38fff0a82405414a82c5056e0654345845908ba121e0f592d288bb0b144f589dd218e395c9394427864e20d433382c5084d0f5619386bb03e64b5c1ea442789660fec32e858e87ab3fe441a87e71022036c19382c5052a199c80a82b7032a3ffc2a0868b08b20f548638279233207cc25989710bbe41343a643d584f246644878ad109664bb43a68b27139a2caa193c65101b62044333829507aa3fe441a90150fce0c9c4f182c51ffe0adc3458541033611647e28af8864f3fe44198ad50f960c9c86843d59ff2109c2e481f304f208bc0bd832701b620443338295106a20cc41c8769202a1f9c3e58ad50e0e3eac8688a9b058a3ffc15c82b70d160ac408380ef037a1174388815f07aa136a213c3271022199c14a86b524fa2bcc27b84871ff2278c41b88350fea40543f39011220a109c57c44879ff22044193927d15e613dc33382950d6a20d480a87e7090e404293ecff910661f2c56a90d0a4e727d481389f0884f199c1628fff05721a2c2a084271f8b440c56344878cce0b147ff82b9056e1a2c72b8541084e065457c92ed158d0c9e06d8811094a0c9c2438ff9106a1f9c32e8667058a1a2c22c8ac707f2163e3f38fc4890f129406d8811052a129c7fc883510661f9c56a848721ea2762243c8c70b92197492f866703e609e4119822f0132061c1628fbb1f890c9e4088667052a0c9c57984871ff2278c41b88350fea40543f391051ffe0b1457c85410572440c2aa44879022199c06d8af30b1e2bf42e2828915360a540f9822f02f60b147fc8837106a408480a87e725fe0ae472b854125ca1552193c81101b6199c14a86b5094e3fe455788c5118220dc41a883309ee163c81087e715aa404455c848707ea0fdc14485c505c207842c181f103de08bc008817b0f363ffc193850aa323176c93e516b8042464287ecf53090143b62ee90eca1f7048c0a344a38706128a3dfc4b324b51d361fd85c5051207cc3df46fd8d763f822c7d1e5106a1f9c90584cf2361036e40886c30d021bf42f686f901b6049c06d86fd23ca20cc56a87cb052a0b842c8858f0c3a12422c7c2950dfa47944198ad505c207bc2c780df01b6199c41a90150fce1ad480883ef058a3ffc4e682b9056e1a2c2ac8557020e067c23087c70e993eae01e803b0579266e32e8421083a0cc47d540db897205ac7ad86fd133643ec2e4865d23ca20cc56a88350fce40543b48667052a1ad4170858f058a19447ff90fd05721a2c2a08557084e036c28d872522d543ee25c816b1eb6204414a91e510662b54170858f01be20d43f390150cce1ad41628651218e3ffc87e89cd05720adc34589eb0a822c9c213819525da2b424cdc4b902d620447ad91e510662b5414a82e103ce3d444c64943a1f612423dfc23301321aec1c18fe1094204b47d246fd9022199c14a8943124a24a458c8f5115fa3fe441a8833202a1f9c3e58ad515720df40938817092207c40f7861d07ee0fd41f786fd0f7e0b147ff82b90d160d8c076846092f713dc2dd899a92e3193c33382c51ffe395c15b82b90a822cdc0ca80f125da2b6a4a1c8110cce0a544a184830dee25ec14485c512e2279c7fc81f3106a08bc3b490150fce05ec16286511ffe0ac415c868b06c6035c39283ef256925c64b8894292f7204437b8943052a49cc4cb4971824e037a4a1c8110cce4bdc37b8aeb132e17144b888350fce250c32e84b307f6199c16286511f89250e40892f70dee2bac2598667132e17144b8883720420a241fd86bb161a250c4f381f3045e2a940bd92ff0a8a25ec58a494389ee250c2dd8aa492e31aec3639281162a25c44f3530b8c96039414d52f79022199c0f386f715d64b4e25992f6a54b05ac25c814292f713f47f0497189fa4a924a1c1eb13360de496248118cce0a5435a894312e2479441b8835106640843e5865b0976108c29785cb10224b4c4bd896f20470df4811497ba3ca20cc56a897aa5a71ad414a866712e2479441a88372042196c25d88110846172c29786ef25a62642408c7e710214b4e4b891e510662b544a18993852a25ee0f3881692e312ec21186ed0a5e172c4c98aab12f625c24c9c94313263fe44198ad50f964b1e25390d09327108c2e586ed0dde250c14a899324e7079c40b8ff710763fe24cdc6b50bb207ac3fe497b8c9e0a54162817f05b20bd496987809287250c33382950d6a25ec8f28837106a40843f3865b0976108c29785cb1336204627b864f10224c1a4cdd2c9130d25f62e3842292f7250c21186ed0b96262495b8ff887b319447ff43178d6a079c2dc87fc858f479441b9021106a199c14a86b509ee193c889911f241636fc80880bf05920b1c1ec831720f525161e883d71f0d250e3768795096a1bbc33382950cb6108c1fd859b0b66172c962858b03d6079c7fc8837106a40843fb90150fce2514983899112de250c1e985f30a82151c4cd8667058a194434582b708b20654976897a928b199c1fd92c503ce07ac3618295258e25144ce864f0cce0b147ff868b056e15049398459032a4bb44be53098612050a983cdbf23624c161928457083146c632791b0a607079c4a3455581e2)))) (q (q (q (ReplayFast.packedGroup 6 0x20ec54082ad05673fe451f42ad90762a0419d88330f96408c55b421990662b5441a8769106e1d4c81085bd03ce0a4c17a865302fe43fc7ca8219055a4c94159850b06ba071c7c4483b8e422d0c5a0852f165216f451589f30bb2078c5a0852f165213dc3908b430d662adc1be8f3f107528ae5a0852f1652081c0bf82f9168214bc19d90b703223a242538ab68e431b7c5a0433b96821bbc08d40a380aa1c3c3d2872101460cea4f2cfc11b9d1fa62eb87e88f3f17540f385bf0f3d2656054906f21a923de0a68cea91e703c411c81eb052a0af43b7901515aa20d440b931d15f616045a148f18bce0f2a41dc7ff147d1e161f7878508ba0b84419858b0d89160625983a387f640c208dcb1d11e2046c53582d91fee20ec99b88f2873b0e8c2c0839c91eb13f427d857891e71b7c58f48f1a4d626523f4c7e9033640ac120448583e63fd208dd259090a28ac7e489e502362c4c0cd85d9266a265499e88370eb6200490c8b168fb3077416a455d83ae063208dc4851f9227942ec933d106e408441a9335132a046c58584f7145619b435888f711e60a4432990ff202215042ae92490cfa2b341f78fd915d1157608d8b0b0ca64cd44ca85bd090a3f244f285d9267a20dc810817f0a1643fc1ae8a2b052220d480a875b0a4619b48bf88f511e206540d58f8f10020af415b81b50142157408287d88237046c90cc6ed1639046e2428a2b05223f244f285d9267a20d480a88370fee1d6c28185230cda4cd44ca81e322fe23d44788b170b7209944008243032e02842f19219159a03c415c82c30bee046c2fa4f8f890a28ac3368fc913ca176499a899503c606547c7533f852e0804179533d9ed628aa242c48502662ba299dc2111b294ce666e8e39029e36e2242c48524b32c7c36f8b1c890b121458e4aa3865e1082242c12324b214bc585812b025e4ce43299337106a4cd44ca85bd09ee1acc17c8a2b13ca19b41488f452022121455153398d86120c99d87e32672496692c87d110724cda99cc8f711e642dc0149335132a14bc58585bd02fe194c99c850b1f62132c192905725994cee79c9336a6734cd44ca8b0b03224b1a551d33710661f2c0918aa2a66f1ffc5155335a4d62c727fac5e91fe94cce03e8028a663429c2465259894a2a8e246837d15451d5e0ca92590ead1e1e31586230f0e20b2997c2fb24e94cb62a28830a6570fbc09384909063199441847978b8a1e5a56ed10315b949f62a2854f168a2cfc2ed927ca65318d431784c916214c8e9918960a64f298c06d8a22a64b087405b8218a647036c51e53219482036c54151218cc2479489091b0a63f440c4b0531d9ff243dc4e0531b82460de4250531984ce0f5c2fb53178ba21b2a2adc1e304ca156a98ac0f10e654c3e2a189708947131c25151bf86d641fe0eb857c9623178c8df4a7f8c3229f62cd83c094f7030c0544a798cc2445a537c5470a862cba533d1e507a63d8a52fc5e70781295e1b4834c949b19dc3574961949a25849358a7c949b41fc53c8a5714be4c3c53385b9149a0f4c53e879514de1ba436f8a7b162229fa979c289255d41fe3768a7c94af29f49798a7f262a29ec330930f14ce29341be84a70dda29e42e8907f20fa0fe452b53158dd229f23eec7dd0fb61f2c79c904f0c461b22779c6ad1de54c4e06e9311810604d2987c6ef14f9499626b833524c94c3632e851aa0ff16dc32d83d3094e1b1441b88390f561c1c1cd84d7064a115c83f52ff82f20a6a97ec11d00e60da41b983c2a5ef0d0c1e152f38dbe29f2976c3f908de113a972c4bb02894b5e07d80f70cee4602969c36f006e0104062878ea58f05fc74552c585320bca838c6b310120fbc8384fdd83fa3f7295ac0d70e214ab61be87fca55716f4956509d897e42728c8c5c1232147be33492aaa1ff16f487f4fab82e647ba2bac4b502660bc431b8fab0ae949f62a085450a6e2cfa93bc27925f949ce034857c9caf0df425383a08b2315142c88e568ed716f487f817f0ed549ae25d92678b963cda918c1090e21473e2ce8260a33b19e493350d1824604fa854c2f5136d40c626390a89fff05d40d94fe1868e473a2e3c5c724bd3f162af851c9f57166c3604ad1830e456a4b8c5cf0be5250e17e927490231ae433d864b08aa3bc408c92768fd30a54818474d8cfa4bca2c8d18f25fd160e13e86a4890f0c6c199445d95aa1f2c4a143d58cba476a06dc0db1ff10c9e2ee83c481b720cc56a82d901b50b1e313904e81b70c9c40880db058e26344198ad50f964b1c4ba42c78cce0b1c0f392d2873f0f4c2db85f6858f204419382c70cce121c4a342c79ff220cc56a82950cce20d480a8fab073e0b1c3f3832701b620441ea81e70c9e199c1628fff056e1a2c72b8541032a11644d4902713010b1e1938811058e0b644d7439f873e0c9c408858308ba0f522c1c66701b620dc3fb832710224b4c2c1858b03ce26bc8ce89748b1f17442f9439f8a820c9c4088667073e163c25282830bbe20cc56a829507f6117417092c50246166c2d786192462051418483a904b9117635d845c8b1f0e7c14185df0a8220e4383883315aa0c9c06d82950b1e0b8409184b307f612842cd8619079a48c493584da8b1f1aec193881108bb07840f389a109f617047f044278b6e25d21cfc81101b60c9c11c839f07ab199c969439f906e) (ReplayFast.packedGroup 6 0x42a45a0833d185202f40038b4309f613fc910920d06660d944f985130276488a19ec00717162d0437d88f909aa0cf405d830d17e50cf637d88f909aa001c5c590a916822d0c19f89f3022228fc016870b00aa1c5c3d287c7135a144c23292230d020cf409d8b5c867b308c7498f55001e2e7c19e9177166928fe37d88f917162d0490648f9a1522e2c5a08b43067e28fc00386fb097212ec47c89f314d528fe5c58b410df602f405d8a3f24222fcc5d3d21b04f244d25aac73f02c21bea585c02d00562d2a4f9cb2916e926b621286fb02222e2c5a08c23007e10a45cf811722162eb42898b8c867f40ac5c5400797162d045a186fb09f613fc585833f000e26b46188c2d16c647f405e8b93066600b41b28c27007e3e1c38589f30e2e302c9238bb2935b2e2c19f80070df62c2c5a08b4309f613fc4d68c0318022d545c384d5017a00b4199836517fe00fc7c3870b08521c5c5cc924718162eaa4d6d0a917160cfc003863b0c661abc37d8b0b16822d0c25c89ad174e30a45c78b5f017a04ec38880d9175d2e9e342811b09aa48341518c0c935b2e2c27d84ff0c6642a41998365168218ec35786fb007e309461184d51359144e06c8710867f16a427d859709fa14040da833f0392070c0de8bd317c6487c0c6433f836a13f42808c07037606bc5f44007867e1bec05a8b8b16822d0c00380031725001e5c58b41000e0cfc37d80b500562c2c5a1902b0a262ffa003c33f0c7618cc35790a9000e26b45c74007867e1bec31d86330d5e2c2c5c590a916822d0c8158007135b1a1425c811a800f001c612433f8df62c2c5c58b41168613f461591fd241a26b460181c9000e309441084471eaa2e82003c1c90df602d401584fb0a0200fc8ae870b0e321c5c74982a7000e2f7419f8090935b1bec5c58b4123fa483461580b500562c2c5a1803709aa30040e48ba71752308c01f870b0e2e167c2d38095173e010c4d683c497531bec5c584fd1042111c7aa8b9e974f1bec5c58b41185602d40479223174e308c1dd9006974f03647bd472f82c21cbc1364b75807e00f45f24b0b8222043c6014a3f817a2dd24f9cc31174e309a3fcc07b0106051a37dc7f9171613ec28086fb00e20c3c0c78b888ff32e2c8188b6909f613fc8d08b41179a2f1c1b08b81178a2d3c05c8a3f0ff2042c0868bbd25a62f223fcc9f3176a1fe45db803d179a070c017870b0e2e2c2c8a28ba8961703147c78bc0947f2f1c5e28b4f01722e045e6836113e62ed40e1802f008200dc2cf85a90b2e28fc30c8b0b0462214461089ad20522e5a610c851169e2e045d492150e320504387841118412f165c084fb09fe2f1408690bb17912f165e389f3178a02fc5dd830d23d92f165e689f3176a070c5e38361178a010427f8501006e01ec01480d50e222e025e2c4fb09fe00fc5e249f393e62f349048bbd168218ec319841117921abc34291390b3e165c51f8619055942ee1b78332a1531914319841ca14710444f950558372084c11f91ac978b42ec5e25031971613ec27f91fb1716027c2cf85a7078a40ae27d84ff2175045608a8f3ca053040495a4f598b3e169c1e2461589f613f430a8f58a02313ec27f91a093e7191427d84ff0c6627cc1995007968200dc2cf85a70c8a191c27e8047104241541e3844701cd401608a910a9817010c06e8c0a9ff3169c2cf83c6959b0da45664bfd9536049c5294b8b97fa2e2a3bdc04121c91d2630b80d0833b041415a819d059e1d243bd4c158c2215ca605c50109fe00cc99947f9839a092c3fc407780ee02dc0484bfd982a2ff41518c0a9feb20743434c15860a30527ecc5bb0fd53e3e126906e9f1304f42104f3f86d60f020cec1bb056a0672744c0af01762dba60ec5450a860ab25eccbd9029605345b24be789fa14040e681ae97b32e5c0a88b68978704ec2104b95a1522a2a5b3c66f0bae44f259acb3518452d0e5a1836306c230a25a1d12718612d0627d84ff23f52cd6616852517cd2ca627e850123a92ade55b8bcc945728ac5964b1f8b3e169c8034b1d83b623d258bcbbb041e2efa589cb5718160e4c6064b0b969e2eec1088bb495f708cc0c64ae9972a2d9c0a78ba895b307040e28bd0959b13f427f843d06992ade5e18bb49503129c5824a6b8222406251fcbcd20522eea515c17f136127ce1b7841c93cb2f646138505183926b606e922492470a4415b492186e64012479c5c90ac21cb2478c38311e1207e331881e9077178433c92328ac7158c91c47bf8c7e4522399d1550b9215845f8872c8e43093c042452b8d922c8c416437f86fe12421bdc04706f50ace06192eb06250ab61598a81055a2bec49189210fbe423a19dc4b31ea50ace5a082b310662b541568afb09620fec8d7859b0b9612844d6812303ce0b8414a8a3e85670cec1598b4286770cec091872086770ab457d84c70675131614a931486771c8426289f30bce0cec51f82ad15f60e0c0f58c6d0f061d6c3fa8733166a438c295473388024b0a295c5d70336091c295809f25110cee56c87210e660cec51f473395b213144f9872103d60c1c51f8fc1052a428c07888f30e6608fc6d647218e421efa262c2ad15f6131426387bf855a1efc57d4721855a131c57d44c58bd20ab457d84c7147e0bf42628ad9067703c44f242ad968212ec5a082ad24d626b2156c7211686)) (q (ReplayFast.packedGroup 6 0x14964438315862a121c3e4884325ea0df433085030d9220dc41990210f96202429290ff0a82151442884872206226c06d88808a4b1b0c03180650afa227c468879f0a49221e24387c910864bd4443877f124d221e44381fd094e121c1be87c91086193c3308061006e019441a88330fce1f2c827848d07da048c1798637083e115c24086870a8215148818850910f0c5424387c91086193c3308061006e0194363885120be18dc324841f08ae120488185410d0e208c81090fe90a31bb448d4315890e1f2442192f5062a39443bf885a862b213c18a892690871dfc49847e58c463e823e4c4870d861f241f087b50df11f26486877f8cb61dfa292d103105d121e24385251272210c1f0806300ca1f242be892d0fca24e4030803500c6225c16a82c51cf2212e6a682a91dc5210e243893c8fcb018402f8035006e018c03285410a9e1c7448947c9890e1f2432d893c8f93121c49e86eb0a4a1dfe030803700ca1f241fc877e8f9300dc3c747b5806a00dc32e85c10a411e4e1fd80370cb61e4a3d1c4b300c200dc03290fd0835196627b90128a4b149432c479187de1e447e946598cb2121c01b922b11b223fc00a806101f2017c03284cb112e03c4379892d11920fac1e98dd88f37084c735477b80c200dc032862f0ef51e4e25884208f1f12ec210477f890212ec20d477b8c7a19ec240841e890f121c01b841b00c2019437186e70ef5121e0198015002600dc25984b9090e04fc09a82ff20be18dc324841f00c20194371877b92861202243c4bb0966129409c84871f92229c42d88e31186049c0f3837d091a1f4c7fb82f50fca22423a7c1511b191d2e70682a91c591cae32484208e1318bc31e84208df7192420f4659806e195c3e4448b9bd232f46c142db824e0b6c245460f8caa2802304c10f1a91181e44e83e1114d171e44383e1112114d644882c51261149625c90368a2f13dc384874f2091121e13c919888cb00dc235841a87c319642e3431583e6172c90b4251808a01042d785a304c108c606292a6844f08c46ea82270b820f841288dd9007a367c37d8231044e17043da8d970a4a313c1c98843116608442828dad0c12377a128c03d1b3e1bec11882270b821ed46cb8525189e37541b3860f0c0e121c6d68ddf1ba60844282884a844f00e46518dd504a20c546ef82270a2d0c5623286fb0a4a313c18a82310072328c01e8d9f03a214342878dd31b2e0e4c42182111b5a0314147451788ca1bec2928c4f0462214445b83931ba6145c6cb82151b85119637d8525189e00f46cf8dd50f6a14d46cb8ddf044e241445b850508ca121c6e946fb8a4a313c118803d1b3e37542e285c90a6a377c37d836708ca376411388b68df708c42e48039194637542438dd304a2375401e8d9f046217142e485351bbe14946278227072622da29ac1d106d614cc2bb45258072328c18a921a88cb0d9c1b28dd90726374a1f0cdd3077b0d942434315807a367c01c8ca304aa373a128c3ad1bb108c601c8ca304a2029401c8ca304a2031c6ec80c1189e03146d68069007a367c6ea81ab03622fc40ba85350a66365c1188ddf0c320844113885084a300e46518dd5174a2e8c12883bd0109089e11385f11b59094601c8ca3007a367c6ea8ba51746094491b42278bda00f46cf80391946092c0e680c5051e089c1868db6844f00e46518dd5174a2e8c1139237043e0c52113c227062b370c1508d9684db08fc136430b854e3562026c04d000e0c943228633178601340d086450c8e13ec28080e706160c545c08b6901622eec6dd8bb505522efa194c007064a19143198420862b19140268007064a18cc7c4430b8066140427f877a809b001c19286450c66107c026830b017206845e380b706222fca185c30b009a02dc056846516dd0c2e055861722a101363228007064a18cc0268b5b16c230bc20f404d809a2d7405f8b5303422d3c185824da2722e22026cb61009a0ec45a4404d9696001c18a8b4d009a02cc0588b5d16a618545b1824d0a0a44e45a8424d800e0ca43cd872b012906860d080b5015e2d2490883b116c1068605e81a10a021bec27d8dbb17b630341548b8c8343001c057824d11f22dcc18a86fb0c2a2df428084fb1b762dac2828033009a02ac0d0804306720dcc08c8073065207343c98b6d0efe3ae219cc007064a1914319841e834302bc5b980070df618545be85050c76191427d8b6503420dcc1f08b7708a210a40af8ac8834302bc5b28007062a1bec30a8b7d0a0a01340d08b7708520ce20d0c0af16ca001c28286fb009602ac27d84fd17ce2db475c85250f4624043a5878f03422dc247cc0af049a0eac5bc47a58cda0a543c2424d80f60ec437d80ab049918561ba8614849b02a41268c168df702ec74480bd17e611961d88bf6801f06d40e381c3001d0cfe27d84fd18290cf605d8160800f2e2c851800680ab025438b9260800f2e2c8088006801f16a427d85970a022bec5e84007801e001c9048b29179d003e19e833f184a003c37d8b8b168230a405e8c3124422e3c016915d16a9003e19e8b8b16822d0c37d84fd185611945af800f1042111c5d08f552419003e003846516160cf45af8b8b16822d0c4f98c250df62e2c5a08c29017a13ec27f833300de488490680551eaa144c3d287111742488c007910b084a49c2232c6fb1716) (ReplayFast.packedGroup 6 0x4e01a8033127a01840098263006a0c543bf887680c30c2c01a8926802b1b8c1564013806a004c3718534802700d41858927006a018400a80130992235407c86d91122017e0788da3061a36ca009c03500260c5402f80a910ee174c2f38061002a0f8417d889101ee229c256891b0cf20f241828798895b19bc89e43e18dc61b74373877a86171b9401a8033127900d636f8034853f07ac3f440658ca6418a031c66520e100d61f0803312221ba449c864f0dda24b42a785b5062a21f42e9806300ca15f401a88612332098c18685f5100e1f5c28480378616212a01ac31500be00d4031820704ca05fc1478e6c806700dc93580370066145c14f84ad096e00dc01982650dd20ab225bc033006e12dc28bc6e910a912de2568037006612dc02f831500c60a3c01a817f0f6912de1f086e9121100ce01b83e1095a0a7c18a806100be00cc01a80630d0212dc16a8517051e1464481884904ca0b147568e65042a31aa28cc4ad0c9e1464829806300c21a0416a8033006a213c0bf82c51cde084c630451980be12b418a8063051e0a7c7db88350fce018434082d50cc2444c42782c50f25145e25b80db006e172c8cc921704c607dc28b91130c0d12de01b84b70a32172c44145198a3200dc03184ad00ca0f84340857d0cc20a7c2ec831500be0a3c28e85c7006a193c2da854f1cda42f41508ec48a3b12b44464519895a22341319199053e099441f44b780c612b4032803707c21a042be8661053e00d428b84b704c609948cc87a31082193c2a787c9222e0a841518d368a2f198401b84ad053e227c3e482f524d6213a25bc03724d612dc88987a2896f444c9648606806f1bac2568927062a017c03184b7126200dc14785b324fe200a01bc4b712621bac2568927053e176401a80370a32479448688370b921fdc28e85410bea16dc46144b780be12b418a8063096e0a3c37585168f6b34a473382a31cca0c1473446eb895a249c14f82630efd146632890531121145e2568927053e176437a851911f6243437585b51006145a25bc4ad124e0a7c25b877f84ca1ed225bc29f096e24c433085b31102200a2d9c80d095a249c14f85d90bea16cc3bf480d895a249c2dc87b5a332216a2d9c65d0b6512de37a84b711f516ce01a803724be147c2d991308dd70a7c79c90f6896f12b4493829f0bb200dc915865711aa4af441b87f7096e24342da85178bee0f4c46144b7806a00dc38e925f0a8216cc30744ad8de61bb425b84ad02fe1ed448644ad8dda12b4030803500c60b5429a8e6e895b1bb425684b7041e084c37986ea895b1bb4256829f096e00cc17a88a70a2e05ac47d90f710661f2c4618751110e238a3a8c4a7209e188c7a34517853e12dc25682f5114e17640198149027e1294091813311c61b2c41987cb091a0df446144ad853e12dc0f185ed0dda145c256890d10fe1d4448d47c9852644ea3a8c9310cc217644488535052244da28bc6ed053e12dc0f185d90d6216f40bf90490a2e1d443eb8f4d006600d4631838d11851e4e32780350f9239942828688896f1bb40198035101a216a14fc315053e21c43768876853f0c5443b83e110da0a7c0bf883c853f22142f6831510ee017c0198035006e01944448863053e31046978393072e34c469984eb07d50a7e18a88630f26219c1f0886d0ca613dc01b82a3053e4594439922b096e2194838886891130c544448876907b49ac41e4889862a00cc01a803718c639f4431839709763a02185c2a10615221e2598133028d221618a80370cc219ac439922b10c9158e2ed8562910707dc90b48819e724a0243fc5c1006a00dc7e2485185221962421c8370fee163a3d1c85b07c22122307c5d10be9146601a80370c1d12de25b9036895b00dc4868519124d121e01d9028862b1e8c18a8487006e48ac32b9037095a129425b88e311aa230c1be907d0ba21bc449347a3862a121c01b922b0cae1e8c44088851086106c210845707da0fec441887f111a214495e487f890e220433583150bbe21fc2b188890d8e2146428883290ff220419a842b0f6e214643f87cb209d210e3d184bb11211e8e01b83152456121c42888cb0f46129447d8793115a236c1be907d0ba21bb447647a390a21e8c41988428f471f2c01b83150cae10841fd88db07da00cc456837d0f45214618a884310661ba418a8657006e409401b8315245623543e5880911852116148880e90871ffc24347c9806600d401b8e7318ee084475746eb80c200cc01a806305aa14d4630446584ba3e3412b431588ca19443758465062a121c3e4853514f21bdc49347c9806e00d42a0871d062a1bac23286f70eff24342a78926895b00dc1fd84ad08411bae377831488cb0c5425c831508ca234c3bf8487006600dc498865b0dd61e4c21082ad11be0fb42e8837d1fda20cc3e587a3a1f612423bfc8bb0efe22c41f088c28eff0c5424386610efe115c3d1881b236222d437588c28f47121c3cfcf390d911dfe01b841b096e230a18ac3150efe230a18ac77f062a1e8c4714525a1fe463c1ec431580c201943e48843062a149424084570b76193c24386610a06018c3cf86871046206c8108f390a12214447491030afa39440bf884490a31b1c243479f8a82151488188e88a4b121c01b841b094a0df433088fb0cb6107c1f690a709110c5629282f90629))) (q (q (ReplayFast.packedGroup 6 0x1bb421586df15fe2c0c2a790ff2042208c8638a24814345fc0c8917f1f9216f40bf865309ee1bb421586df0fae2c0c156893713f2291c89681e30ba609943f08291167a4a5457083ef0ce203c442287150eb21dbc3db90210ea622cc4008243057210c4284821b07ce06f405082c322ba1c623ebcf5d1f9205fc37687d712a60b1418283091c1a051490d8cc48faf3f242de86df0a9e43fc3eb9021100e208c1ec88b5138915d67d681aa885746bc2ce8574881f01bc85742ab881e12ec215884b09722c842598b051582202445d8a8b0fa63fdc1fc84a5055523562db83d312e10aae5248b0507da132c8a19201024e03c486182ab1a1d22ee425840f07f2192425c84bb0966250452488810996450c7a580f11a1e370c18282a31b6d212e20784bb07f22b8a215c40f07f212ec5718671081e12ec524427b814a09ec978440f897610ac4258abd0de60fb425984bb07f218d4324863d081610ac4258a9b094a2a4c3358abd081e2ae42e88fa1257e20dc41987f514262b540918a930cd6411c45d86af060a0bb44228a53155e0b647af85c912e922ee5098123152619ac82388bb13b23f245fe48bb8a8240e455a8561108a2aba425c4b3097612e431a83ed0c7a0fe4205842b1096235445d8ac716022bf433585b707a63e8441b88350fee40542c785410d5e0afc51180f12211235625984bb09720fb41fc842b109623643e8904f11a923661fc84bb107242b43798ade91ab1bcc580484b894a046c5678aeb154a0df483e85d10de62c62405c55f256110ae25984bb09720fb41fc88d50cc2103c31e84a5222220d441988390f721f9c3e5870711b2116426c842d0856212c0a5880a9097116431a8a9b14ce2bf432888310a8215149588af28857198446c845909b210ac19a884b15362be453385e30a6e2bf42a0855f0d0e193c579484b9096202a46ccaeb1fd22a9246acac715262b3c45dd04f0fa222ea469c123091917f62ea85d113dd0cae006832b0bfa14fa468c2f122fe191c14c88968b1316242c292ba8e5b172439648cb82763d4a464c1fd05f20972461c8390d9220e498b88c30cda254a461c6f30dda20e4888910f148922ee25d8839222222ec3ff8a44917720e498b88c3221e232445d8a40919320e485648c390721ffc41c86c7147922ee7f78a1a916f01fc04e48b584ca455a459c6b32559227e2dc889e914f00ac01888a691630a6443648af81e242547b54723a5f21c8a456c29121b1229e1e9839c914312cc443489f805600bc96e489d804e0cca009c01312410dee009837a9137004c97e48998026266a44bc01321d92246009927a911b004c968434980260d22444c0132299221e009908e910b004c8f3488380264702440c013213d124e009849290ff004c7c9487d8026449243bc01320ad0a06009828090e7004c828428780260a1a204c013081121c6009900090df004c7d4486d80263ec2435c0131f7521a60098fa490cf004c7bb486580263dca014c013005101ce009807281270f64049881a90c71ae494f486184be4542422c4f70ca621120d6c5e90bc206b2159c0c5056506760dd819c8f0b19ac3c247bf8c921efa423c5ad108d0f2601f83c8895b129c256485b8d7a3f723c3c5d90f0d022e327808a811b0e140464231849608c21bfc3f506fd100e20192cc90ab131c478448585fa1212005c2fd0015089e01d8226909f0a24895484b8cd64222423c59d20ed20f6328901a8cdf19bc7f847a38cfa2c423b5c6530ed51b3632791aa812719448d1408b8cc2447a01ac5a70115002e0f98ff2800b0e4c00287190126000400580348c4b010402387c9107a0f0c31284cb07061c8c936812302661b3479b88aa8d9b3cdc43d80df112918967a98041008e1f243128f3711cd1896366883d0082011c3e4884f0c4a1f4441c86c70ffe43dc3d185eb0bc621ba3d1c8471115189641e86cd0c4a010402387c90f4612341be884a8f471af402080470f92015c02181230f4633047e4907706120bba3d1c0410086052c0a68ca08c4b010402387c9109e21541be86250fba1e8c1e988ab0dda2282312c1270c4a3f9a42ac8990e17049c941862521ae1c2a427c4a710973cdc46346cd907a22bc36688ef0dda23f2366c041008e1b342f5872304a216bc183904c908f19f491946cd80263d4c46e8019002e006c43586cd11d6178c96546cd8b6e17441be86b109f21b3441b87fd11fa078c93388469093479481d8dbe90830fe423785b2907f010402387c9084520f602080470f923cdc4a0480d808e010c33b846f0fd30fe422847c98b2a166c1e2426d8372418413647b58c5e18d422847a38082010c6eb8cf5029e136a3c9c111021e1a2a3bfc4cf1ca91dee06e91b920dd0efe1df92ee8e9310e48604449822e03dc07d844923011c2e311862b21f21b2203bc21300ed12f60098f6c87930d5c1e4419f807a12f40cf470386b200c405e810f0e151bae01580ad0e05181e03580690af5171e349869f01c916ce32b841c8a6b0dcc3a4451d86b20d8479045198cca11648d845178fce405433382c507b20adc2a092d4896f08fc75144ad87a620247e187db25f50f8613c90eb04ae2fb438d406585220b1403243c9805e4452046c1ff014e023218ac1fd04b10c2e1828a1e80c3004c021901e806b00c41c9835920f500ce2ca85a50469) (ReplayFast.packedGroup 6 0x2f6e68b85f11a4d2f3e1e68a990be22dba5e0c2a31c4123fe47f81348e3f00bc282835d23f11bae38f86ea962339342438d868a2700fc01e8d9c87b70d6408780bd07b62d7c5888d070a2635aa5afc03d0072325a588c2a717810f6e05e848716bd00160028049979238dc0e18e0c800b0f34726800500920f6c5e74005879a393454c8b7902022c4424380051b092f3e6298e13017200121edc0b907b60f5c62f8c590a0a2a7a5e4c1c1039238525e2d13903a64a8c9454baf975e36441548db08e971d2c15182a71c1d2f0e5e18d4d038634aa5e1c1c1039234da5e0c2a11a151fbe3f78d19054234525dbc1c1039236640a78cc8976739e41518e84975f0a8c1538d92971706d45c58a24975b2b7490d4bab9bea05446d14ba989aa3b625d2c371077a437a5bec1fb03e6062a5afcb7d16bd182649c8608837b345c70b8e2b037a2dba5d1c3770d4e2d6c37c4ba1a4ea12022fdc5fb023528be00f8023026904060858109020235fa381c14f0e0636ca512ca2f14492e7e92981348aa715642a9854b16492e3e0dd8e1697170114039471f8e3e36f25becb7d029a052c6444b7d9a0a05446464b799a42393468c8d05187e349c68f810516f113c60b384f096f307240024b7796ee02d405e8c7096ef315405c8e2482d305a465b80ad18a92dce5b98b77017202cc61a4b7798b602b465f4b73816a02f40578c3a96e31d3c5af4b6f9c4a38ac6be8361090d2db667b84d319f92dae0a78cd696d3043c0818d0896cb0104060807292371d3c48d4b079a7e333c66945fb8a8e2c1a1e4cc95194a0f2464f4169816a02bc61b416582ca05a403945f986ee12022bfc5fb0afe17e20a0c83b0bc200a403f86ad0281034e05280d296c714342e64b5f991634440a78d0296bb02c465f4b5b8af620ec0394b55a4960f0a5a6c5cd116d2d2e93a90c0969300e464f48df8422237a5a1c0b1016e30d2190c32108412d06240830524e92cf626484809673053c6ef4b35829e343a594cc8f029e34324c3c14f1ba1122e245898689e30dcc27883ea9623311c62c835d090d257e063895e961702c43884afb8bda454210bc21701f10006805800101212b868fa91f706e6107a56ec31305fa1be254ccd27090e363a535cb9114d60c1460c4a6b980a0a8c608443d86d210f4533c1190901291e2d585a1078d290e35c86bb09952906112918c947f28fc52081c703723a6a520ca3f1d2206f475a4a3f837607240e28e96945f06f40e48e18944b38740dd8e36942b0a8c1548e708e0700e46268dc71ba2372403a81c924f2402c38149f98c5e18f420f49f3849627be0e681aa93db31141518c7c938b3acc77a85f11df522be33588ae935b11647e949a385321efa446c88d1531268633e8450933f43c48f1499d858a066c46c499b85920ae4083868a91630be484b885b216e22c24c8ccbb1bce05446c049879aea37a40a78cae8917122c0a6814b19391d3e4bc874f0296328a4bccded0e9e330a4b8c10b0e2125be1ac800492bf0db41f54959864600a23d2c1270f4925460f9880589f617242d847f38fe63eda163c6b307a60df42fb88050f960b1c3fd40138082004a49ec36d01a124e608681110226346249bc5a10b560f12498c01d01510226041808904b924b68c091c2924f17948aa474f829a1d3a490c06d259d246e6548de3029e35ba47fc01f11fd244e0bb81ae9223253c0788978921b31f41c98ef492133a1c64282111d8d24160bb853e920737fc700839318a10a7e132829e88d30d7c23449018dc6132a28ac515234923fe00e829a91f70cd484548f9808a074403948f19ec64c5a477c173032123b60f3929291d732043cdc79b041e085463a479b8f36319a474c67120e1238e10a88df8a0a1f5a147c06b00e20a3a46ec67725d9236e8e9819304fe096246cc66d056d036606c80d71ae9234e0128027053522ee6bc814f1965094e12983a90b6121362ee91d69097230c3e8904e904b12d43f5480789661fae1c1926c8fc739ec76e82a71a9d1f5e3f189a3109a25444d086ef0dda1ba44c8899d133e174406d895f111a261c8f187d7106e20cc3d587cb12de0df42db83d3209e299c1cd83ed08ae0c9425d865b08311f8e36f89a08faf129c4b74759852a4324093845d0edd1afe0ca8fae8a4b1674211448f868e0f12050c97d01410f9e7838d6305523a3a10dc2c50cce1a2a050c6e924d612ec36f80a113461b7c4da89770ca61b7c37689b10a9e16d4215898f06fa1bbc32d8999095a129c1e989830fd625641fc8325218e106441284572059028636f80a116621bbc36f8ab10436048c2158af506fa19443768b2d0b722c3c25383d307ce27b484b8a370c6e19241628667094e0df424687cf0f9a1eac3f3839b260a1a2a1f3c5b90d66078c2e982650bee20143e5848f0ff5086e37686df165a10ac57a8fc91eba27b451b8265058a1bbc1828307161e129c75840a181420f9c79b86df04361bbc08d86ed055a1acc35f8abf148e0df425383d3052214947a6832511a61f347e187db09ae115c20c83ed07f219643388ae08a4b129c1be87e31f86234a1f3c0a10246086c1f386ed0dbe1d642928a428eb31bb436f86ef0ca613dc2a08c1d1672290c148866716362aec8388adc87cf153c87f902110461f8c7e186df0dde431c5178a1504870df4253848c8437)) (q (ReplayFast.packedGroup 6 0x4fa28dc6df0da61b5c18e80030d7217b418382fb045a146a367c007045a2d4c5f78bf911c62f4228dc149027e12cc20985cd17123bca18ec6e70bda1b8c48d851b08220c7228dc7630cba1c742908ebb0b2a42aa18ec5ed0dc6246c3b1865d063a146c38e842107f23aea28dc5ed0ec6197427d86b922a649d4367886110423aec53e851a863b1d8c32e84fb0c7e192493a831d1d76146a48dc0030da61ae417d879d8cba13ec0a491670cba13ec0a4813f0966039447f472b800614762088148863f075416a422986d240ba004c5fb0a922ca40ae87108007002400186e70dc6088626481db823e1204057c07105a9002600186d9063e04ec189879d001102ae1a9851c80131cac036806f00061b643688009063e04ec206831306521b5437386e30d7217b448d8225044208a413c8a1f0a6a16c424c83b5015606c4842865d03b502ae09d85ed0a7e20ac38e80ab015e15244c38b5f06a633ca48dc313027622222a4c5510aae1524592472b80061b6418f831302761cac3cecb6324351cae2f686e30dce000c36c891b063e0c4c06580090276103419486d50dbe1ae45b4872b044a08841148285143e16c41bd8ba3093246743ce8b6b069e02ac057c71d015e241443192a901aa2ca439787110e2e154c39e898702c233e42698cfe96d7495c954472b8bda1caa5b4c0030db20c7c189813b16c709e44444b5f930e33e25a0d21b09150c7e00186d9063e0c4a570cee51b920ad4750472b89922c1a18fcba700061b6424541db81960c7c00f80990e8a0a3c49081db0a3d0c7e8c68a411401000e004831f02761c2400183052161000e004831f02761c2400190b0881b18dc39540038bda000c0669150800717b437386df0dc60c1c5d680030457395467b814f1bb1000e18f813b00120bec56e84210cba17b437386df0dc60c1c5d686d70e123f6c66783c70786166c1b4822b120a20143cc85f1038a000c2be91bf00d2456c439422b8cba17b4206822b0afa4ca48b440039672324c5b6800295bb0ffc1fd92a8863f1b9c371831f060a1fba48dc37317411fbe08f82d500e22e821edc5ed0ae62f242a98e36863f1b9c36f80090dc61ae42f681430826102c57083db063e0c4c56e8bad0dae1b4c17d83c70b4e456c3258bf124aa03544bc84150446241443187990e9e246c5b887ef038a0d64388460781ce21a218fc3db0bda050c20986e708162b8418382790ec6486c2f383c7078649d418f8a5687b717b40a184130dce102c57080090dc61ae489a8b4106261b5c36983c70b36169c45b864b00d2097c848874d0456181c4898a3f0f321d3c11183db0fdd2d7627f9032968344d48c6808121492c1e1478921090108ae2f681ad045610342bd8b070ae508ae1bb8373035a1032111ce09029637620c1c22b0446060c43685b0960f19748e6400382c21cf438b809500052a668e983d51f091cbe04a8bae881b1cbc206486380762d7a3f7ccb1029e35da3a5c17700511cbe7268f81179e2c4238cc0bd06c24062289cb39192633241548ce0893700c405e8bdc88ab00ec289441581762c1a057c0bd015e057c2fd8cf8881b2f6c69041ad835a2c1a055c74b0fdd002637380aa80070a8c0048002837b052c702414181761cba055c41506de103420886e3015606f45d08411081a0dbc20a80ab0bda1b8c0de809b064a001c35c811f0626050438c41bd82860c9400383070dae126c22a8ad1249d02ae05586e3226a06f412f927500d20c940038415081a1b8c12f886321221b641828a99175e2cd46444a998f32053c66f8a2585463242482c10916d120165b58dac837b104443940ab8dce02ac1318325000e105420684110dc617b436f81bd001a201404d915b02861c6c24d8313023e07745d1449b8d721b6417d86d3063a126c77948058d720c9400385ed0dbe06f45b186e3081a179c45b825f25d6181c055826306262b7436c87a2837b02ac131836f037a071c0df8f7d1f02385408f91d30136219a0dec0ab04c60c94003841506de103420886e3037a026c0a1917d08aa0c4c08f8ba088ab1ae417d86d3261506f62f691f70156104489a8873064a001c20a840d08221b8c034825f037a19ec4318435077a0c74848851a863b1ae42ca859b0dba126c17d814301ca4aa20dec25f0cf606b422a86d91c8617c454c41ad817e2d72055c6e30bda02ac373836f23ee06b40de800d1c1607048b88e1e837b012c0da81bd1f022014022811f013601ca0d6c1b5064a001c1b784110d72032c1868141171645f40a18889144a016403e8279044208a40d691bd0b620c740144805809638ac0de91d31ef102ae37380aa83b7076c5ad40ab81561b8c2f691f7120a345c5b7800d100924162f68325000e10541b784110dc61ae4065814117d902ae3718b410bda003405581411a2e201670582a91c4105061928007082a0dbc20684110d7220ac18381db0cf217847b8814310e61d8c2be80e5044208a4197880502820ed44824b418dce0dbc3718bc117e6387c08f8b4097832fcc5e08d1697e70dbc0558325000e105420886b917db21cc38cc225044208a428d924f0bce16c2387c1c7037e07145f28e788dd700e403a802b0e1e1bac38c826501212f8e5f28be295332a641a98e5297d31ab40144be78a02192a5f2c1b523ba28fa5f1c1c1039239b25eec3592031) (ReplayFast.packedGroup 6 0x1a9c88044f389e61d8a500cfa11f46183a1cbc10f020636da1c8c391072a0e5c77549a7934e02f405d8ed4934f38a405f8e5487ab06241ea49599a8635a42f88d6292373b0c78885f11e0d244e4df9134920b04cc26548ff8cd61b147d9842e82f3495414d8179045d226e34e86f88e5b0624396474b808e49241a3874a900b46242fb4763983e2ab228fd1db0a3e027400f83da8e071d8c72f425384a602121c9cf010726320a20ac8051c5105a620a8168863b0c74714420d8e06083221ec3d5030e10f2430c65d0b923bca415c4a713c51c0e3818d3d054234a2408cbd915d1105605d8b42835b10540d647f99c0233940a88dc88fdf23f446384a711cd1f86253898c8f3b486c0a34791a2b60f123c7d1df053605e412d42db87de0b6a25bc4b71d951d8e59c8d008e5707ec442470f80fa0272303c6470c8a181a381c20d05520a8c73240d78076035a18ecdad029637da0e1c31d0e1e39940e18eb48daf047c16a45f980e245a2299cf83177a25c45c044b7896e33a2298cc2f1eb107360e68912846b165c2d482348a43165c2d482328a3b166c862451b8b2a4aca21ec86b0879143e328880f1fe913ce2a78547155104064828100800b05c40c8400380060c3c0028003061249d221ec65d154600a2213d257173d0f5632e9178800b1b8c00240938bd2096a01bc86d078900160028003023a13cc36f83090622457c843836f00e2024c21385e707aa00dc38e91d316fa096201bc193006d0f561b7807104be02a400f818b0e3a00de01a80371d190016001811d09e60c241888093084e143c36f915f210e0dbc1b4834f00e237142f383c50f9216bc82c825d032606c40028a3f006a147405f85208127000c08e84f3084e024c06183110dc6457c038836f210e0f5409e822d15320f6c242922c87ab030c1ea926b0ff202a42428a99006a00dc5d98d3681271b8c001811d09e6109c049841107aa104c205813d0d72097c8af831100ba01c411682490da2226a049c6e30b02179c9358003023a13cc213845704be457c6e283110612002c02e807106d20dbc843884711360f1420683d51e96456c0bd8093006a10f2049d04b0126187431186270c5614c428d83d313b22ad43f08aae8a372bac3c88ace8127412c01a90430a62024c28d453194260f4c29845219cda3b141508eb48a3b00dc69b84871b31146e08d83d31579143e001830924ea446221ecd651dee0a8c784431f805221ac1914003863e1d2400144278d4e17e21edd28d25150c7e00186e30dce10f418f86d70bda0f6c209840b2182204423685a7230e297a1edd22f02850c7e5a58002800b0c7c0028d51054e39fa1e4c28706250c7e00282a3054234c210fc5b9084d00d6537916d164d001673a8d4705523b7a001c6e3000a000c08f831e800717b435c86e30006001401a86d90da2147453e8413081604fc189913903a62f1432580e5228e0ddc287857b02e6424441d821f10fd00d601a87630e56001400186e30792246a142c28506250f260a48313082617b41e481d32516052400f8023216e12cc09a43c986ee3f5201ac6e70069093e01680310056310a01ac6d30dae1cac00280030dc61ae42f68a7d0966104c20582fb05fa04fc3ce8035049e0f241bb907e87931ae4124806920de0f1a127c37322a2461c03491bf04934a2c8a38be68453196c3c7422186e62cf2019c1cf1225001637180050066138411040ab849202aa002c0330dc617b43f780048013053c672400580661b5436886d909c2000c37185ed0292104c2088313000a0ddc415851b140214842ce8009086a14cc8f48b068013052420884130a42166c50085ed0a7e08c41e24005827e0524209840b08220c4c35c84b312b2001425d871d00120da461784350452192c072806d07761c740a484b3027e093c9028177008e0d1c014812f11fd093e1a68021026a3cec4308baf1651002618986b90bda467400486a1077209e42e68b89049d00260048703176e3362004c9050e062ca4004872f07921ca2002c5ed07b610d411483bb000a146c8ec8a010a42473c58340058e3a00145bc8e3117922c421edc5ed07b60ddc415851b0a7e280429082310f910f6e38e8005233a2de41ed8b1092b301345b9864b01ca010404183bb26220a5c1dc895881af00fc5a44009965200ec0a780d7001233b2430cb29029e035c5af8cec8fdf138426488608203040468281051a311c866fa814b1b45146e1bb857d06aa01b411440338dc600cc28d86e70fdd1c7e2a789a68a370c14019c6e70065144e1928007249e423222ac1b5036228fa18ec70f17c5092605d8b7681572ddc05f80b718b500ce18e80030dc617b428d87630ae6246c53e84bb09661044189853516a600cc18985ed0ec615cc05582790d42144a055c905062617b43b185730d7217343818f1b017a1c7c04186a1046209247ed82eb0c7604d491b80d508aa02ac3908bc30e5e1c5c39e816107a63aa48b08f288e4302f43888d688e3f02f4482879919de30f45db896e80670c4c38f8033233609e435083c68e3f1d8c2a485530bf6241418986b90bda17340af85e7216249d431d825f160e1ab4175827f026a008c06a81af16be1c841db84550e22356c1e98d350e3e35825afc5fb02be154c431800896a700147214b25805a00bc0158c4094fb000c0a4491b8006))))) (q (q (q (ReplayFast.packedGroup 6 0x19b450c4539835614e24a5c97301b6252a4e6c335166915a683a89cc834f069c2b4914e9433198450c4b6d9386036c4fb450f8526143a59ac5e5035214fa295c1230a552b7614a90d88a2f0a4428b47b38f6617ca520c7830bc229f251fc5e3229d2546197841e920b153c87f478585261e1247bc5e9062923ce0ca8484913b02cc288428188fe11f4140439387263c222fdc86d063d032608d85fb01910c8652b8821064106f60de8e46910701d482a41d5910612820c5c1d50315147e32e851e90df380c6e5815119cd15be4a881f323e101de05b81c500ed15b62b7856d00e501de109844500ed168e2cd85a30c311f066758e0502a2373a086c0b7016230e2083c107021a3432352c8f71c0906f635281bc8d470a0c35041bd837a35d234bc6a30d2e192a381c59d0b4a1862112ca41044a007c3a246a58296373a2d5c14d0296326a24bcb35192108ae854822b24ce14bc5b68fbc845708ac0a1443d99d6373c0a78e4686571af417c8279212e0c4c116851d0a3625447d5422b887a1a941958149092e3f1c84b921b025e106c36d812b0e1e463403380f904560f0c20a83bd10421f8458c86f90be21584381432b82921a9404d8fc7212e41bc8b1841b0d4a0524097812b092e0cac2d586f90786195c51f83bd1042061c479432b83ee1af442785c5112e0cac0c383e311391a960a1843d0f822c84536829314da048c3524141838a05023e0d0b3092f125c482886f0995125e24b865b15b911a63e0846896d744d40a44497892e1faa38dc60d06251a965758785159d0cae2ee82890fc21a94379832b0e352d0e4cb82f514d9125e2658497120a10f42d98a6902351e460838b428e371c6c3c84b43822635fa24cc10f020636d221ec143087a12643bf872b0291126624c84ca8fc30ef48c888208c031f844ba443d8932180421e85ab029110f624c843d0c03132c3bf443d8932132c30086110b8a2dac095812f1efe0ea421e8b4296d70a243008b7916d52d0e20d8b7716852de632e8add95ba10725bbc36d249d2d0e20d83bd16852dae2e2916b0f1a106a34dc5eb12a11a3e34d868f0c9529d61fd85b29087210c98b478b80d649ca24cc49909391e1e975887289331e1c3bf84970b661e1c3bf849709323ef437c4787829212642d5472b819a1c3a326c1051b11034614780d08c3f053c6ee45aba3ee106a24cc887093103ce0fe82f901e5133e1b68367064512a65298abd01b6284a24cc4a909322222254c49d09320e0c2ee84cf095216ac32644cf899e12642d5861f060a3c7478b84d51c89187e1808312899f17741c184990b56133c32684a98bba0e0c35d85c109521cac2d844cf893216ac26786ed172a177437981230f1617048c8861920821504364883510661f9c56a8a750c3e1e1c3288a8694eb29d452e8831150d29d614987868f1716ac2ee83830c99096e2ce825a8f0f20b498182e08c9b052420d9135077a0f122d5c3e910e5141e327868889330a2482e8499040e0fec2f686bb07062dbc24e90dd03c207d444284a90a0e3b0471f8f0b09aa044405d8f050c220eac1d88f0f0b56071c1b18deb005a3552283c1230bba1bcc37684cf0c220eac28381230dda1074317864d0a6e410c820903f0d8a1e1c41a88330fce2b5416e878a8933417424c86f30dda2dbc24e81e103ea048c44284a90a0e2dbc0fa888509521aec1c190dd07f610742ee86f30dda18bc20d8325077a0524047809b108e0f343088537208240fc362883710721eac383839d09ae2a4c22c8abc8f1b46848fd86188f1729744b0932d150d126637986ed093a048c5b781e103ea221425484990a0f2d1c5718a8b16660a4c329845905c21e043f3821b149112a632e832f212512665b786bb09324374091848316e2106c326862f03c2177437982070dda0c941de81490136211c3088537208240fc82186c5106e20cc8108ad50f0e2dac3c5878d095216ec283903512c21514543478794ea1e1c4f54b7187f610725b5d03505ed1c162e8870509211dfe3bf8b6a96db0ff420d90bf10e52dae5b68e5a89a318045b544cf899e13442698f0296db3cbc26a8f30893b0fec3f5849c8eff2db43bf8e5896df1aec7e84b6d89a2134c7954b6b8c16033445b4b6990121f4446144cf9c7a133c71d4a6994d229b25afc60116bd2c462e28fb494d32c445904a29963629a406d8a2894bf297c61c4b63995e08fc6f84b2385b22c8c8884b5f8c1616c2195c05302de0caa5a9ca2f22d603745f4482b905627625a5cd711956053c6f24b4986ee0dcc30c4b438bba0f2a59ec0bb016a31d259ccb01264e2c121a8c00706ba0d446134b278cc219443ff82c5219d2c4606d8a2c89c73fdc2714b078082011c1e14a7f8bba29fa3c3c78720e52ba61a28028955317a40fe81cd04c12a8e5d58cd092f30d2491d496f90da31e245dc74f117625e2489cbcb176205345bd40b9817225ba465cdef1c8122d632d89128c130424304474f82461d3a396c8cb1e9d14c62dc88b4836f14c47fc4181836e060229ac4ef0a6915c62b8872c88070e042014a7d8ba6434a136c03d04d9224633e889094df4cec62645ab807e00e467845a18b4216ac1e5417182ea05c40ef417782ee077a0e1cbe5038505ce0bb817303bd297e11f8c688fd71fac2654509a32e142251fc047005221ac18d84208ec7) (q (ReplayFast.packedGroup 6 0x2d322d8c0011161085e00082168b53000449645a7800222da224c0010891167e00085c6877f00041df45978002216a2c4c00125d1161e00092d68b07000444b456980021ab22aec0010df914d600090dc80ff000403f40e580020392299c001246d149e00091808a0b00048a9408580020212280c001102510ce000843289ff00047bf44fd800216c227dc0010c95125e0f5903488730b1445644278ba2175459b4351817a172a19fc5df0b050ce61c18c788653336466582b519390b1e0dc81bf1cc109362e281f7028109269918b3e844315a43318220846b125c69242218b9e149a0eac6610d11070e3528e46836f07547e541b5960e25ba0d3c291133906862f281a6814700e405141918cce266a0c6c5b7058d040e08190e6800b001446d41418d7a2342081c5870b11013641589e6801f18fc3a54007821e0502000c3290002003c27f8b9900b616a427d85970a0204f4188830904660634003400f800212e427f8b99008e0d44021804d00b2015c02d805d0b52191c27d85970a020ce4259800f178a14d42f681030276109c1198f4b031a0c145cb822082072eec000400f963e0002003c00709f6306c5ac8bd711c63022000c00f06220002007c0010b52165c0da813d0003003c0818001032244e411a8b61181d064627f859f0b4e185479f8b1c801f000427d85011b760c345c44001800e00c42d484fb0b2e09340d08233169e06440db86cf11be2dfc3eb911d06ba003c21c85050bda2d445c1827702121d7400092028343093425c8007064a18ec322864109f618cc27e81c3067e06441248f85040e28e4038813b013221a4303833901aa2b341a88b750a6617b40d08bbf17020a8c5de453386a20ce427f8007064a1be48fa8003178e068429944fda4120cfe09d824d0b3e16a42cb822f067e1864066809d226a007419c901710210cfe2d48597045e040c2cf85a7067e484c1b3913507950cfe2d48597045e040c589424d820613fc19f84fd0a0213ec2d48597046615741268b8889fb13fc27d84fd0e3e075c2bc837706711c7e2d48597045e040c27f833f1625093627f84fb09fa49341b5920e8207040c38f824c8e9300748c6471f861a040a290c11f002510e627f84fb09fa1f5c60e871f134908862d485970466001c018832509f61b3c56c88df16fe1f5c6f5803f13c906de2d48597045e001c19284fb156d040e25d81030b52165c09e81b5846606441878b8882070ce425c84ff036e10e408181910a42026458b419189f614040c84103867230bc25c84ff036e10e45ce804d0b2e167c47a8619169217b41a88007006216a427d822f044204fc5ab86cf092a040c46f8b7f0dca37ac26581b507d211c4039422182760ec440841b7867212e427f8791036e2f24290809902761d2430341b789fe12e419c86f90f22047c11088f50b5213ec2cb822f036e1b3c52b8b7f09fe1be400189ae836f0ce425c8b850b52165c11781b706712e161b991f491eb0ce427f84fb09fa0ddc47a924d03ae2e223c8c7910df12c4e89a8ff894af13fc003832509f613f45898b85182613cc55544ff8652295c27f850109f604f45fd819117112d8600384fb18662d844718bde89ff13fc52b824c970b001c5ea850518252c5e09d860694af1aac19c44ff86520ce427f837309f614045da81910a421bcc90941a1800e00c40d08b17246237ac5c244ff86721a9c003832517c22f1c355803109f613f428084ff0c66070c9158a57176a06440c78d8b0396081c2908b75013200a406a853324622c5c5c28b93244e2e325dac3390d562e225bfc20f04262d420dbd135036d040e084810316fd2e1e25984ca962f04240878b86956f2ed455b8b170fad2eee021804110212d5e11a800709f62f2a46fc00709f62d5c5ea88df18252d3e0d08bbb016e2d3a5e6c44701f52f26280818a978f06845e380bf17752b665e48ad9037e2f4a5e5cbb5177e2d3c4718bcc97932b645f547238bd61c8a5e2c05d00ae0faa5c7c1c5171d10e62cf859708712e6602e805b11e92e5e5cc8bbd020a2e5a5ccc103021e2e625e1cecf085236a25dbc3fb21322dc2533c37d266107265218bb6838307240dd81c11cc510e621c8a66938321ac20e49bd8a3608b428e8f9b031d26ee4e089bb08b226f25e0c5c1227d2ede7e784ca8e431c847114a679692299a5a5cb4b176e32e40a88d7e976f05340a58c9897670e9c5af4bb19c5e0ad470d498799da261c72440af80de02ba5d7cd73029e32b25d6ce391b72052c6fe47918db20c4a254c4a915811936238812089331e4424c864d1c652eae27983d3019126861a589a0974f3b746dc82b51d39106622883bd08312db64fd8b6d13a52e8e330866d174518c619c841f0c6201fa5bdcb7b1e1921f6226804710f92e8e3348a3a927324e45d18f2d06ba3c8a49cc35f174d1826304893917551e46088879092f319f44bc4bab9c66042c0878d22974f0d641b08f2697470d6c1b18f24974300b40188d60973f11d423980729717285469682a11a8916f651c85bc8b970d7c7c3446786be119a136c0b104d916f60fb85cb0a3614742d8421d82fe16f410e4b7d852a0ada10dc45904352dee78384d51c810a7e54389b3055a27dc522829f16752de6328821a8a1316d4284470587de1c125bbcadf058a286a50cc66b14312cd633888509433) (ReplayFast.packedGroup 6 0x19ac3628833074e22ac56a8837003601641f2892b118e16dc3478f5111cd0e9e3e5801b00b201744638353085219ac0b586b1002e0104021849f11ce0df41f791c50972048c3a78145075e0e9c44a86db1f362114487442980ba006c02c84e50851011602c804500820be40fe83af04c10176377801a80af3d4400dc0590036015c02e86f307d5016e2da930e8037006c2bf88d70afe23f402d805900ae017449a86ed07d5016e1a9866b00b2015c02e845900b612ac1f583530d86006c82e84b30fd6048c37684c1222220cc56a903505b2078431d885e89570d4c02c83cd0955016e22c83530cd601641e6805b0957135c3cf87da80b701642bd87ee80372034277857f11fa011c02184ab089a115c1a98059079a011400c80170036010491d89790c7e187c84b887b00b614bc6cf814f199913be2778058895712ac0b5857f11fa056c02c83cd0c4a20e438384db09861fba312c3530ffe2252297c4dd1eae43da255c4bf0a5e048c1a98059008a006400b8041178a130c7d7857f026a1fbc079880d11ce24d4463903f095514be02c84ef06a61b0c26180450f460104021848b00b20f3440689a311fa239c48e89351186175433487d10df20c143088b4b118e1fbc1be848d0a5e446c342814d0296329230fc8951156036c49a457f80b215ee3768bc489df13bc27288ac811b02343f5452f9ec61b12291ccb502a23782260c7ef026622aa214c74d11ad0d4e214891508520d4c376894088531b9c3728353978a016202dc87b123a066c44a405986a62c1c0238041085220fc02c852300b6250433084c106120c143128895094a14bc091849511ce0c9c1bc93308a5f010402182c51695130602080f3128218942528057008e0104193884706f20e0c177875d11cd016e372805991fa1a0402c805700b6017449586f910761b645ad891d0982151c78d452391561b944a080db112912ae1be899e885320fc21489350dc612aa260c3d3118d12ae1a9892b1282203446b92bd10661f2c463880d11ae23f440488e709661892214c353008e0104376893511fa1b842b18941123a1b1c41987cb101a235c463880911ce0e0c193435386a61bbc37b892a86a71bd43ec8b07097e016c445852309821bd402e85ed0af61b1c41b87f70fea139c27084df099a1ec429485470e46460c2bf85b70b6a0d4c46b852f11990d4e1a98043085202cc1ee87af0faa12ac30f8e5c8e47011c022804104c61c8c4678429047e1bbc43d44298082010c652842919f5233e37788d689832c1c260891491171bdc37a8b07111620ec46789158dde2502467c7d91472011c02285e30a7615048f288350fce1bbc1ec88949117245448c84c1097e247c467866123ca20d480a888b01e24b8251cc6ef12551f6637789348f473ebc265474d88d622b2323c6470fb1168671a8db7029637ea009d10306ee3ebc0e8867d0bc648cc1fc874d023201cc00983c3014a1e8a009c3f90e9a0464881846f0cfa178c91983771f5e074403983e9002644042d0865d087d208640486b306fa078c7cb45cb9042172a507c4591012129c3e68fc30f721f6c932912e91eb150447a4a0ba28e19120b7c5c504fa4bc40b7822e8fcb1f3c41b87e50911002672180091b91282609390231ff623b2464c5eb1191279625d908293471bbc04645c39ba20544676408d8976170a03fc07f011923e631280368d833fec81145c38cb61b042e189e5086a11b445a814509e2282245ac65b0d82170c45a89a28f173ebc881878b11f1282632d89bf0d8216542cd83c5226a051a4f2c65b217126967118cd1029a37d24d1d1f50f9110661fc841892e34c247ae40d981b225c2468cdf91b66054466c443f91a210fc860499d9ffa11422c6c58d2389266e32e8029065e2f02386c35f02261c324b7c5dd23ed25b632e83bc92bf08b428d851d0add1d862d385c10ec121960ee886492b73be41518d669297135477c492d853204ac83348f783c6099453e47b38ba6151c3d992c091eb11bc52648e39bb23bd415a8eaa8d0711743db442d85721a0c21648df81e21bf246dc47b08ee21c2468c527202d22fe2d3813e916f151c2a18a729163298c17a898c915b010c822488da0d648d2434c52701f9172e1e5895f078102fe05f82cd0b952186374885b0cd61ac44308869117a22e445f926b12fa1bb44b98aad055a3e8441a8219166a29441f7888c90d321a437686ef1542225e22c8b2690d3225c22c88690dde49ac834896c90d31bbc43448978cd63e8441a87e716f121a64be8a9e90c32844377897d14161bb450684592242283a2d9c19504c623da23cc4790b6513d625c84f490b72a4c36f8a9310b61bb4547485b952a2a4c374897d151a282454891e5106a1f9c863482b8cee195c1fc84fa9053189c45948138cd63fb41f78828902320d43ff4791839e452a3aec1232661164e0f185928e970d2c84d84050786166c03380848e3f0be47e49097216e04ac0978ae913451bf633392e08d9f15042a3931e8d5b252c4ad46a58b6e16fc4d8469785223dd22c9c4f90bae164a347c1eb21ea1a2631488b28c970fe492e431585f217ac18a400180022eca0e4c0010391191e00086968c8b0004347464180022d7a31dc00116dd18ce0008b1089a30004268461580022d4a129c00104a5181e0008860830700040c145c78002))) (q (q (ReplayFast.packedGroup 6 0x3eac1828f4a8e3b146c17d871c8e9701a401389bc8e6b04540a4472382921af432b84fb08161aba38ed287143d14b65908a811581134e238846d06a5015e02b8ae109a614b2021c0431c8d1bfe35081448df730e4626814f18ad1bae7f38ffb21c11b868b1841d083625b429b46b787de1d62346c831231e41e2323d10b027d02162ee808482df177c0b743318cba0cc22a4c0710a9116f6327881e80ff15a403f4405804e1b821a5c6bd0b7904a635e81288027004c8db41d1a2063ebc0e8834b0026178c1e58255035619f420280672459143e35a850e8c1f0bfc554458981621baa2b7c5890add17f623e847f00b916d64ab82f5140910ae215804086630cc42b692b08afb2a2417a89b48a73045429c424984922cea2a9cd451a720ad468645498cba0cc4945871c8a8718dc37d453985da0a6485043b397161f8a129c3b304a514b67518dcd056a3b9a279c0e50269110e22486370c5e110c0e7906b179a191c011929686db17b420740cd86da03344b7876123ed136625c814880a7014c0139262891b2ca468e443b8b9e42f218ac6ff243908a61928f4c82530ffc14c84fa81130f4c00d4041811212ec020897081930994500408981121ba40508ba3084a25f437686ef0dbe08a42e880c902361b1441b88390f561fd43fb870708760c542a1812915ed0c562da811b1746467c3078a111566098c3f98fa713ae065418a41298236154c2798bab0a92150c25388a709b6135c48b812888772e8c2e886c510721c1c41b87f715e2241c4858aad094e0e7c1e9919f11e2071c26d8549025305740af910c81931ba405086ef045217440448ba312fa1bb436f81290d8a20dc41a87f70fce10ec2468a2701920f62246c6e901421bbc5d185d10d8a20e438388330f9620d43f388370fee1eac37686df091a467c1ec8a0c891b13cc5d585b706fa129c26d8e57091a056c047812325c910ee54b8ae515da151c8cf412984520284094865b10920c944f2422981121ba40508ba30dda08a437786df105e1ba437682ad0a8a02842ea89530d8a20d43f383d88453028437786ed12fa2bbc5558b0911860df425387d1091a048c7e489e924d63d1c3eb412981121ba40508ba30dda25f42b9865b0dde1b7c35b8457087e04a431f8437212e17f411482ad105e254c3628837106a20cc41c87f5202a1f9c3e58707087614b44f48aab1612066c1be904f094e18ac24684d902960af2296c5450c9e20543468dde88772bbc88289de845304a421b863f087611b411486ed12fa022437786e90ae6108c18383050b2a166c8c38525923610664ac82a3138908a62928f4a82531adc32d846d07f213ec14b829904521efc4d1812301121ba405086ed0dde1b7c21184bb0b2a22d40a4815b019e23e404f8419105e04a436344199746174409486c484530fe44be83bd04510d26101812f05dd0226044926b09760c4444440898d6e196c29683f90cfa13ec14c829712fa1bb43748423097616541a4808900de11b407b8418869314b44be86ed0dd201c4036878a811319f42be90db0a6e06ac1a482f901123f22296c65b12fa1bb437786e90dbe12ec79b8595008214b48bf8f5d1f9218fc184822b0bf21d8c29c40418dbe1bbc2658f370b2a196c4df86e9014228644be86ed0246218439a87ff106e20d441990210fee40543f387cb0e960104391874f0e9a0ab446f8ac48e9b17448cf839f04ca1d323a7caf111be2b0a3a6c54f13c20be400292c68e97046c573837d092247141f68acb260e2b2239aca1912a617443628837106640843e5873506fa01043828a168e6b253450e89051441010625380408e4725f437686ef0dd249ac4c589850fae25ac97a898889c7138c16c471f8dbe1c7c3718a868e3f1a0436f86e70b02298c5438a6d1286297422c88090f9a1ee47e98a048e031cd438f872313961c044e48459164e26e2380c7010e6b275436f89d28e03274c37687010e471bbc4e94701939e1c0438f8723106e4792391c71f0a8e1c8c4e5470193961c7c4e784250e0215048f288370e471fdc8cf89c68bc3178435c867d09920d2c0098405081e1d2a38fc9d10dd2274a13dc5eb04f51b862f18fe0850b287c7a491471f5604e414244a1845a456c09b84a08d1f039409f4685905a4c6c4bd46699ea62182312c95b1e1913b62658447064d01160228e3484a7031c12944eb9b961b646ed44e9a02a1cd2009c34b0025085e59e8e29016e317208cc119042d137e26f84eb09da13a427a4017802e236a30fc0171141185600b899a8bf7005c38f424d802e093201bc017006d16c600b89c08b07005c5cf4281802e0a022bfc0170bf515b600b856c836f005c0db422b802e08aa2bdc0170c290c7e00b831e8307005c0c143c9802e0f22297c0170b61059600b81648283005c0a044ef802e2262260c0170b0512f600b88868957005c4424493802e2202214c0170925102600b887e87cb005c43b4287802e0a1a1d3c01708110d4e00b887084a3005c4364073802e21aa014c0170051017600b807280b3005c25e40579762360a023cba91da901164a58ef480873c7c26a8f18808347fc246837d10b500666b6814f194d005e00c801680371744402401980ba011c02082f9008a09447b3401780b2006c0b58019002e01040218057026a139445d405d80ba0d4c43d85d90852) (ReplayFast.packedGroup 6 0xe461c88c7b1dd902fe2a3843a8117022c889920b22420b2c05f43cb829a37da007c00f0a6d0e36093878486eb0be41f042e185221944359866701e20fbc37e876f0f96163440742df8cca0fbc903932a85bb1cd40a3426980e613ba114d3211689087638f8700833f0a541f78f6926560fbc8e5417f8ba64c62088c5e91f39040e66c814f1b6502d66fd80a399b6053471a40a180621be2023c0f701ba050a020c0471c5100c6215926b0142010437480310d5a444441b902112fa1bb45918a4b120a293a050c42b00821ba401880a1014602d493583750dda4b244a940b5808200c44be86ed06d64bd44a940a3814210ac020803113fa1944935897d12921bb44ff89530a9e05fc2e883d30a110286020803101b60284162842b00821b0c018897d0dda29940458a288143010401887ff106e20d43fb8769202a02842e883d30b6e4bd4421839f0aae1564935897d0fae09ac32886fd058a0a4424382b1041e0aba050c42b0062010406d87ff0dda20dc810865b164e115c22c8a5924d612ec4be8963210608a4538408d8c4e18a40814041816a1b7c050803124d625f425d86ef033e010458780a31331010601880a100821b7c05a926b12fa067c25d821d0fae0a4c17a81e702220234569882508b2048c16f87810fce2de41b5411185263d4c0888af4843b010405a80310dbe49ac4be84bb0cb61ba410e82690a9e193c1e985ed1ea6263c1be84a71fb20c94841845708e211b43c589ab11aa469c2de42698dbe49ac10e80b50062153c27b80a112fa067c25d865b1306199422c850f0d9a0fb4980421d816a00c405086df24d625f40cf84bb0147079c17a890501461fb40918755028e023c10e419f92d229dc48290211046431c50340b58dda1b7c02080a100622a1493586ef12fa12ec328829313621a9458d8b2d1456079c17a819f016a2bfa0cfc9b105ea079c149811186fa129c37540b58cb60fec412842102460c9416f877d0a15023657a84ad15a5010636f804112fa2ac2020c0a100821b7c52a40418dbe01043768aba808349ac02086df12ee2a7401881270145010636f86ef096a010404640a3852624140f382f5257102367a9885a80831bb4935803112ee2aec5538905231e1462018c6e90dbe010455f86df0dd201040188795166249ac4da80a115121bb415686ef011a1d4c81084f703ce0bd47a690ff209208742f7838d062d0236544926b136a079c3c1808d0afa048c16e4041806212d47a986e90dde046c93580410856259437682ad262e20cc56a8835202a20dc3fb80310f2a1f5c42984b50ba21ac436f897f0cd6028c1e9839f233e016c0e3808d07f60a4c32c81230d0a0b841f983f103e207bc4aa819f2191028e93580b500831ba437682ad0dde046c21583cb10c2044401884b50dd210ac1e585eb04721bb41568a191f4220e439b883315aa20d43dc88370fee1e542e886ef02361b7c430804107a60e7c131826904d64174211882502460b6422688a314e6296c50188b706121544078817d045605640ae8457014610ba226c20723c200141d8913512110f2e94d8030822316e42e8811104ca138c380411187a617441cf801b100619ac79c90f713b5010625a919f0cd100c636f86e900821bbc08d8031160649ac0888abe843315ac4044111894e0df454489b503ce15f414986ea80630104018926b0dd21bb41569317016a1ba44be8aad117222f410c8a50816b1ba44b940318dd21bb415685d10dde046c2db83d30796230c185837d0fba129c42187d10f5a00c41ae907d0fca0e8424484d722361fdc0478627016a04441cf88b304c6071c0f08209221a3d8442b43cb8dd21bb415683cb24d6262c95b93168887381c70085f11be90f2e374804114c10dd608d894f01b6257203fc5eb00fd0dae51a836b0dda28c21b5c36b146e1b7c51a436b86ea27fc51a926b0fae4b241b54375885628d21b5c6e914650d9e2df8f44869b297c637434b8b5e080c100831e822f045c221430b86fa129c1e992450fc90236258808d24b5096e2ca825a860742dc4de42f196c637d212bc25718960962142c1f3046616644af422d845a46cc38e834b05e20c0c185830905090c2e8d9822d0d221a741858fab06260b9409f430b8d7a0aac27d4303829207dc17892af09e2147428d822d0d7a0c242b78f49238e0f1a178d1b3045a0c2c181834b05e20d34172830906ce0dac7e086770e450d9e181834b069a0c24178871d236608b4226836b05561cd21a6c22d216e0d3450f42f1845a07dc8bf82f1069b26f40eb923486070d2c0fb8375069a0c0c91a83091e950c0e11691b303ee0d347d583031e950d361ba834b0d7a1d3491a882b0696146c1ba822d23661d347c2914f03ee48d417892af0a3a113c19592a107960d9c1a6874b07d5113e37a834a86173eac185444d83ae1af45054375a36608b40eb837503ee4abc2bb834b0e3a147435e91471e9611340b280ce889b1bd432282ab03a208aa1b5c31305ca0d2c37a871d03ee4abc28e91b3045a1af422781d70c8a0aac115844d06d6426c2bb444f86960cac11691b31f0a147428d914f23160f1c1a5851d0a3641bc0358069078226f40138743089e0d320ddc1c503763a523a7ca23058a2c021a5c1f7255e1d3c38e834b02d61be23a7c1f7255e1c741a590e902911d360fb91b3045a)) (q (ReplayFast.packedGroup 6 0xc34023921b0dfd011e10389210cf642dc023874508460a8405ece111b2a053c6634039807600ac02f80392436052201dc05f0bda05ac050402b86120c1c02f85b9060a00ac106817b0dd21b7c36681e305ba3edc04792e3106d00ae02f85ed01421334182804f017a387c6be81051c5213942708e251c4e0d7c015921b035a1ba407882b508ce385c3e18bf122b2382a015c105007602ac62a802b042a382c5f88e17171e402205ec05f0bda0284266830506021af405e8415063a3b6c759921b20de4a84173810f015601a476a84f502c21cfc3a087790f420424624839507ba494492083591b4e36bc6d285330a1a1d8a084c10f11d62fc474a81bb056a0b3a05ec30500be17b405084e509c2126405e8ed31b52053c66983bb097e2f0c3c240bd80be17b405084e1099a02f40b087410f4204246d58ed7029e335490d83bb18e63b441ca92508213017c2f680a1099a02f4234404f80be081c2f68109053e028427284e109ce0c1418384cd1d7a3afc756804f1c4202f408981610e7e403c233842501fa368407886e8821317b431740398bda3b3494789a51c46334405084e509c23f0401c84cd1d8e3b246a0842522de0422317c0a11d6e2484188862f0d4201ec5d684bf01f518be71c8cdd2672053479e8dfc853f0c1c761414589be051202fc29f0c5e0bd402f429f80be0bd433c805f05ae081c2f6829e8c5f017c16b86df03c609942dc82070bda1ba414f8a411f29017e368878324ea1b4436f80570f0a099437482910ce2179c94c90cb0e9a03c402f86b307de2e6c6dc862f054a1c52368c2fb060e1b6436f82651d8619ee17a87828c5f16e43ad88f724521baa2ffc6e70235172e6d18c9d189a29bc03a451b826e146a2d9d06d258a41aa240c5ff0605015e37380570b6619e433d863f05f61c8c38f90971e96432c43586a480af015c2e584b1090216cc33c86730cf618fc31784591476187c84b8a2113762084508462f8da21b4c78f45cb8c7e197a240c00300ae1b944a940578da218fc17d82ed1e96080c2d785a5216e19e484b81b30cf6432c32f86730c7a18bc372805702721dfc189828f124212042e5477f8c7e0bec317863d0cf619cc33c8f4b0b5e1b942d281db0b97172c20f4057a16e04ac014805703b60c3c3bf84cf25d60faa02bd0b700ae42642d840578626034402b486b9ffe3ee2410c5bf1041197e17d8a1e8b6719cc33d863f0f0a0bec50f84f10ca221ac2d986e50cb516ce33c867b0d0a1f5433987850cbe151c2e785b9230a450485e85b30f5d21560b18167066215b41ea805c90a7026c979446d8f6625821c9c6cf24850e46236866a86a3290c535429d86960bba03bcecd1c0a3ba403b8c8680c70ab4328885510a61df42bb858d07260e4414e80628213042401683508b8700e444e44a186ee047c02e444395461fe42f885c3088508a618884a0806300c4114474f80621d3a124c031049116d601885b490f300c444d4877806222c243ac0312641109e0188426895300c4254487180622ce2436c03116d90a7e018829e90d700c45bb4861806229a2300c0310c01217e0188b42809b00c4026452d806214b201ac0310069087e018821e8a2700c428945c78062171a42ec031172921660188bfc90af00c493e4855806245ca2aac0310aa9214e0189042909300c481f483f8062411a41dc031125d20c60188932905f00c45864825806224fa40fc03110e9205601888e4901f00c4470480d80622492404c03116652016018893a900700c443c47f38062224a3f7c031111d1fb601888c48fbb00c451e47d9806228123ebc03114451f560188a1a8f7f00c44f147b1806227c23d7c03113b91e7e0188b2e8f2b00c44d9478b80622af23c2c03115bd1e0e0188a868efb00c458c476180622baa3acc03114b91d5e01888a88eab00c4452474d80622c023a5c03114c51d0e0188ac68e6b00c457c4723806228b238fc03116291c760188b208e0300c44e146f980622922377c03114d91bb60188ace8dd700c459d46e98062291236fc03113ed1b360188b468d5b00c455246a58062279a34fc03113f51a160188ad68cd700c4571466980622a2a331c031167d196e0188ada8cb300c45954629806227d2307c031158117be0188b448bab00c44db45cd806221722dec03110b116660188a828b2b00c4582458d80622bf22c3c031166d15f601889288aef00c455c456f806227622b5c031153515460188a128a6f00c4529451d80622ad228cc0311181143e01889748a1700c44a3450980622632278c031130113be018899689ab00c44b34445806226a2203c031135d0e9e01885cc871300c45794387806227aa179c031155d0b4e05b901c836f0e9c99f81b705e60e1c1c481cf853200a2056c30f0d561bd4371869f0d760b4c2c3844f0159038668d8d5309aa3542056c4b30455024635d840716b901ee0e181bd027e486c03d80c1013a07cc13c82570626073c8dd906b0046038400981ae80eb01d40568445012112ee0e281bf1ced12d604f8854896300c44ab4211842212c4637820f18c912c610a82131cd1084673d8eb7042231fa236c03101e22922227c4c3226511363ab8fae887711bc85c442b89f21754459430b8b6e0c2a211c1031c5d02fe33180be80631bbc01843e18f920d1c307419f8d66067a1aac37106a9) (ReplayFast.packedGroup 6 0x9e4049404387de26b40938682807304ec20d4021a0b604d200bc3070092180c00b802100860c4438d84d300720a2414683430fd218e445f404980421bcc057404380421bcc05783070dee180c188871b2392008401c80170dca134c1448283051a0fe409f8143243612cc8c685a7010218c431c84ed06ca112a010c039002e134c1fc828905160a3418383110086018438d86030c2604fc8c68225004218c42208332808700e4183828306222d0409f4039802e0c44183828d05161a8c01c80e5002e134c1fc8311060e0a3414582830d4600e44d080630bba048c37282890de601bc1a7833107c60d0c0dd8f990f920c9c49b88470fd2035c3da84c30ad20de431f903d0e1e3d2c05781b106e22dcc0a481350932129406a811d01c21c4402481c1020500e608980dd0bba010c03084c3088e00e2031c0170d461774145828d060e0c4403184c301f20374223811300c200e68e4871b006e24dc01c411380de3cf207cc01700c612fc26983070dca0a0c379828d01f20f8c1a188470fd218fc7a5816081f3005c18880e586a60c343264063802e1a8c183828b051a0c440dd843d0087177406e806123921c6c1e3884d148e094401cd0b70af5005e01c8017060e0c44379828b0dae1c6c141828d00860d440424043a1820c44379828b0dae0c1c211806305464ce201cc6e50072010c183831106a60c3486581208087039425984b90996185c18383110512010c42f8efe807301bc1888289007203e43a4864680730a0c1838311022600e421e411d8142217443b8849133d044e07284b30972132a072c289051a0c4443940d98aa2183c457885a81630be401840a18cf61e5203dc8cb00db1e641518234807f366c11f8c9c807b043c0898e588073306401c8995018a0c4c03d8083243608b4063806700d242dc3bd803d1b9e0b5435586f50d26010c43e8910807b062c475403980f61a84837831300d2019c0b482d4803f17b401c401d807a0074752801d007a34ec1828e9f05463a6200ec227003e095400e401f807e3c4c113801f2376446407e802313e60c4a00fc3b7075a426c7b7801f00464754050401f876e0eb484d8227214241ac07b806d0362092c189401d816202a400f801d070a06cc0e880fc816301a403381ab004603da03bd18d027d01c698b91110559018e188848c804b00940b5807122be059c3799150804b01c40b5915f06120c441878025027204f425989010d4e149403b8efe804b01c408e816700ba018c01281cb06120c3c050cee91abe0a9c1518e82804f0a8c4ac4025804a05ac038915f00c6195c18486910d4e30640138b550819009e27d83fd0141009601291c70f390096184807102ce047402e816b22be009c03183110cae068419081b50bd60f0401283ff0b5e108412c8f912175009e0b3811d00e201741848311003e009c05481a303f6452a013c16b02ce01c48af811d00ba018c32b8027034a0c841e1402780e205ac8af802700c61a4435380a186320f0a031c16b023a01c48af8901061e018c3f586910a021a9c32b83fb0842187c188816700ba024485d84ab030a05da038c06302d611f4050836906e60ddc031816b0622168c038926f099629fa038c167023a0cc4188837706e61c0c1b7807100c60c24187815b024604dc09c92f3081a064c7a5821109621f8c42e817d09e1018e05886e500c502c60b586e322bd018e00186b9061205ac187807106ee0dcc1b7836908fa421c05881370272036432e83a3061e05ac031865a81b310343849005176e039406c834b1e9503664a98a2f035e0f6c2a98a15174d02c6001908706d20dbc1bb834f00e21ae4184816706220c3c14e86350c7a102c1ff85a9028e147c06c85e901610a76184836f00060da41b98359027a12cc209829d072a166214ec05702520a721cac58d0aee049c4814359861e0c24001908706d20ddc1a780710622051c1ac85e9223202c21acc003210e0c3c184836f06d20ddc1a780710842197420681670622446407380d9828e02c435c85c7013215fc0fa825715320eca058c95308aa486c0d880d706522a8c2a988d10162036217ac75905ea13c218eceb31a860a8c76142cf921a3bba15dc6630df21a7c5b3866884d318042774169815a167c98840ab81560ec40b4423384f207cc2e492770466061c0c484b901360264134429f8b5e4b62133c4b314e908f60b1816700b908561fc801280330854291814b003108566bd8d6d029a325a0f6c9910b562eba0f4c4b3093905962e4892d097241641ea8549065e0594014812f235106ee1f192f6835b1e4c38c416190c2046a0aac0a50bf9053e2f187328213189c3118f40820b179c02b8452810f1b0440b40478f16041425284bd008e129c3a64047820a129425e874d020a129408d86e702d616dc41d88310dbe1ba436685d304ce3efc3368837106a20cc41c90150f961cdc7ad837d09220dfc31383f7116608f40f681e902aa021c39d8046820b00ec13186e90f16041408d86e7093e4a94366874d024619b453341058bda1334082874d1fc60bec05041058f160f4c2db805f05f63d240918f350f9e3f0c3d587db1cae136c047815b09020c4a02fc4cd009f17b4050404782c203b40878159047e0aea01dc795005700ac13286de8057017c2f6802b0073137c050402b8bda013c015803b0072)))) (q (q (q (ReplayFast.packedGroup 6 0x746405800a839f213c00541cd8bda08c20e5c563001507063cb800a83774a1400541b3a5ce002a0d8d191001506ae260800a834b409c00541a38a6a002a006c5ed001906862f69064830b157c005417f8ace002a0bbc565001505be379800a82d3184400541518c1a002a0a5c60b00150486302800a823b177c00541138bba002a088c5db001504162e2800a8207170400540f984fa002a072c3e90015038e1f1800a81c31b9400540df8bda15ca068c6f70015032e2f683a68177186400540558176015205bc6e50065024e32b8139108200942d8405788de01361a28450807f1a9430f87bf103e200c00585d1084a15bc02685b706fa0f4c18587e50f561fdc1d0919f073e02dc0e3835d0e0217443ff866d22364cc4478883502ba052c80a86fd221900ce01982fb007e015c005929924ea1b8c37386a50dbe1efc3d784ad0add00ce17d800b22ea49a431b8649006604e4001841c806749a417d834900ee0a6432481fd05d617a437186bd01260ee41dd83bf0646032c00780d1074e121413c8033062503461a4832f00ed032e286835481270bec1a492690bd207f417d82610126073403b82990c9242dc37182510a5e0d1c00783e1064614343984077852e073a035c137050900fe01f82fb06920c44005800300d605240a18fc70196197c387406b85f600fc035812b007e0bec18683110016000c85b802900ee197c2a1832d050e048493a90ca80ef0bec01f90b7005201ac09d830d04721a84188800b000618244f786e30dce2484147874501a203dc5928b7310c601dc32e841708c624e421181c11fae1ca4397848c80ef08e401f828f05f601ac85b80730016000c02b86bd09f6107c174832f0a261b54082406b86223d2403b403f85f6037c11c90b7001601ac132805701c60bb41778299040600a401f8405036500fe005806b04ca037c07182fb0472059c4ca853901c212c418782f10652054401f40e385f608e40b3899501c242dc37381330272038c0d98269096d038e09590b7025e00a402b840481c30bec32f8f490272000c7e340df85f6037c07080570dba16942d9831281c3037c35e8313089218dc83682ec81bf037c245806b0dce08e402b86e3025e04ac85b83130052101400580af25d641944c385f107d6002206fc6e304720acc4ca40c38d3a10fa035c2fb018601ac94789a520da0c4a035c0c30472015c35e921b01be1c84097812b20de179c85883bb077201ac03490b7060600a418f8073065e144c17484fb082e052206fd275019f03ec07e80671261030e11c80cf01862652067c6e70016000c29c8aa3025e04ac09c90b71f8e106c0148f4b065a0c6c2d280cf006d003e31f800e811b188404640dd83b21e42044c5b70111035e2db817e816307ec0b7409385fe0442037c06f066101860ee84a080870df42ec86cb10661f2c24486270c460d9a016c02d0629004e09981e88017004c2c680610b32010c3be85772046002c009858d0fa2230c2f787d31fee01842cc812712a60bf463686288017002c04992750bdd024e030809310ea0ab2049c6e30bde01842cc80130b1a002c040c70b00c71294420406180164cbc021877d002616342f788c30fa2254c03080631f9101862f780430efa004c2c688c30fa20184031c123048615da030c2910c5217647b58835202a20dc3fa88c30fa2002c8bf8061252a161c0cd9039034e23642a082ad057e11bc91a906680c3010c3be80130b1a101c3a8857680871b9c2f786f5055a21d44a986e70bde1bd403888350fce405415684df0016010c31480b120be3f2485b86370c7e1924071812f0dfa2de401480eb08ae2672021c6e70bde1bd40388835202a0ab400582c50522069c46c86bf0b0d004e00584c30b0217bc00584010026161c03085990d8e20e439b883315aa20dc3fa80430c5217ac7a7812307061aec4a984af10ea23b415684070d3615dc3968063078e0ce404f80a5066a0d0c1de815923de0ad402c82ce80c7002c2078f3d11b9018694e800a8087002c7a78123008604cc2cc40438b0217bc06f895280630a4c35a865105bd002e0058952802b095c142400b806217bc373877d008616640058014808700c42f786e70efa196c02184c70b1a1b8c15689ad00931ef43bb88de808700c408285ee8063018c32d86c301e219c4406857d0522010c2c384270d8e20d441990150f722b5415c8fdf21de0b0c16081990c5201847a8877d1fca166401882670246115c9498237115e10bc0f8815f07e20fcc19b88188087196c03186c30ce2010c31486c9009220cc1f78ad50b1a3d443be861f0062166409184968087018c33a865b01e219c42f281a100861404040914f124e14fc19a88110f7210bc22b8ba50a85020614881951fbe405440840638cb60ab446f9015106a01c2030c65b0b1a0fbc02480430c51012614886b101e219c43648835202a1ee459a90ef0862196447d85868087196c2c687a50b321b0c07882f91f9242dc8658123025e0b840398dcf055a1f7c23c84ca806313340f4400b92a60a5416b865b08b2010c018858d07f6002c09184a280170a540788671009210bc19a800b0c5207ac030400b866a002c20381e700c312d4262400b81e2002c242809f032a056427490c8809303c43db87bd15aa1ce43bb882d252623b40ac90c90c520784203809f032a) (ReplayFast.packedGroup 6 0x2a60e78efe814f02dc0278009818602a40538349025605ac06890b7005203dc18986f509ca41b400482b320dd0026004928f0be2261c05783810bc6123a057c0af034102a625c80c302d602a421e922f0dea13d401c812f0db60b72054c0c301061bd405382b30151029e05380f782d61bd401c830d216e062c1d940c3818612e485a80c3a67e3d2405b86bd1f920d2417682ef00ee0a642d280f714f614e43e080c3036e132c2018345006e03340a340c39e9203dc188813d05da0bbc2ce933f0c6e0d2403b81fb063644fc47782110962093c7e48a7b0a722a8c08687c102c6059c31f840508060eac7cf80250ff2030c43182c710de0d7c432810723e637ac194858914bd07ee17785af1f920d2407b8a7b0a721f04176864900ee0c8c31f80b7082211445c340f785de16942ce82ed05323f247a486bd027e486c24580f700ce169a0c5c18b0e8a0c4a0dad06d1e7a07ec18940a78dea00e425c90b703fa05ac5b580a6835f016426781b4814f029c189407d80fa07f404e918d226a01a485b8464822f17ac07988c9044a0f12065c32b216e3f24095812f0052100c1a2852f212e18fc0fe86bd035e052420880cb0fd2002c1468117046d06be197840282a300a491f81ae81bb02b418940a781ba119203ac1bf00e901fe053807f03fe054412e424d8f6208ec2b7424b824e0fbc3328295033e03c422e876f0f6e10b211ac78b0e9a08d4374423b8b9e13e409385b706fa0f4c12187cf0f561fdc45983171cae0e7c2f981eb03e2152c8d6423580661e0c14a82350dbe1b9c4a1811b0f0a282435b88f30f2908d60f580870bfd05de0bf817700b903e607c92f083db0e0c27e41dd861e06f20e9ceff037a0c3c0e7cee90546357a067c2f9019d065e8b1841b0fd20c6c34a40c388860a12035c145006600e435e80c30372065c355829d00d60c4c17c82e52436060411684290515065e06181b9032e01ae184806b238d065e0a280330072030c0dc81cf05f20b943bd921b045a065c22784950455065e35e8196839f051401980c30372020c01c81f7143e0c4c31f864900ee0b442d9804d060604ec11541b984f21a820c0c691053a13ea061c1450066060409982e5060a0c2401c86bd0372030c14e828b00f506e60a2803303020c1c18482e5037204ec01c86bd105608aa0dcc133006600e435e822d032f20ac2654181807242dc0c0812f012506060c081450066287c14c86490c7e42dc01c812f026600a40c1804d0d5611cc23a83c88307132c21e4181828a00cc50f8299216e0dd401c86bd1f8203dc061888d21020594097813300521e8c201832f03b905967e090b71de20d2414c8345005105160b7803881fb068c07c829f07520ab201cc0b7007103be0ca87350a820692023c551034e147201cc1f7008e09640058105125a1af4077811304ae09340d5838100722b4412540ef808e034407740b3860a02ca077c92d202e1af40fb8047059e0414077808504b2073c0058113049a060c11a81370dae017432681c900f503be082852e817f0a440c888df1f0e2de2023c0bf032e03bc37480470a8219b424f874d0ba200cc41f86c5106a05943cf803510a20fbc84e8784808f03bc3748291017e19b43c585b7107620c42e882070d8a280441b8835008e1fdc80a82390b1e0f441eb80fd038a0b0c8f940fd8cda236415c81b901da47ca077c0bf0ca203f453c80fd017e065c2ab854f0a82198432884cd040e479441a8769202a1f9c34581450522441c46c81910dfa118407787c50e4a1d1c0c082b081fb08ec05f8651032e127c49682d7040e1d3c16682cb058a154407e85410a9e05160b2836a81fb479441a87e7106e1fdc2e8866106fa16dc0b587f30fde163c2fa868707a20f5c38681d323e61e2484e870504720bdc07e8123028a486c0f6423b8ca202fc2e88197093e081c164874f059a0b2c16285510fde1fcc3ee91e50b6e13e42a388370fea1fdc45985290b1e17d411d83d125b50b2653c854102ca00d205fc0330d9a183c32885b70592198c37c82c5230a02fc8a0869f04c6065417c8014859300cc36681970066183c2db8651093e165441f892d03ee1af437c8667058a0b241ec881d1036178c84e866b07de1c4c4228585101242f42e48f9b04c62b4420442c9806615042a78165101109161ec86f8832f00cc02741658cba45ec0b2410b82160e5c71a410f8e86441c3eb410b821e042c69240b3944a336a015c7f70bee0d843ad82450ea6078c44f88010ab600ac0cb80b3035a2ee470f87fd05920e2c28842eb8f521c8a170c4b109aa036c3ca42df8baa099434f41218cae23d2007c121001d0a2e21984ca836b00a41a083c3036a02a20e9d19f128a163a038c06f02060a2c02e930d03a602ea00ac1f3002900fe2f6803e806717b401940178bda01c2005c01700150b5642a800a859f214c00542ad867e002a042c085001501be037800a854f17b42f040b18162002a14ec5ed10f10a3e30a800a851b3f34005424d849a002a000c001001507260e4800a851715b40054289864e002a142c70300150a0e3f0800a81e703cc005427d8c82002a134c63b00150966979800a84af18cc005424b8f1a002a11fc4d1001508de38d800a846b2d24005423194fe002a112c5ed127907ee2f6892083bb17b48f541418282002a0ecc6f10015)) (q (ReplayFast.packedGroup 6 0x99c043c66900da19ac2ca816f0d9a092c37c406d80da011c033805f0cd20cec2ca80870d9a408c11d87cd0cc61f9c88185410489021e023805f0cd2019c19d84cd0a5a16541be83d30b6e408c3e787ab07360c949154079899a011c2ca852d043101b602f80670cd601b426686f90cd219c414a804700f2115c13385950a5a408c0cf82db0f9a0a943b8407980be019c266866b0df203c43348671008e0f4c40288250b6e01e43b9876f0eea1fdc3e58ad50e0e1eec81182d909ba10bc2ca815f02ba07a4091929318da162c1cf85f3038e0d5c8f9407980be019c266866b0df203c43348671052a0ae403c85950a5a067c15282da80f3017c335806700da13341fd826708fa07a409686bb0cd61be407886710cd20a5415c82bf2192065435381810d22234c14d92ff063214f433190ef0d3e1574140825b02e60552036c6f90d9a01b422c80698eee209c5bc406780be1c7437a805f0cd21be414a871d00ce3d442ca86cd097211ac33382c500d20ae4075819680d3049c3b7877715aa209c6368993218e01a434f406780be019c3354069901208cc2ea40678cd21be4034806680db1be446f86cc80d3092c37a86cc80cf3d442ca405f8b021b9c03380690ec21f5c3a1855500be0db407d806d08b21b8c11a406d800613aa02fc761008e0f4c001805f1e561b6478a405f8fae15543a186b908b208d4339865710d2017c36c8dd880d3019c03487590faa1b9c37680470dc608d411d90230d0a145c3e64069808e1b9c03486e3046a12b412586ee80d31c8c25686e30dd1019e373894300ce011c153858100d20a4c03687350e3e1ec40f5808680db1b8c11a84c90006192c19a86510441019e2c09275008e01a417e84c9008e16dc03387610f7e1b8c1e982150fae08d43d9873480d313242db86ef043a1b8c1e982150fb211b411a4067808e019c35282a70499019e2db81eb0ba6019c81180870d121f3a033c6e30e460b1411a4047808e183c070855100ce216c034856b008e16043074069808e183c05b853704961b8c3c54067808e183c05b85370aa21b8c3c585810ad6216403389430add019e14a80470c1e43d480687810a2e147202fc0f11b91011e02386ad0dea011c2a885190d861e2c2548039009a143c2b785d900be479410f8265008a20dc41a875b0fee40543f3855b0bee15642ab82910ca206442e1405f808e034435640478d86019c3c584a9009a15bc02f85511f6e20d43f390150cda194402383d904360b14088854110b646544914067899a1544336816f00d23e842b588350522405432b806700da0134007856f00f201f433a86770a3a43bc42d407d860a1aba03cc56f0d7a154432b866d1f4220dc3fa88350d62150481c851d0cea1584179885107da0fbc27d885b00eb0a5c94a406d8a6e195c2b585510f4a1c2c42d84a5217101a60b7865704ce019e22b847f08fa11bc01286ad10b64af441c873710662b5441a90150d861fb428c85d10aa20a44033851d00d215ac30f853703d2036488380f12192048c1f883f305820b0c47f815302b206647b2833702be01e440c40698aa24af441a87b91fa5019e2a8885b0d62019c2b583ef10262cd419a908b05e5019e33a855110b61b0c30f853701220b64287828703d2037407884ab0602273447f40458cda0322020c6bb03d900f600580450082071401e827480af0c1421e404d85f2003a01bc00f060a00dc00782f9243600bc03680b300ae0a8c02680b480af00bc00782f9243601b4692814d1a26013679e80670e1d00de0078305005e0c1c17c813f006e1dec05989ed009a350c6a58883054234ec5f88d34809b0a8c1548eb31cee220c5f88e98806f00bc0078305009a00dc03d404d9a4a0a8c71a4037805e04fc00782f920de01a495083050216089c0a484df060e085c05b8037009e044c026879b164a27b41f3820d097609dc05c83df0ebe189439384110e5e3582026cbf103260c742818103017614544f682130962238c04b8ea71ba60ad47774037801e0be4017813f25420c140a482e5060e02dc35e816f08320aac322402f8612003e017800f01860d2485b8092805f003c00480c3005e0d24099812b216e0c4c014806b0d2641b4355818b006e240477f8e8b0552357a01bc3e5009900be00490b7006e002c00780c3016e0d24099812b005200bc26583e50cee01d40da805680eb002403580c2805f00dc017800b018610f491781b502ca287a01bc02f001242dc007909704fe192414c834900ee07f42f5825104c205446e08117064500be85b800b018606e40e680c50d421d14297859b0186020c84b80770532192411c90b7001e1a0401785fb1f82373c7528e8b02da06740d78ee8805f030c0998009016e132c03e80ca801f002405b800f009e002a007c0af014e030c0178083216e0c4c159906f03fa452c84b811d0a5e475414c800e805f029c07980af0072002406180b70d7a42dc189818b20da02f421e928f267200bc0df820f09620d24099812b0306044c0148891068a100c01b80cd0d5202ac37d85cb130e09dc03a80ed0ebe457467140af814e00e4061830f216e0d240958029015e009407b80a90d7a10dc21a8113006e0e04201827d05d2141207bd1c703fa452c8e983b2815f42dc1a480c3025600a409c8133061e045400480b70152132c1f291630099) (ReplayFast.packedGroup 6 0x2b543e5883501b6133405c82930fe61fbc01890f5011602dc119836a805702fc01580db096102fe00491e5106a1f9c80a87d911be0f64367875880770b641ec87d8805700248f28835202a174401584e30eb2237c3ec402ba3ca01542dc86610012032c2e8865109c612fc41a87e7106e1fdc0b583928037138c3a540098196013425e80390076479441b88350fee405400487d70f7e142496f85310e6a150488188df0e8500260238039009a00ec3308055019605ac1be865100121d740a140098072013401d8055019605ac266801b0f0e002200dd1e5106a1f9c80a88370fee142c25885cd0b7a035c41e8b7911be0a442ac85570035002601c804d0076479441a87e7106e1fdc00481d50a620b1438040098072013401d91e5106a1f9c80a8055099a15642ab800904ca09ac401881f017e1c0200dc1911f0d002601c804d007615642db91e5106a1f9c330805500120c1c0b584cd003600ac38087f30fde3d140d68bb8805700e4026803b0a8e479441a87e7202a20dc330805500120c1c2e886b102d6133401587b111be42743d740cb89720152064c2f508b20282042c10503e6393c019406980d20324005810501860fec35d8047094a059c28d81370452009416a81c104b2458c7c2809f010a02dc0f081f523a20d3405e8399071e4a42064c01901860fec02384a50b6e0f4c037800310860c4428d8bb70a821b8432e803480d3004c0b74007800e01a2048c0070121021e003808680f3001c03c40c7800e0b7a062c0070721030e00381e88183001c15d40bd800e092205cc00710e102de003886c816b001c11540b3800e0aaa057c00710b902ae003883e814f001c41240a5800e2022051c0070cfd027e0038300813b001c2654095800e1be2049c0070d99020e003869e80ef001c3354075800e19a2035c0070cc5016600385d4809f001c2ca4019800e0164377804d0d4a1c8c38e804f00323edc41b883520421fd480a806b023600e488284ef0e3e43fc0888291058a237c2a088d9232a1bb2035c16f009f01643778007009a006438e87230d4a17447b58837106a1fd4801871f009e13bc0358038809f001c3918019009a1a9438e85d1009e3dac41b87f520061c7c3ad800f060e00bc13288010ab6065404f8faf0f4610547e083cb1c5101ae00386750e3a1c8c336804d0d7a01ac027883f003221441f683ef0cae13ec03a86ec80df001c001822a80d7013c3b04059809e1d84003871d0e46036c08d80470cae049c3d28feb1e6a1bb4252843a809f0164003804f0676004a02fc007096608ac082800b0c3e07240f9830103b60c4a02ec06f00b90156003804e808b001c2964019905e001c02f804f000e1c74391866d00be174400c84ef0b7201540268fa10d4a20dc022826503c61d6c2a082412452065451f871e80ab001c38e86ef10be024a00cc5710b920064377805503e609e493b90f3008e061c04d80990aba001c38e87230cda017c7d088330f9619543b081271e6a17f425285b080ab001c377871d0e4619b402f8fa110662b5414886a521ea01543b04019800e1c74391866d00be3e8441a90150b920a44026802f001e1a94183806b236644a4833809924362fc403b801903361c7c1a3908a80330af407580188027004c133405f800e017c0b7804d02c1017e003871d0e4619b402c876102061a942ec805f06f216bc0b7811b10c200e427781e30d92050441b8833008e048c3e585bf1052124202fc05f0226001c081816f09fe058202fc0070e3a1a942ec87230cda01643b081030d6213bc089816f023619744308651058a011c35e837d0b7e13f4101820109263d0c007802f051e15d427c862705c60b9c09480e70e3e1a5c248867d019e46ec3d180a280b305bc003811b0c3e218202ac383000e1c74295926e8067047407c4027858a199c0cd8922800f001c0704021a2c62dc4279401f82ba0b4a003c03300bd000e0018013000e13842654007804a001c010830500f600940038003247a244c0a18119003d008621e923d0385001e86080250006001c18380c5037a41bc140827f009e007c0a4847708f62d92003c0250006001c08f86ab060a013c00f81bd08ee020c0a4921b0182219c00a809c800f001c0638afa800f001c18e400d87a6011a003c0250216000c00389c51c6a36dc353804f1a96133402a4007804a000c006804f099a001c72082a31a49003635380271235001e0128003067a1cf438b80071b8602546ab40078546071400e8d6312b2126c3538d61009e003426c8d352436083c11c80068027029c35380031ea207a409686bb014e195c1fd847d002602ac14080210d32016427d80a5015d008605380ab0502009406e80a701560a040018f5103d204c409686bb07f6004c059838300420ebc1d8878f030102ce05580a70502000c7a881e9025a0fec23e847f00261aec01280b304aa060492a81df0bfa2d9406940b38156029c14080031ea207a409683fb00261aec0c080af8bd61e3a055c0a71ea2000c012801301560c0406e802500063d44009830103d24304350933908460a8c24640ab815a029e0018f51009d025e1da825681270bac27740698d9a19ac38e845900d1024604386cd08ae19ac034c6f900d2237a043c66b008e021c04886cd0966106c5b891630ca20c9432e8809077a16ec42b868c8123))) (q (q (ReplayFast.packedGroup 6 0xc082816f001602dc00680bd1f5e4a545f88175045d0036001816f00190046001801b002e05bc0048835202a20dc055804d007245fc94a80470022142c3ca81a708890046001837d009a2124008902102de010c2df86df0f621ff495581e1070e040c0a0401b8036006200bc7d70032005c00dc4a7008d005e001816f0e161f6402680390e0212c40218046802b0b840034013800609cc025826e801b001c3c181a70fb1002600387ff000e44443744007800605bc001800901a2001a004c003001200340dd806a801b000c0048103001a150400a9058801b004c006805903c6079c041804d00e9004e00180470036005c0068059012a034419d8019009e007c2eb8012803f000c0688019001a01642df84f9012a1fec3f890390025006e1be833b009d005e35a80ab0c3e01d200ac003001a016400480470b7e0c940058103012a044c068833b01760064055804f008a0f341be839b0f5a164c009c083009a282403a400d800600240818013001a0fe432e800b236a0964167822f0132062402e8471207a16c4197813b005203d407386430c7e448c04b8450801b000c009800900ee005400b8093001606c406883cd003209a400640178006002400a818507aa044408187330396076415683a50032165c07285fd010d005603b8009002e00541198006802f0054001806b0106175c04a819b00120a4433880130206029c04980390ca20b1403a800b01822b745be86b503d608bc16781c70a9a1dcc3b7845f02f6062402e875b0ece0fcc07f824716160ac2009c003001202542d685a50b5e07dc0f981f903ea020c32e801300e6005c03582d502de024c051843916ba15040148f8b0d1d005e001801300ee002408181f503e619742ba8047029e06140e880930366002c068828307560eb400c905d141e013a009c003001206ec001809503e6020c03580090b4a07dc32e80750b5e16b416a816f012610e401385410ede3e2c56a90d118d9002600180a5008e16ec0b780930c9e025433380130012002c08282c5002e08bc0bd8f850b2201ac08890db0a82464a00bc003012a00240b7803900ea0a540498013014a07cc0fa80830cde4a5403540138006004c068801902de0242009c003028a0026001816f002601dc04a8291014a016404982c50cce005c0ca82b70ee6408400490fe802f000c04a8093058a005c057804d01060a44337806b0222199c02c90db0a8243fc81088230a0d005e00180950126199c162829100b201943b587650a8215143b6806b034a065415b4013814a004c00a809500b2024c03287650eda237a009c013009e187c0574015800605ba009c003012a19c4329829109ee1acc1f7862d0eee237c0b78092801b116403c40098a821514881806a8007000c006804f0012004a006c003001a194c004807709ee005c04a8019008e0a444744009808e005c00c83d3001a000c3298015008a01b4004846f009e0df432b8677001e01f42a08fd9064a40f200ac003253a01b2006c00300da000c0528003009a020c004800f060e005402c81e3018e187c02785d30019005632a8571236624b40fb8099013646d42fe807312a200a2006c6f5003206340234003805e0034018801f000614242dc9317106e1fdc2e885f704ca1efc026801a8007011c103802b003e00c43a18815101e000c017931710721cdc3838835202a20dc3fb80150ba200241e9919f073e00d42a08363038e116c32b86af0fae19d41488fdf0aaa1cd413690ef02ae057c8f94035899a137426b815b094a02d2018c0130057002400a802f262e20dc3fb80470242467a00ac2bf003e4c5c41a9015002a1094015810f05221f5a015c015084a004e0098008802b0054015801f0ba2142400d8305001d005600f801500561f5a00ac66d005e4c5c41a9015106e1fdc00482d1057e007c2e8804707a6467c1cf854104c600ac3a189230cee440c0ca873500b6066c1c487bf0caa09ec00a858300f900ae0568008803f00c4015802f262e20dc3fb88c30f5a1f442e886b1006a19b401f87570eaa012402385b706fa0f4c185884b0486467c04483a1223623c41ad8109024a071c104801e8093018c004403f80620204004403591861f4401a87d8806300bc46187d1006200d68118046806300ac017875916d2011a017c02f001100ae004802b005f1bd400c402b80560df4023402ba62e20dc3fb800f0012195c015867708de01f42a0919f008d00ae01588c30f5a4c5c41b84cd001e0c1c01784830ba21ac404e806f17ea129483e804709e216dc1e983a1011e08b2015c4cd005e01342e8803f00561294037402b8e1641f43ac804d0f5d005e37a80088023186c046400980aa13340048011009a019a008c00900aa1334008803900cd00460048031009e020c0498059012a4b7c03580110ee6113404988df00ed00460048093012a4b7c03586670eb61fdc4008531032a150422685e300ee031429d83ef066a0124218400980aa00240158783002e004441986df15aa02fc09384968023022c004802b0f0620ec4188055099a005c41987cb15aa0a4c018874d024e205c1c6823306fe11740f881ef0f0a0fdc008846b0f8e014484e84bf006a037c79940bf9ea21d32045c00900561e0c2e8879503ce00c43a681271eca1ba2018cf5100a900ae02a8009017e00ac7a891e51066) (ReplayFast.packedGroup 5 0x2c00083090012269c0038305029204fc2598fc1008e003c7708ec31e0e355c6e181c5079e121a007c00d003200dc057887716d20bd2004c0030296001c0068001060a0c24004813f1f8201ec1298c0518220a8c5c84009800608fc89a872b1225001e0018019000205bc00581050072027c023811d24ee43340f9808f000e02c40198085031e3dbc32e81b103a20f3402083250012129c05c4009800605bc1ce87a71e720022003c003020a00040b78039013e433404d81f324ee08e41848047040e006400683050016095400e855d000e18e4051825301fa14cc0bb817f134e06c402980ff031e27e45d08a2f2182003a003c003000205bc01c809f020a07cc86680990aba49dc08e8239040e003418283090016001c9898135027628bc080831d01aa02d400985f90ebe063c393860701d22e42003ca6b00060004184814300320074082816f0072027c866809b04aa07cc93b811d0472011c10383050016068c12980fd0a66269c0eb80530a7e2e840038023031e37cc038852701fe003e18e85a1038a09c41e782231c95001e001800b00020c244d380b302de00e40828305003205e40d584fb15a2104c2bc834f007900060018011001a05bc000830f03b602d4002c4b301390006008800d013a030c001800d0022002c18981390226290c000807f000e009400780210cba00141d940018006001c006800b062600940b38011013a0e0c0078a43002a04e483781310042106c32e83bd051205a40718001047a05c41024015801a0044403809c800f0034008809d100e000c005831300220034007809d0272001c7738efd05463572003c00d00d2001a008c0a90006003c0088105001a05bc18791bb00ae07740ed92eb20de02d409d90cc8023000c00580110626003488c81d30006002c0088313001a056c0918eff05ea02bc0be85b48023000c006816f00160c3c008801504be17e408f80610a420dec1184015800600340b780191dfe032478f4011a37610f2006c33b000e000c0b78009106a40543f380170cda00343a680b9009a1efc3a781a7124603bc1ec400d800605bc00c800910661f2c00681230486011a006c00302de006400d870b00221e0c00b800910662b543e588350fce40543b48047209e090c30e862b07ee0fd40928191001a005400f91030a8200ea00fc003008e05bc00a85bf0032002441a90150f0620cc3e5904f0c3a1f9c3158191048604941fa83f70eae19b43b48837017a10ac0f2802d058a009c10582ae801b000c0b787830eae19b4082800d24ee05ec00f80bd004f0b1449182b1033200b200fc003020a49dc089867d1f5e06ec0d491d0801b)) (q (ReplayFast.packedGroup 1 0x17c439400780060064006816f000e002401b80af014216d444b82f48013002c004800700320034000830916f6390486091351bdd002e0018019001a) (ReplayFast.packedGroup 0 0x301a200340038005000605bc0068001061202d412f8007013a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27422 : (runProg 6 (evenMask 217) (s27422,get4 s27422 0) p27422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h26 h31 h47 h62 h64 h74 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27422 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),(R Z5427 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2121 121),Z6510,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2893 128),(R Z7364 u31 31),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4334 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1216 96),Z5581,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2293,(R (R Z6845 u47 47) u94 94),Z2293,Z2293⟩,⟨Z3052,(R Z7527 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z548 4),Z4676,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5835 u62 62),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7034 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3325,(R Z7746 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z887,(R Z5163 u62 62),Z887,Z887⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6110 u74 74),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2724 53),(R Z7192 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z5485 u91 91),Z1105,Z1105⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6622,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2920 57),(R Z7424 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z289 15),Z4408,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u26 Z1299 26),(R Z5689 u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2346,Z6913,Z2346,Z2346⟩,⟨Z3092,(R Z7599 u31 31),Z3092,Z3092⟩⟩,⟨⟨(R Z595 u74 74),Z4710,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u65 Z1700 65),(R Z5852 u62 62),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z7076 u74 74),Z2611,Z2611⟩,⟨Z3385,Z7801,Z3385,Z3385⟩⟩,⟨⟨Z941,(R Z5181 u62 62),Z941,Z941⟩,⟨Z1948,Z6214,Z1948,Z1948⟩,⟨(R u117 Z2743 117),(R Z7228 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4134,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1151 u31 31),(R (R Z5504 u62 62) u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2226,(R Z6734 u74 74),Z2226,Z2226⟩,⟨(R u121 Z2939 121),(R (R Z7450 u47 47) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4505 u62 62) u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u26 Z1396 26),(R (R Z5707 u62 62) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u103 Z2435 103),Z6942,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3209 u94 94),(R Z7648 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R Z4732 u62 62),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u103 Z1792 103),(R Z5869 u62 62),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2666,(R (R Z7109 u31 31) u74 74),Z2666,Z2666⟩,Z3472⟩,⟨⟨(R u4 Z984 4),(R Z5219 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2024 103),(R Z6314 u31 31),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2780 117),(R Z7252 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4186,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1181,Z5563,Z1181,Z1181⟩,⟨(R Z2264 u42 42),Z6795,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3000 57),(R Z7492 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4641 u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1473 u31 31),Z5815,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u128 Z2486 128),(R Z6999 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 Z3295 128),(R (R Z7694 u47 47) u94 94),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5110,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1837 4),(R Z6018 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2694,(R (R Z7149 u47 47) u74 74),Z2694,Z2694⟩,Z3548⟩,⟨⟨Z1023,Z5289,Z1023,Z1023⟩,⟨(R u103 Z2061 103),Z6394,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2843 117),Z7294,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,(R (R Z5445 u91 91) u102 102),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R (R Z6534 u31 31) u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2898,(R Z7385 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z218 65),(R Z4350 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1223 96),Z5585,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2316 u47 47),(R Z6884 u74 74),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7535 u31 31),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4682,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5839,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2582,(R Z7042 u74 74),Z2582,Z2582⟩,⟨Z3341,(R Z7757 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z903,Z5168,Z903,Z903⟩,⟨(R u117 Z1917 117),(R (R Z6130 u74 74) u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),Z7197,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R Z5490 u91 91),Z1118,Z1118⟩,⟨Z2198,Z6654,Z2198,Z2198⟩,⟨(R u57 Z2927 57),(R Z7431 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4415 u62 62),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u26 Z1305 26),(R Z5693 u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R (R Z2373 u14 14) u42 42) u62 62),Z6920,(R (R (R Z2373 u14 14) u42 42) u62 62),(R (R (R Z2373 u14 14) u42 42) u62 62)⟩,⟨(R u128 Z3096 128),(R Z7615 u47 47),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4715 u62 62),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1736 u42 42),Z5857,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,(R Z7083 u74 74),Z2635,Z2635⟩,⟨Z3417,(R Z7815 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z956,(R Z5185 u62 62),Z956,Z956⟩,⟨(R u103 Z2007 103),Z6234,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2748 117),Z7232,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4166,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1158,(R (R Z5508 u62 62) u91 91),Z1158,Z1158⟩,⟨Z2234,Z6752,Z2234,Z2234⟩,⟨(R u121 Z2944 121),(R Z7459 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4510 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1404,Z5796,Z1404,Z1404⟩,⟨(R u103 Z2444 103),Z6957,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7655 u31 31),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R Z5088 u91 91),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨Z1805,Z5954,Z1805,Z1805⟩,⟨Z2672,(R Z7123 u74 74),Z2672,Z2672⟩,Z3503⟩,⟨⟨(R u4 Z990 4),Z5226,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2028 103),Z6330,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2786 117),(R Z7259 u31 31),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4226,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1195,Z5568,Z1195,Z1195⟩,⟨(R Z2268 u42 42),(R Z6809 u31 31),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3010 57),(R Z7503 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4654,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1490,Z5820,Z1490,Z1490⟩,⟨(R u128 Z2492 128),(R Z7005 u31 31),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨(R u128 (R u96 Z3303 96) 128),(R (R Z7702 u31 31) u47 47),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨(R u78 Z799 78),Z5114,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1853 68),Z6042,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2701,(R (R Z7170 u47 47) u74 74),Z2701,Z2701⟩,Z3566⟩,⟨⟨(R u53 Z1036 53),Z5299,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2066 103),Z6442,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2847 117),(R Z7298 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R (R Z5451 u91 91) u102 102),Z1088,Z1088⟩,⟨(R u106 Z2173 106),(R (R Z6560 u47 47) u94 94),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u128 Z2902 128),(R Z7402 u31 31),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4362 u62 62) u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5677 u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2321 u47 47),(R (R Z6898 u47 47) u74 74),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3084 128),Z7567,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4690,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5843,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2600,(R Z7053 u74 74),Z2600,Z2600⟩,⟨Z3355,(R (R Z7766 u47 47) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R Z915 u90 90),Z5172,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1935,(R (R Z6160 u47 47) u74 74),Z1935,Z1935⟩,⟨(R u53 Z2735 53),Z7204,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3625⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1125,(R Z5495 u91 91),Z1125,Z1125⟩,⟨(R Z2215 u47 47),Z6682,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2931 121),Z7438,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4490 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1312 26),(R Z5697 u102 102),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u106 Z2380 106),Z6924,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7639,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4722 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 Z1752 106),Z5861,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2648,(R Z7089 u74 74),Z2648,Z2648⟩,⟨Z3441,(R Z7843 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R Z968 u91 91),Z5189,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2012 103),(R Z6284 u47 47),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2752 117),(R Z7238 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4175,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1167,(R Z5529 u102 102),Z1167,Z1167⟩,⟨Z2239,(R Z6770 u31 31),Z2239,Z2239⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7468,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4606,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1438 96),(R Z5805 u62 62),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2467,(R Z6973 u31 31),Z2467,Z2467⟩,⟨(R u128 Z3243 128),Z7668,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u15 Z716 15),(R Z5096 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1822 4),Z5974,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,(R (R Z7131 u74 74) u94 94),Z2678,Z2678⟩,Z3530⟩,⟨⟨(R u68 Z1006 68),Z5232,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2042,Z6354,Z2042,Z2042⟩,⟨(R u53 Z2808 53),(R Z7263 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4238,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1205,Z5573,Z1205,Z1205⟩,⟨(R u106 Z2272 106),Z6823,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3015 57),(R Z7513 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4661,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1498 u94 94),Z5825,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2498,Z7018,Z2498,Z2498⟩,⟨(R u128 Z3307 128),(R Z7715 u47 47),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5134 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),Z6058,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2707,Z7177,Z2707,Z2707⟩,Z3575⟩,⟨⟨(R u53 Z1043 53),(R Z5305 u62 62),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2097 57),(R Z6456 u94 94),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2878,(R Z7323 u31 31),Z2878,Z2878⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R Z5478 u91 91),Z1098,Z1098⟩,⟨(R u106 Z2183 106),(R (R Z6592 u31 31) u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2908,Z7412,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z262 78),(R Z4376 u102 102),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1280 121),(R Z5684 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,⟨Z3088,(R Z7585 u47 47),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z581 68),Z4700,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1680,(R Z5848 u62 62),Z1680,Z1680⟩,⟨Z2607,(R Z7071 u74 74),Z2607,Z2607⟩,⟨Z3375,(R (R Z7784 u31 31) u47 47),Z3375,Z3375⟩⟩,⟨⟨Z932,Z5177,Z932,Z932⟩,⟨Z1944,Z6190,Z1944,Z1944⟩,⟨(R u117 Z2739 117),Z7213,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3885,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R Z5499 u91 91),Z1129,Z1129⟩,⟨Z2222,(R Z6722 u31 31),Z2222,Z2222⟩,⟨(R u121 Z2935 121),(R (R Z7444 u31 31) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4501 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1364 u31 31),(R (R Z5703 u62 62) u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6935,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7644 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4726,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1787 u39 39),Z5865,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2661,(R (R Z7098 u31 31) u74 74),Z2661,Z2661⟩,Z3467⟩,⟨⟨(R u4 Z976 4),(R Z5208 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2018 103),Z6301,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2757 53),(R (R Z7248 u31 31) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4181 u62 62),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,Z5555,Z1177,Z1177⟩,⟨Z2248,Z6785,Z2248,Z2248⟩,⟨(R u121 Z2977 121),(R Z7480 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4618,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u31 31),Z5811,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6983 u31 31),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u128 Z3247 128),(R Z7679 u47 47),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R Z5101 u91 91),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u4 Z1831 4),(R Z5994 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2684,(R (R Z7135 u74 74) u94 94),Z2684,Z2684⟩,Z3538⟩,⟨⟨(R u68 Z1013 68),(R (R Z5256 u62 62) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2047,Z6374,Z2047,Z2047⟩,⟨(R u53 Z2821 53),(R Z7280 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z4247 u62 62),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u96 Z1210 96),Z5577,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2280 106),Z6833,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3036 121),Z7520,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4665 u62 62),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1581 96),(R Z5830 u62 62),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7025,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u128 Z3311 128),(R Z7724 u47 47),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨(R u65 Z854 65),Z5158,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z6090 u47 47),Z1871,Z1871⟩,⟨Z2716,(R Z7185 u47 47),Z2716,Z2716⟩,Z3583⟩,⟨⟨(R u117 Z1059 117),Z5311,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6486,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2884 u64 64),(R Z7344 u31 31),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1069 117),(R Z5428 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z6514,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2894 128),(R Z7365 u31 31),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4338 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1217 96),(R Z5582 u62 62),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2295,(R Z6846 u94 94),Z2295,Z2295⟩,⟨Z3068,(R (R Z7528 u47 47) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z551 4),Z4678,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1638 96),Z5836,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2560,(R Z7037 u74 74),Z2560,Z2560⟩,⟨Z3327,(R Z7754 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z891,Z5164,Z891,Z891⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6114 u74 74),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2725 53),(R Z7193 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R (R Z5486 u62 62) u91 91),Z1108,Z1108⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6630,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2921 57),(R Z7425 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z304 u39 39),Z4409,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u26 Z1300 26),(R Z5690 u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2347,(R Z6914 u47 47),Z2347,Z2347⟩,⟨Z3093,(R Z7601 u31 31),Z3093,Z3093⟩⟩,⟨⟨Z599,Z4712,Z599,Z599⟩,⟨Z1706,Z5853,Z1706,Z1706⟩,⟨Z2613,(R Z7077 u74 74),Z2613,Z2613⟩,⟨Z3412,Z7803,Z3412,Z3412⟩⟩,⟨⟨Z944,Z5182,Z944,Z944⟩,⟨Z1950,(R Z6222 u47 47),Z1950,Z1950⟩,⟨(R u117 Z2744 117),(R Z7229 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4143 u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1153 u31 31),(R Z5505 u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2228,(R Z6740 u74 74),Z2228,Z2228⟩,⟨(R u121 Z2941 121),(R Z7455 u31 31),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4506 u62 62) u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u26 Z1397 26),Z5790,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u103 Z2438 103),(R Z6943 u47 47),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3211,(R (R Z7649 u47 47) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z5067,(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u103 Z1796 103),Z5870,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2667,(R (R Z7115 u47 47) u74 74),Z2667,Z2667⟩,Z3491⟩,⟨⟨(R u4 Z986 4),(R (R Z5220 u62 62) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2025 103),Z6318,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2781 117),(R (R Z7254 u47 47) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4206 u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,(R Z5564 u62 62),Z1182,Z1182⟩,⟨(R Z2265 u42 42),(R Z6796 u94 94),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3001 57),Z7499,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4642 u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z5816 u62 62),Z1484,Z1484⟩,⟨Z2487,(R Z7002 u31 31),Z2487,Z2487⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7695 u94 94),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5111,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1838 4),Z6022,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2697,(R (R Z7160 u47 47) u74 74),Z2697,Z2697⟩,Z3550⟩,⟨⟨(R u53 Z1027 53),(R Z5290 u62 62),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2062 103),Z6406,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7295,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1081,(R (R Z5447 u91 91) u102 102),Z1081,Z1081⟩,⟨(R u106 Z2163 106),(R Z6538 u94 94),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u128 Z2899 128),Z7399,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4352 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1226 96),(R Z5586 u62 62),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2318 u47 47),(R Z6885 u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3075 u64 64),(R (R Z7536 u31 31) u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4683,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1649 96),Z5840,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2585,(R (R Z7043 u74 74) u94 94),Z2585,Z2585⟩,⟨Z3351,(R Z7759 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z911 u90 90),Z5169,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1926,(R Z6138 u74 74),Z1926,Z1926⟩,⟨(R u53 Z2729 53),Z7198,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3604⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3868,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1121,(R Z5491 u91 91),Z1121,Z1121⟩,⟨(R Z2210 u47 47),(R Z6662 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2928 57),Z7432,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,(R Z4416 u62 62),Z334,Z334⟩,⟨(R u26 Z1307 26),(R Z5694 u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u62 62),Z6921,(R (R (R Z2374 u14 14) u42 42) u62 62),(R (R (R Z2374 u14 14) u42 42) u62 62)⟩,⟨(R u128 Z3097 128),(R Z7620 u47 47),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4716 u62 62),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1738 u42 42),(R Z5858 u62 62),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2639,(R Z7084 u74 74),Z2639,Z2639⟩,⟨Z3420,(R Z7834 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R Z964 u91 91),Z5186,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2008 103),Z6250,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2749 117),Z7233,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4167,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,(R Z5526 u102 102),Z1161,Z1161⟩,⟨Z2236,(R Z6754 u94 94),Z2236,Z2236⟩,⟨(R u121 Z2945 121),Z7461,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4594,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u26 Z1409 26),Z5798,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2450 u79 79),(R Z6962 u31 31),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7656 u31 31),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5090 u91 91) u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z1808 103),(R Z5958 u74 74),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2673,(R (R Z7125 u47 47) u74 74),Z2673,Z2673⟩,Z3505⟩,⟨⟨(R u68 Z999 68),Z5228,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2029 103),(R Z6340 u47 47),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2788 117),(R Z7260 u31 31),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4228,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1198,Z5569,Z1198,Z1198⟩,⟨(R u106 Z2269 106),Z6818,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3011 57),(R Z7509 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,Z4656,Z493,Z493⟩,⟨(R Z1495 u94 94),(R Z5821 u62 62),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u128 Z2494 128),(R (R Z7006 u31 31) u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨(R u128 Z3304 128),Z7706,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5130 u102 102),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1854 68),Z6046,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2703,Z7174,Z2703,Z2703⟩,Z3568⟩,⟨⟨(R u53 Z1038 53),(R Z5301 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2082 u102 102),Z6450,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7303,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1090,(R (R (R Z5452 u62 62) u91 91) u102 102),Z1090,Z1090⟩,⟨(R u106 Z2174 106),(R Z6562 u94 94),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u128 Z2903 128),Z7403,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4363 u62 62) u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5678 u62 62) u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2322,(R Z6899 u74 74),Z2322,Z2322⟩,⟨(R u128 Z3085 128),(R Z7568 u94 94),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4692,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5844,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2601,(R (R Z7065 u47 47) u74 74),Z2601,Z2601⟩,⟨Z3357,(R (R Z7779 u31 31) u47 47),Z3357,Z3357⟩⟩,⟨⟨(R Z916 u90 90),Z5174,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1937,(R Z6162 u74 74),Z1937,Z1937⟩,⟨(R u53 Z2736 53),(R Z7205 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1126 u94 94),(R Z5496 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2216,(R Z6702 u47 47),Z2216,Z2216⟩,⟨(R u121 Z2932 121),Z7439,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4491 u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u26 Z1313 26),(R Z5699 u102 102),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6929 u47 47),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7640 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4723 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1761 u102 102),(R Z5862 u62 62),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2649,(R Z7091 u74 74),Z2649,Z2649⟩,⟨Z3462,(R Z7846 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R Z969 u91 91),(R Z5190 u62 62),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2013 103),Z6286,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2753,(R Z7239 u31 31),Z2753,Z2753⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4177,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1169,(R (R Z5530 u62 62) u102 102),Z1169,Z1169⟩,⟨Z2240,Z6779,Z2240,Z2240⟩,⟨(R u57 (R u26 Z2955 26) 57),Z7472,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨Z384,Z4610,Z384,Z384⟩,⟨(R u96 Z1439 96),Z5806,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2469,Z6976,Z2469,Z2469⟩,⟨(R u128 Z3244 128),Z7673,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5098 u91 91),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u4 Z1825 4),Z5982,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2679,(R (R Z7132 u74 74) u94 94),Z2679,Z2679⟩,Z3531⟩,⟨⟨(R u68 Z1008 68),(R Z5233 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2044,Z6358,Z2044,Z2044⟩,⟨(R u53 Z2810 53),(R Z7269 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4242,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1206 u32 32),Z5574,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2276,Z6824,Z2276,Z2276⟩,⟨(R u121 Z3026 121),Z7514,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z517,Z4662,Z517,Z517⟩,⟨Z1499,(R Z5826 u62 62),Z1499,Z1499⟩,⟨(R u128 Z2499 128),Z7020,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7719,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5135 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),Z6074,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2713,(R Z7178 u94 94),Z2713,Z2713⟩,Z3577⟩,⟨⟨(R u117 Z1053 117),Z5307,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2099 57),Z6470,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2880 u64 64),(R Z7333 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1099,(R (R Z5479 u62 62) u91 91),Z1099,Z1099⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6594 u31 31),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2916 57),(R Z7414 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z268 78),Z4386,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5685 u62 62) u102 102),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2342,(R Z6907 u94 94),Z2342,Z2342⟩,⟨(R u128 Z3089 128),Z7586,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4702 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),Z5849,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R (R Z7072 u74 74) u94 94),Z2608,Z2608⟩,⟨Z3376,(R Z7785 u31 31),Z3376,Z3376⟩⟩,⟨⟨Z935,Z5178,Z935,Z935⟩,⟨Z1945,(R Z6197 u31 31),Z1945,Z1945⟩,⟨(R u117 Z2740 117),(R Z7218 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3886,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,(R Z5500 u91 91),Z1130,Z1130⟩,⟨Z2223,Z6725,Z2223,Z2223⟩,⟨(R u121 Z2936 121),(R Z7447 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4502 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1366 u31 31),(R Z5704 u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6936 u94 94),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7645 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4729 u62 62),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1788 u39 39),(R Z5866 u62 62),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2662,(R (R Z7104 u47 47) u74 74),Z2662,Z2662⟩,Z3469⟩,⟨⟨(R u4 Z978 4),(R Z5213 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2021 103),Z6302,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2759 53),(R Z7249 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4182 u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,Z5556,Z1178,Z1178⟩,⟨Z2249,Z6787,Z2249,Z2249⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7483 u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4622,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1470 u31 31),(R Z5812 u62 62),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6989 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3256,(R Z7682 u47 47),Z3256,Z3256⟩⟩,⟨⟨Z758,(R Z5103 u102 102),Z758,Z758⟩,⟨(R u4 Z1833 4),Z6002,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,(R (R Z7139 u31 31) u74 74),Z2690,Z2690⟩,Z3540⟩,⟨⟨(R u68 Z1015 68),Z5282,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2050,Z6378,Z2050,Z2050⟩,⟨(R u117 Z2833 117),(R Z7284 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4248 u62 62),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1211,Z5578,Z1211,Z1211⟩,⟨(R u106 Z2281 106),Z6835,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3037 121),(R (R Z7522 u31 31) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4666 u62 62),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1583 96),Z5832,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7029,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,(R Z7730 u47 47),Z3317,Z3317⟩⟩,⟨⟨Z864,Z5159,Z864,Z864⟩,⟨(R u53 Z1877 53),(R Z6092 u47 47),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2717,Z7189,Z2717,Z2717⟩,Z3585⟩,⟨⟨(R u117 Z1062 117),(R Z5312 u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6494 u94 94),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2885 u64 64),(R Z7350 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1070,(R (R Z5429 u62 62) u91 91),Z1070,Z1070⟩,⟨(R u121 Z2125 121),(R Z6524 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2896 128),(R (R Z7367 u31 31) u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4342 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1219 96),Z5583,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2300,(R Z6850 u31 31),Z2300,Z2300⟩,⟨Z3072,(R Z7529 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z554 4),Z4679,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5837 u62 62),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2576,(R Z7038 u74 74),Z2576,Z2576⟩,⟨Z3331,(R Z7755 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z894,Z5165,Z894,Z894⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6122 u74 74),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2726 53),Z7194,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R Z5487 u91 91),Z1114,Z1114⟩,⟨Z2189,Z6634,Z2189,Z2189⟩,⟨(R u57 Z2922 57),Z7428,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4413 u62 62),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u26 Z1301 26),(R (R Z5691 u62 62) u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2348,Z6915,Z2348,Z2348⟩,⟨Z3094,(R (R Z7602 u31 31) u47 47),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z614 15),(R Z4713 u62 62),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1712,Z5854,Z1712,Z1712⟩,⟨Z2623,(R (R Z7079 u47 47) u74 74),Z2623,Z2623⟩,⟨Z3413,Z7806,Z3413,Z3413⟩⟩,⟨⟨Z947,Z5183,Z947,Z947⟩,⟨(R u103 Z2004 103),(R Z6224 u47 47),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2745 117),Z7230,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4162,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1154 u31 31),(R (R Z5506 u62 62) u91 91),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2232,(R (R Z6745 u47 47) u74 74),Z2232,Z2232⟩,⟨(R u121 Z2942 121),(R Z7457 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4507 u62 62) u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u26 Z1398 26),Z5792,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2439,Z6948,Z2439,Z2439⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7650 u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5069,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u103 Z1802 103),(R Z5871 u62 62),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2668,(R (R Z7119 u31 31) u74 74),Z2668,Z2668⟩,Z3493⟩,⟨⟨(R u4 Z987 4),(R Z5221 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2026 103),Z6322,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2783 117),(R Z7255 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4218,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1186,Z5566,Z1186,Z1186⟩,⟨(R Z2266 u42 42),(R Z6797 u31 31),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3002 57),Z7501,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4643 u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z5817,Z1485,Z1485⟩,⟨(R u128 Z2488 128),(R Z7003 u31 31),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7699 u31 31),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u78 Z797 78),Z5112,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1848 68),Z6034,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2698,(R Z7161 u74 74),Z2698,Z2698⟩,Z3563⟩,⟨⟨(R u53 Z1030 53),Z5295,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u103 Z2064 103),Z6422,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2845 117),Z7296,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R (R Z5448 u91 91) u102 102),Z1082,Z1082⟩,⟨(R u106 Z2164 106),(R Z6546 u94 94),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 Z2900 128),Z7400,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z225,(R Z4354 u91 91),Z225,Z225⟩,⟨(R u96 Z1228 96),(R Z5674 u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2319 u47 47),(R Z6886 u74 74),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3076,(R Z7537 u31 31),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z561 4),(R Z4686 u62 62),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5841 u62 62),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2598,(R (R Z7044 u31 31) u74 74),Z2598,Z2598⟩,⟨Z3352,(R (R Z7760 u47 47) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z913,(R Z5170 u62 62),Z913,Z913⟩,⟨Z1931,(R Z6146 u74 74),Z1931,Z1931⟩,⟨(R u53 Z2731 53),(R Z7199 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1123 u94 94),(R (R Z5492 u62 62) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2212 u47 47),Z6666,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2929 57),(R Z7434 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4486 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u26 Z1310 26),(R Z5695 u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u106 Z2375 106),(R Z6922 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3098,(R Z7633 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z632 78),Z4718,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u106 Z1740 106),Z5859,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2646,(R (R Z7086 u31 31) u74 74),Z2646,Z2646⟩,⟨Z3422,Z7835,Z3422,Z3422⟩⟩,⟨⟨Z966,Z5187,Z966,Z966⟩,⟨(R u103 Z2010 103),Z6270,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2750 117),(R Z7235 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4168,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1163,(R Z5527 u102 102),Z1163,Z1163⟩,⟨Z2237,(R Z6755 u31 31),Z2237,Z2237⟩,⟨Z2946,Z7462,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z373 68),Z4600,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u26 Z1410 26),Z5799,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2454,(R Z6968 u47 47),Z2454,Z2454⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7657 u31 31) u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u15 Z707 15),(R Z5094 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1815,Z5962,Z1815,Z1815⟩,⟨Z2674,(R Z7126 u74 74),Z2674,Z2674⟩,Z3506⟩,⟨⟨(R u68 Z1002 68),Z5230,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,Z6342,Z2030,Z2030⟩,⟨(R Z2805 u102 102),(R Z7261 u31 31),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4230,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R Z5570 u62 62),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2270 106),(R Z6819 u94 94),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3012 57),Z7510,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4658,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1496 u94 94),Z5823,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u128 Z2496 128),(R Z7007 u31 31),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7708,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5131 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),Z6050,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2704,Z7175,Z2704,Z2704⟩,Z3572⟩,⟨⟨(R u53 Z1039 53),Z5302,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2083,(R Z6453 u94 94),Z2083,Z2083⟩,⟨Z2859,(R Z7304 u47 47),Z2859,Z2859⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,(R (R Z5453 u91 91) u102 102),Z1093,Z1093⟩,⟨(R u106 Z2176 106),(R Z6570 u31 31),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2904,Z7409,Z2904,Z2904⟩⟩,⟨⟨Z251,(R (R Z4364 u62 62) u91 91),Z251,Z251⟩,⟨(R u57 Z1248 57),(R Z5679 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,Z6903,Z2325,Z2325⟩,⟨Z3086,(R Z7575 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z577 68),Z4696,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),(R Z5845 u62 62),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z7068 u74 74),Z2602,Z2602⟩,⟨Z3359,(R Z7782 u31 31),Z3359,Z3359⟩⟩,⟨⟨Z917,Z5175,Z917,Z917⟩,⟨Z1939,Z6170,Z1939,Z1939⟩,⟨(R u117 Z2737 117),(R Z7206 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3883,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1127 u94 94),(R (R Z5497 u62 62) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2220,Z6716,Z2220,Z2220⟩,⟨(R u121 Z2933 121),(R Z7441 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4498 u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,(R (R Z5700 u62 62) u102 102),Z1349,Z1349⟩,⟨(R u78 Z2384 78),Z6933,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7641,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4724 u62 62),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨Z2658,(R (R Z7092 u47 47) u74 74),Z2658,Z2658⟩,Z3463⟩,⟨⟨Z970,Z5191,Z970,Z970⟩,⟨(R u103 Z2014 103),Z6294,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2754 53),Z7243,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4178,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1172,(R Z5531 u102 102),Z1172,Z1172⟩,⟨Z2241,Z6781,Z2241,Z2241⟩,⟨(R u121 Z2974 121),(R Z7476 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z387,(R Z4614 u62 62),Z387,Z387⟩,⟨(R (R Z1444 u90 90) u91 91),Z5807,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2472,Z6977,Z2472,Z2472⟩,⟨(R u128 Z3245 128),(R Z7675 u47 47),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5099 u91 91),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u4 Z1827 4),Z5986,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,(R (R Z7133 u74 74) u94 94),Z2680,Z2680⟩,Z3534⟩,⟨⟨(R u68 Z1010 68),Z5234,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2045,(R Z6362 u94 94),Z2045,Z2045⟩,⟨(R u53 Z2817 53),(R Z7275 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4245 u62 62),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1207 u32 32),(R Z5575 u62 62),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2278,(R Z6826 u47 47),Z2278,Z2278⟩,⟨(R u121 Z3027 121),Z7516,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z523,Z4663,Z523,Z523⟩,⟨(R u26 Z1505 26),Z5827,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2502,Z7023,Z2502,Z2502⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7720 u47 47),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5136 u62 62) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1863 68),Z6078,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2714,(R Z7179 u31 31),Z2714,Z2714⟩,Z3578⟩,⟨⟨(R u117 Z1056 117),(R Z5308 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2100 57),(R Z6481 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2881 u64 64),(R Z7334 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z5482 u91 91),Z1101,Z1101⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6602,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u57 Z2917 57),Z7421,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z277 u102 102),Z4398,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u26 Z1289 26),(R Z5686 u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2344,(R Z6908 u31 31),Z2344,Z2344⟩,⟨(R u128 Z3090 128),(R (R Z7588 u31 31) u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4704 u62 62),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1692 65),(R Z5850 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,(R (R Z7073 u31 31) u74 74),Z2609,Z2609⟩,⟨Z3380,(R Z7787 u31 31),Z3380,Z3380⟩⟩,⟨⟨Z938,Z5179,Z938,Z938⟩,⟨Z1946,Z6206,Z1946,Z1946⟩,⟨(R u117 Z2741 117),Z7220,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4122,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1132,(R (R Z5501 u62 62) u91 91),Z1132,Z1132⟩,⟨Z2224,Z6729,Z2224,Z2224⟩,⟨(R u121 Z2937 121),(R Z7448 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4503 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1367 u31 31),(R (R Z5705 u62 62) u102 102),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u103 Z2429 103),(R Z6937 u31 31),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7646 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4730 u62 62),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1789,Z5867,Z1789,Z1789⟩,⟨Z2663,(R Z7107 u74 74),Z2663,Z2663⟩,Z3470⟩,⟨⟨(R u4 Z980 4),(R Z5215 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2022 103),Z6306,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2760 53),(R Z7250 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4183 u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,(R Z5557 u62 62),Z1179,Z1179⟩,⟨Z2259,(R Z6790 u47 47),Z2259,Z2259⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7484,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4624,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u31 31),Z5813,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6992 u31 31) u94 94),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3263,(R (R Z7688 u31 31) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z765 15),Z5108,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1834 4),Z6006,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2691,(R (R Z7141 u31 31) u74 74),Z2691,Z2691⟩,Z3546⟩,⟨⟨(R u68 Z1016 68),(R Z5283 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2052 u39 39),Z6382,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7288,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4250,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1212,(R Z5579 u62 62),Z1212,Z1212⟩,⟨(R u106 Z2282 106),(R Z6836 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3039 121),(R Z7523 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4668 u62 62),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1588 96),(R Z5833 u62 62),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7031 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3319,(R (R Z7737 u31 31) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z879 26),Z5161,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u53 Z1879 53),Z6094,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2718,Z7190,Z2718,Z2718⟩,Z3589⟩,⟨⟨(R u117 Z1064 117),(R Z5424 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6502,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u128 Z2890 128),(R (R Z7353 u31 31) u94 94),(R u128 Z2890 128),(R u128 Z2890 128)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R Z5430 u91 91),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6526,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2897,(R Z7368 u31 31),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z214 65),(R Z4346 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1222 96),(R Z5584 u62 62),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2302,(R (R Z6853 u31 31) u47 47),Z2302,Z2302⟩,⟨(R Z3073 u64 64),(R Z7533 u31 31),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4681,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5838,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2581,(R Z7039 u74 74),Z2581,Z2581⟩,⟨Z3337,(R (R Z7756 u47 47) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z897,Z5166,Z897,Z897⟩,⟨(R u117 Z1914 117),(R Z6126 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2727 53),Z7196,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R Z5488 u91 91),Z1115,Z1115⟩,⟨Z2193,Z6646,Z2193,Z2193⟩,⟨(R u57 Z2926 57),Z7429,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4414 u62 62),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u26 Z1302 26),(R Z5692 u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2350,Z6919,Z2350,Z2350⟩,⟨(R u128 Z3095 128),(R Z7609 u47 47),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4714 u62 62),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1734 u42 42),(R Z5855 u62 62),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,(R Z7080 u74 74),Z2634,Z2634⟩,⟨Z3415,Z7810,Z3415,Z3415⟩⟩,⟨⟨Z950,Z5184,Z950,Z950⟩,⟨(R u103 Z2005 103),Z6226,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2747 117),Z7231,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4164,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1155 u31 31),(R Z5507 u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2233,Z6749,Z2233,Z2233⟩,⟨(R u121 Z2943 121),(R (R Z7458 u31 31) u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4508 u62 62) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1403,(R Z5794 u62 62),Z1403,Z1403⟩,⟨(R u103 Z2441 103),(R Z6950 u31 31),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7654 u31 31),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),(R Z5071 u62 62),(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u103 Z1803 103),(R Z5872 u62 62),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2671,(R Z7122 u74 74),Z2671,Z2671⟩,Z3495⟩,⟨⟨(R u4 Z989 4),(R Z5223 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2027 103),Z6326,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2784 117),(R Z7257 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4222,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1192,Z5567,Z1192,Z1192⟩,⟨Z2267,(R Z6803 u47 47),Z2267,Z2267⟩,⟨(R u57 Z3003 57),(R Z7502 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4644 u62 62),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1487,Z5819,Z1487,Z1487⟩,⟨(R u128 Z2490 128),(R Z7004 u31 31),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7701 u31 31),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5113 u62 62),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1851 68),Z6038,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2699,(R (R Z7164 u47 47) u74 74),Z2699,Z2699⟩,Z3564⟩,⟨⟨(R u53 Z1032 53),(R Z5296 u62 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2065 103),Z6426,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7297 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1087,(R (R Z5450 u91 91) u102 102),Z1087,Z1087⟩,⟨(R u106 Z2167 106),(R (R Z6558 u47 47) u94 94),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2901,(R Z7401 u94 94),Z2901,Z2901⟩⟩,⟨⟨Z228,(R (R Z4361 u62 62) u91 91),Z228,Z228⟩,⟨Z1231,(R Z5676 u102 102),Z1231,Z1231⟩,⟨Z2320,(R (R Z6892 u31 31) u74 74),Z2320,Z2320⟩,⟨(R u128 Z3083 128),(R Z7554 u47 47),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4688 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5842,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2599,(R (R Z7050 u47 47) u74 74),Z2599,Z2599⟩,⟨Z3353,(R Z7764 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R Z914 u90 90),Z5171,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1933,(R Z6150 u74 74),Z1933,Z1933⟩,⟨(R u53 Z2732 53),Z7200,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1124 u94 94),(R Z5493 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2214 u47 47),(R Z6678 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2930 121),(R Z7435 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4488 u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u26 Z1311 26),(R (R Z5696 u62 62) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u78 Z2378 78),(R Z6923 u31 31),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3102,Z7635,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z633 78),(R Z4721 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 Z1746 106),(R Z5860 u62 62),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2647,(R Z7087 u74 74),Z2647,Z2647⟩,⟨Z3427,(R Z7837 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R Z967 u91 91),(R Z5188 u62 62),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2011 103),Z6274,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2751 117),Z7236,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4174,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1165,(R Z5528 u102 102),Z1165,Z1165⟩,⟨Z2238,(R Z6761 u47 47),Z2238,Z2238⟩,⟨(R u57 Z2948 57),Z7466,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4604,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1419 u32 32),(R Z5800 u62 62),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2465,(R Z6972 u94 94),Z2465,Z2465⟩,⟨(R u128 Z3242 128),Z7667,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z5095 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1818,Z5970,Z1818,Z1818⟩,⟨Z2677,(R (R (R Z7128 u31 31) u74 74) u94 94),Z2677,Z2677⟩,Z3527⟩,⟨⟨(R u68 Z1004 68),Z5231,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2041,Z6350,Z2041,Z2041⟩,⟨(R u53 Z2807 53),(R (R Z7262 u31 31) u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4236,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1204 u32 32),Z5572,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u106 Z2271 106),(R Z6820 u31 31),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3014 57),(R Z7512 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4660,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1497 u94 94),Z5824,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u128 Z2497 128),Z7014,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7709 u47 47),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5132 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),Z6054,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2705,Z7176,Z2705,Z2705⟩,Z3574⟩,⟨⟨(R u53 Z1041 53),Z5303,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2095 57),(R Z6454 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2866,Z7309,Z2866,Z2866⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R Z5474 u91 91),Z1095,Z1095⟩,⟨(R u106 Z2179 106),(R (R Z6590 u31 31) u47 47),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u128 Z2905 128),Z7411,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4366 u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5681 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z6904,Z2334,Z2334⟩,⟨Z3087,Z7576,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z580 68),Z4699,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1668 1),Z5847,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2605,(R Z7070 u74 74),Z2605,Z2605⟩,⟨Z3373,(R Z7783 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z922,(R Z5176 u62 62),Z922,Z922⟩,⟨Z1942,Z6174,Z1942,Z1942⟩,⟨(R u117 Z2738 117),(R Z7212 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3884,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1128 u94 94),(R Z5498 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2221,Z6719,Z2221,Z2221⟩,⟨(R u121 Z2934 121),Z7442,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4499 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1363 u31 31),(R Z5702 u102 102),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u106 Z2386 106),Z6934,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7643 u31 31) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4725,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1773,(R Z5864 u62 62),Z1773,Z1773⟩,⟨Z2660,(R Z7093 u74 74),Z2660,Z2660⟩,Z3465⟩,⟨⟨(R u4 Z973 4),(R Z5192 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2016 103),Z6298,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2756 53),(R Z7245 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4179,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1176,Z5554,Z1176,Z1176⟩,⟨Z2242,(R Z6784 u31 31),Z2242,Z2242⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7477,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4616 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z5809 u62 62),Z1447,Z1447⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6979 u47 47),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u128 Z3246 128),Z7678,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R Z5100 u62 62) u91 91),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u4 Z1828 4),(R Z5990 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2683,(R (R (R Z7134 u47 47) u74 74) u94 94),Z2683,Z2683⟩,Z3536⟩,⟨⟨(R u68 Z1012 68),(R Z5255 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2046,(R Z6366 u31 31),Z2046,Z2046⟩,⟨(R u53 Z2819 53),Z7279,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4246 u62 62),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1208 u32 32),Z5576,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2279 106),Z6831,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3028 121),(R Z7519 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4664,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z5829,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7024 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7721,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5137 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),Z6082,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2715,Z7180,Z2715,Z2715⟩,Z3579⟩,⟨⟨(R u117 Z1058 117),(R Z5310 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2102 57),(R Z6482 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2883 u64 64),(R Z7340 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R Z5484 u91 91),Z1103,Z1103⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6606,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2918 57),Z7423,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z281,Z4406,Z281,Z281⟩,⟨(R u26 Z1294 26),(R Z5687 u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2345,Z6910,Z2345,Z2345⟩,⟨(R u128 Z3091 128),(R (R Z7594 u47 47) u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4708,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),Z5851,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,(R Z7074 u74 74),Z2610,Z2610⟩,⟨Z3382,(R (R Z7788 u31 31) u47 47),Z3382,Z3382⟩⟩,⟨⟨Z940,Z5180,Z940,Z940⟩,⟨Z1947,Z6210,Z1947,Z1947⟩,⟨(R u117 Z2742 117),(R Z7224 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4130 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R Z5503 u91 91),Z1135,Z1135⟩,⟨Z2225,(R Z6733 u74 74),Z2225,Z2225⟩,⟨(R u121 Z2938 121),(R Z7449 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4504 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1394,(R Z5706 u102 102),Z1394,Z1394⟩,⟨(R u103 Z2432 103),Z6940,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 Z3195 128),(R Z7647 u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R Z4731 u62 62),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R Z1790 u39 39),(R Z5868 u62 62),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2665,(R (R Z7108 u74 74) u94 94),Z2665,Z2665⟩,Z3471⟩,⟨⟨(R u4 Z982 4),(R Z5218 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2023 103),(R Z6310 u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2763 53),(R Z7251 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4184 u62 62),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1180,Z5561,Z1180,Z1180⟩,⟨(R Z2263 u42 42),Z6791,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2999,(R Z7486 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z427 65),Z4638,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1472,(R Z5814 u62 62),Z1472,Z1472⟩,⟨(R u128 Z2483 128),(R (R Z6998 u47 47) u94 94),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7691 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u15 Z767 15),Z5109,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1836 4),Z6010,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2693,(R (R (R Z7142 u31 31) u47 47) u74 74),Z2693,Z2693⟩,Z3547⟩,⟨⟨Z1018,Z5288,Z1018,Z1018⟩,⟨(R Z2055 u39 39),(R Z6390 u47 47),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2836 117),(R Z7290 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4322 u91 91) u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1213 96),Z5580,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2284 106),(R (R Z6839 u31 31) u94 94),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3050 u91 91),(R Z7525 u94 94),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z546,Z4670,Z546,Z546⟩,⟨Z1594,Z5834,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7032,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3323,(R (R (R Z7738 u31 31) u47 47) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z882 26),Z5162,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u53 Z1888 53),(R Z6102 u74 74),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2721 53),Z7191,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3591⟩,⟨⟨(R u117 Z1065 117),(R Z5425 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6506,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2891,(R Z7362 u31 31),Z2891,Z2891⟩,Z3808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27422 ok27422)
