import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s33282 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 7969822190140798730272) (lf 90117)) (node (lf 12416524455) (lf 1144016568389681180) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 981883680853508148) (lf 5973286983) (lf 5973286983)) (node (lf 128108541313192) (lf 6493992581253686394892) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9597722763) (lf 1105948) (lf 7010591507102250238000) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 139649654702126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107619411) (lf 1144031961552699446) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 6936768483318561112078) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 1008900880973791237) (lf 999917877820325958) (lf 12013756563)) (node (lf 31339772698647) (lf 123159932829786) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 116556286296142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9335178535360133824700) (lf 7969840197942238478356) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18143888236565) (lf 1144030862511161428) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 9298140892434703007788) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 120958628094008) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 6493974574551758274586) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3424615) (lf 990899680899006496) (lf 1204359)) (node (lf 11745468587) (lf 963886874261880860) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 98964100186164) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 999895883695128588) (lf 1958091) (lf 1958091))) (node (node (lf 81000833945388945089052676) (lf 11543830572) (lf 990906279042613296) (lf 81000833945388945089052676)) (node (lf 3288703017) (lf 14227767350) (lf 3288703017) (lf 3288703017)) (node (lf 64327403610133) (lf 981886979388588090) (lf 64327403610133) (lf 64327403610133)) (node (lf 2072821) (lf 6936651393026784149524) (lf 2072821) (lf 2072821))) (node (node (lf 954862087250813060) (lf 1035923580733145134) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11511308765289750265880) (lf 7895990184446622285868) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 8486511196778003169364) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3162371) (lf 1044957169273602068) (lf 3162371) (lf 3162371))) (node (node (lf 1297089471455658008) (lf 139646903238776) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1564849) (lf 9297969756748374245422) (lf 1564849) (lf 1564849)) (node (lf 15101305049) (lf 6936615359831718608908) (lf 15101305049) (lf 15101305049)) (node (lf 3178809) (lf 6936768489915630878746) (lf 3178809) (lf 3178809)))) (node (node (node (lf 122887) (lf 3359091) (lf 999895885305741348) (lf 122887)) (node (lf 90673421238059478307651620) (lf 1144037459110920220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 8265123228703135580212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909415) (lf 990896381021896716) (lf 909415) (lf 909415))) (node (node (lf 1140973581) (lf 638981) (lf 990906279579484216) (lf 1140973581)) (node (lf 12550824083) (lf 138550948364346) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771141) (lf 1135009369001230394) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 6789122476433113088020) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797333) (lf 116557158711350) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 963864884029079596) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558312547386998810) (lf 9372081014206750490710) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3260685) (lf 8560009908611962896406) (lf 3260685) (lf 3260685))) (node (node (lf 10773132748219717271556) (lf 16912449564) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13624729795) (lf 981880382318805038) (lf 13624729795) (lf 13624729795)) (node (lf 16443580581) (lf 999880490532110348) (lf 16443580581) (lf 16443580581)) (node (lf 3547567) (lf 990896381961420826) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3416479) (lf 7674674288259443916838) (lf 1384583)) (node (lf 6936768500368374268044) (lf 126455380754476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 139646433067062) (lf 6510223437) (lf 6510223437)) (node (lf 7047094321) (lf 990874390923231246) (lf 7047094321) (lf 7047094321))) (node (node (lf 14026940557) (lf 16912523388) (lf 999913479102660668) (lf 14026940557)) (node (lf 103916265447573) (lf 983118) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 1144031961552699468) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072827) (lf 8560036929110215540756) (lf 2072827) (lf 2072827))) (node (node (lf 7969822190145161576596) (lf 119855693643852) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661785629) (lf 1135001672419491884) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218709) (lf 120956211978260) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326231) (lf 999902481436082198) (lf 3326231) (lf 3326231))) (node (node (lf 1035920284480454790) (lf 98964099989532) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 47834057990211) (lf 9371900848231422787630) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805324288167) (lf 7010456379322219577356) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490125) (lf 6789149504627947126816) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 7231970441589584003104) (lf 155655)) (node (lf 15637749925) (lf 119852807847964) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 837768491838160948) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 999889286625263628) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 5100503047) (lf 7231970450385677025328) (lf 10403045515)) (node (lf 105015105872015) (lf 12080234548) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 1144034160575987766) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 7674674275065304383502) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 1135001673023848492) (lf 999917878491414608) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 139652607492186) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1008926169741606990) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141374) (lf 990896381558767636) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 33537051025429) (lf 117656670634070) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216672815) (lf 9371954890327439704108) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401054597152) (lf 120958896332860) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506477) (lf 7674566195271317061658) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3391851) (lf 8560181050895361425440) (lf 1335443)) (node (lf 11745452195) (lf 1135023662652096540) (lf 11745452195) (lf 11745452195)) (node (lf 5167996995) (lf 981883680853704756) (lf 5167996995) (lf 5167996995)) (node (lf 1126030764565676202) (lf 7674674273965792755724) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 94567664820356) (lf 11678048302) (lf 999917876343930928) (lf 94567664820356)) (node (lf 11879702673) (lf 15435874358) (lf 11879702673) (lf 11879702673)) (node (lf 102762974708232082422267924) (lf 8265096210403906191418) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007221) (lf 6493947549655459119124) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546404981246148614) (lf 1144009971924451374) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716906541208) (lf 9371729710346070769708) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764505) (lf 1144030862041350228) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326211) (lf 7010456384819777716246) (lf 3326211) (lf 3326211))) (node (node (lf 123156108083344) (lf 11677319196) (lf 123156108083344) (lf 123156108083344)) (node (lf 1548465) (lf 963865983540707374) (lf 1548465) (lf 1548465)) (node (lf 15101304993) (lf 5682263784414951669772) (lf 15101304993) (lf 15101304993)) (node (lf 3391803) (lf 990888685379911706) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3539315) (lf 999902482375606308) (lf 1171591)) (node (lf 97318390292645) (lf 139646433427484) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 1144013269855305780) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 990906276626694156) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 14228185172) (lf 122060556140600) (lf 2214731789)) (node (lf 33538930286629) (lf 14362001484) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206549) (lf 123151745400908) (lf 134705007206549) (lf 134705007206549)) (node (lf 139654554501334) (lf 7969714097152671875092) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 5972959257) (lf 139646903238710) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 9371783753541599313964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350171) (lf 1035947769116541018) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 7674593214670058078230) (lf 3260687) (lf 3260687))) (node (node (lf 12148121765) (lf 954857684640038940) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 1144009971320061998) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757942939812) (lf 6493929530858903093260) (lf 129757942939812) (lf 129757942939812)) (node (lf 3260741) (lf 7969930273233320935450) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384581) (lf 3539325) (lf 7674692302657953431590) (lf 1384581)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 8053702710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657384043480219696) (lf 6936669404126758780942) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7674638256168252850316) (lf 17046741118) (lf 122060556173372) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 119860995244116) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 1135026961187029068) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 7674638249566820237332) (lf 2072701) (lf 2072701))) (node (node (lf 50031738707987) (lf 138547391594572) (lf 50031738707987) (lf 50031738707987)) (node (lf 11658900734476825231388) (lf 954857687056285740) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 138553297944788) (lf 120957017284640) (lf 138553297944788) (lf 138553297944788)) (node (lf 3490077) (lf 990896381692985366) (lf 3490077) (lf 3490077))) (node (node (lf 2751782949) (lf 5234933788) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 9371909855430677545006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365787996358) (lf 999883789067042828) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3457359) (lf 8560036935707285307424) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 999902482107170848) (lf 286739)) (node (lf 3154485291) (lf 138546787221532) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 9297996781644673400884) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 7969741114352389636108) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 138546786828293) (lf 990895283926171696) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 123157382692916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 1144040757645852726) (lf 14698602707) (lf 14698602707)) (node (lf 1126035163149123762) (lf 990906276760911886) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 83418980732527781374738436) (lf 95666437537838) (lf 122060556402776) (lf 83418980732527781374738436)) (node (lf 31339772813353) (lf 139653010145376) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882121) (lf 1135030259721961550) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114783935) (lf 7969930269934786052116) (lf 17114783935) (lf 17114783935))) (node (node (lf 33537319477261) (lf 1008926172358901850) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114325179) (lf 9372080991117006307372) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 138003474792510) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260721) (lf 8560009910810986151962) (lf 3260721) (lf 3260721)))) (node (node (node (lf 106501) (lf 3285391) (lf 8560226086891635212320) (lf 106501)) (node (lf 12550758539) (lf 1135024762163740700) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 8043735278220454035508) (lf 14698504387) (lf 14698504387)) (node (lf 892973) (lf 7231970430594467725324) (lf 892973) (lf 892973))) (node (node (lf 81605370723237347941498886) (lf 442373) (lf 990895284463042616) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 12482871354) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 9371909862027747311674) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 7305604288900155785236) (lf 8121147495) (lf 8121147495))) (node (node (lf 963853893275631750) (lf 1008905279020367879) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576050203) (lf 7822230229749414133804) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265118743802991411352) (lf 9298140915524447191126) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3178761) (lf 8559982887014198624278) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 622620) (lf 12013838499) (lf 12013838499)) (node (lf 1515681) (lf 1135002771930923054) (lf 1515681) (lf 1515681)) (node (lf 8302034753247350751392) (lf 6493920523659648335884) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522875) (lf 7010609509406131847194) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335877) (lf 3424633) (lf 990906278237306916) (lf 335877)) (node (lf 103915728511141) (lf 11543167020) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920480632667160590) (lf 5235114038) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735087) (lf 5903624714399380570126) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436088337) (lf 14630838362) (lf 999903583497863228) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 983116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 963886874261880908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543863466164312) (lf 6493992585651732906004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393367) (lf 954865384510095418) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 981879282807177260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 9298194964217533874272) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 7674638250666331865110) (lf 3277077) (lf 3277077))) (node (node (lf 30239724199971) (lf 1144008871808172060) (lf 30239724199971) (lf 30239724199971)) (node (lf 11953868503918762827780) (lf 1008901980485697582) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 57731273252903) (lf 7674521151578461880332) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 990910675612794906) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646737) (lf 3441023) (lf 990896382766727206) (lf 1646737)) (node (lf 26941189349391) (lf 11677581358) (lf 26941189349391) (lf 26941189349391)) (node (lf 15034097808) (lf 981901273039798326) (lf 15034097808) (lf 15034097808)) (node (lf 958515) (lf 6789122473134578204686) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 810742499852582956) (lf 8560226103384309628990) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 138552693194836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 126451891093580) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065690684) (lf 7674674278363839266836) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 120409073868947) (lf 117656804573262) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399665325) (lf 8265105209906579554348) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862871) (lf 846773493613166640) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277089) (lf 990906277297782806) (lf 3277089) (lf 3277089))) (node (node (lf 3288670245) (lf 126450682740764) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 9298140893534214635566) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720617126) (lf 6789122472035066576908) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 7674638256163890004000) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 990896382364074016) (lf 1138821)) (node (lf 3154468899) (lf 126450682937372) (lf 3154468899) (lf 3154468899)) (node (lf 14027399365) (lf 963869282075770932) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 7010555458514021908492) (lf 1958125) (lf 1958125))) (node (node (lf 24740957921293) (lf 139646432673797) (lf 990896383437815856) (lf 24740957921293)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 981886979388571706) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 122060555796494) (lf 8121131061) (lf 8121131061))) (node (node (lf 810731505810817156) (lf 954858787440328750) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119913) (lf 16912449656) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769417) (lf 1144052852273938510) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089213) (lf 990910675210141716) (lf 2089213) (lf 2089213))) (node (node (lf 53328528777241) (lf 1144037459715145824) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564861) (lf 8043591159733843034158) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 120960775381080) (lf 15101321425) (lf 15101321425)) (node (lf 3424565) (lf 7969741122048971030554) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3457393) (lf 6789194542823244169252) (lf 1155205)) (node (lf 26941055082509) (lf 1135026961187029020) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 9371900851529957670964) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072813) (lf 999902480764993548) (lf 2072813) (lf 2072813))) (node (node (lf 79174434898054) (lf 12483354682) (lf 7969849224932702535736) (lf 79174434898054)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 8486511182484352008250) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 999883789603913748) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 5100716037) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 9297969755648862617644) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627771322520) (lf 9298194958719975735382) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293449) (lf 7010483406417541988374) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 14630469660) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 9297996778346138517550) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16443613417) (lf 7231790286609372577804) (lf 16443613417) (lf 16443613417)) (node (lf 3244351) (lf 999902481704517658) (lf 3244351) (lf 3244351)))) (node (node (node (lf 598057) (lf 3187075) (lf 990888686185218086) (lf 598057)) (node (lf 103915460010125) (lf 116559775957036) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 123151745384502) (lf 5436465225) (lf 5436465225)) (node (lf 17114718383) (lf 7010429358823966933006) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456911) (lf 1089656) (lf 999906882032795708) (lf 11879456911)) (node (lf 101716973740197) (lf 14362001486) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 116556286296140) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 6494001592850987663380) (lf 1024123) (lf 1024123))) (node (node (lf 14563877013) (lf 1144016568860000314) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860085) (lf 1135001672419475500) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 855760901658624012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 990893083158052886) (lf 3211543) (lf 3211543))) (node (node (lf 88859811084653856798556166) (lf 98961147199516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295834821) (lf 8043735274921919152174) (lf 14295834821) (lf 14295834821)) (node (lf 135805726957799) (lf 6125012663782550487052) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375437) (lf 7010501426313609642016) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7379454317793767374980) (lf 1105925) (lf 990910676418101286) (lf 7379454317793767374980)) (node (lf 34637770743847) (lf 123156980039726) (lf 34637770743847) (lf 34637770743847)) (node (lf 5839167571) (lf 1008923970718318646) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 7674593210272011567118) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 94566926106668) (lf 1044956072580546622) (lf 14161191059)) (node (lf 31339772796967) (lf 126458199326806) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976533143) (lf 139646433427532) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980484317) (lf 8560117993903508357140) (lf 16980484317) (lf 16980484317))) (node (node (lf 119859250946194) (lf 138547391594574) (lf 119859250946194) (lf 119859250946194)) (node (lf 16980091061) (lf 9371909854331165917228) (lf 16980091061) (lf 16980091061)) (node (lf 139653010940122) (lf 972874283179769904) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162407) (lf 999917874599100438) (lf 3162407) (lf 3162407))) (node (node (lf 7046832169) (lf 102259682131996) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575462789254) (lf 9371954891426951331886) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8121032777) (lf 7969714092754625363980) (lf 8121032777) (lf 8121032777)) (node (lf 3424599) (lf 8560081971703559094304) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 990893083829141536) (lf 155653)) (node (lf 15637749927) (lf 5235114012) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 1008905279020384308) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 6936714439023520940044) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 94566925828124) (lf 7674674293757002055728) (lf 10403029131)) (node (lf 97318524510351) (lf 12080037940) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839151171) (lf 1008926169741606966) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 7674638246268285353998) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 1008900883457245228) (lf 122060556255302) (lf 14161240211)) (node (lf 30239992635415) (lf 126458467762266) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 1144030862041055310) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 990895282047123476) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236557) (lf 1008923970718318597) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148527) (lf 9371927868729675431980) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556769360) (lf 936852083230507068) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391789) (lf 6789122479731647971354) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3457383) (lf 8560172043696106668064) (lf 1204363)) (node (lf 11611234467) (lf 1008922871206674460) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 1135006070465986612) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 8560081960708442816524) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 11677319173) (lf 999913478297354288) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 14362001462) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486623812) (lf 1008908577555464250) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549845) (lf 8559964871516177481748) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237015) (lf 95666438078510) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 8043564137036567134252) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297449857048) (lf 9371954912317672259668) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195139) (lf 5903651740395191353366) (lf 3195139) (lf 3195139))) (node (node (lf 1297089471455625232) (lf 139647037456504) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564833) (lf 9371756733043346669614) (lf 1564833) (lf 1564833)) (node (lf 123709890961569) (lf 7010402336126691033100) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211577) (lf 7010555466210603302938) (lf 3211577) (lf 3211577)))) (node (node (node (lf 188423) (lf 3391859) (lf 7674674287159932289060) (lf 188423)) (node (lf 90673421184014633310388236) (lf 1135033558256893980) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531386380) (lf 9298140896832749518900) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1040495) (lf 999903580276637708) (lf 1040495) (lf 1040495))) (node (node (lf 2214731791) (lf 1089614) (lf 999913478834225208) (lf 2214731791)) (node (lf 837768498751226002) (lf 139650460008506) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307415701) (lf 9372080998813587701818) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 6936696429023057936404) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410069) (lf 119855693643830) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 981879282806997036) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 8486511200076538052698) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162383) (lf 7674584207470803320854) (lf 3162383) (lf 3162383))) (node (node (lf 99517413499043) (lf 17046683676) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 1008901980485681198) (lf 14161600707) (lf 14161600707)) (node (lf 15637979301) (lf 8559955859918876213260) (lf 15637979301) (lf 15637979301)) (node (lf 3424579) (lf 990899680496353306) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1646727) (lf 3441021) (lf 990893084231794726) (lf 1646727)) (node (lf 8707709976289488486564) (lf 11543707692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448785) (lf 116553870327862) (lf 5436448785) (lf 5436448785)) (node (lf 1657385143260479568) (lf 999881590177972238) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11879587985) (lf 16912449543) (lf 8560226102284798001212) (lf 11879587985)) (node (lf 101716973625493) (lf 16912449614) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1008926169741606988) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2089211) (lf 6789194534027151147028) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 119855827861580) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 7896161321232462676012) (lf 68723570810925) (lf 68723570810925)) (node (lf 123160135155924) (lf 120956614631450) (lf 123160135155924) (lf 123160135155924)) (node (lf 3162395) (lf 8560136009401529499670) (lf 3162395) (lf 3162395))) (node (node (lf 1035923583082487942) (lf 1135006070465789980) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687948871) (lf 8043744282121173909550) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 7674539165976971395084) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359055) (lf 7010510433512864399392) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 7674692299359418548256) (lf 155659)) (node (lf 15637815465) (lf 123151745384476) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 837768491972378676) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 6789149493632830849036) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 116557158711324) (lf 7305757426680649449520) (lf 11476787339)) (node (lf 131403384938639) (lf 116560312827956) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 1035951066443415606) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 990895281644470286) (lf 2056403) (lf 2056403))) (node (node (lf 46731190542357) (lf 1144008872278605868) (lf 122060556337232) (lf 46731190542357)) (node (lf 93696104703966975552176150) (lf 126458870415456) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 1135026961187029070) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884832075838) (lf 999903580813508628) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 33537051025421) (lf 1135024762768031830) (lf 33537051025421) (lf 33537051025421)) (node (lf 1432213954964701230) (lf 9298194935630231552044) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123710025212121) (lf 138003474776124) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 7969714100451206758426) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3441003) (lf 7969930276531855818784) (lf 1597587)) (node (lf 12550791339) (lf 1144030862041055260) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 1008905279020580916) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 7969822179145682452492) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 12080685108) (lf 122060556075056) (lf 1171471)) (node (lf 11879686313) (lf 983094) (lf 11879686313) (lf 11879686313)) (node (lf 12544308434414017740820) (lf 954865383637680186) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443416757) (lf 6789095454835348815892) (lf 16443416757) (lf 16443416757))) (node (node (lf 10256777044238889312262) (lf 98964972601396) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1531963) (lf 6862999537914772619308) (lf 1531963) (lf 1531963)) (node (lf 123709622509769) (lf 9372081013107238862932) (lf 123709622509769) (lf 123709622509769)) (node (lf 3416479) (lf 7674539171474529533974) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 12080021532) (lf 2617548835) (lf 2617548835)) (node (lf 1548449) (lf 1008901980485500974) (lf 1548449) (lf 1548449)) (node (lf 15101272273) (lf 5903624713299868942348) (lf 15101272273) (lf 15101272273)) (node (lf 3440955) (lf 6936804518712649908250) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3252619) (lf 8560136017098110894116) (lf 1237127)) (node (lf 103915460059301) (lf 1144052852273938460) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920481182758551622) (lf 9372080995515052818484) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927759) (lf 990910674673270796) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 14362402902) (lf 7674701321951836094524) (lf 3288473613)) (node (lf 33538930286613) (lf 14630469708) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470204565) (lf 126450682937420) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440164409) (lf 990879888884105236) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5973155865) (lf 139647037456438) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029082) (lf 94563235102764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 9298194960918998990938) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326223) (lf 990883187553255446) (lf 3326223) (lf 3326223))) (node (node (lf 6641602578041397330052) (lf 1008900880973791260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 954858784151945262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134155989450916) (lf 6789077436038792790028) (lf 134155989450916) (lf 134155989450916)) (node (lf 3342661) (lf 990906277566218266) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3359103) (lf 999902482509824038) (lf 1646725)) (node (lf 8707709976289488437388) (lf 11677384750) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15034097864) (lf 138546787237942) (lf 15034097864) (lf 15034097864)) (node (lf 974965) (lf 7010456380421731205134) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 17046683655) (lf 1044956072446328892) (lf 1204243)) (node (lf 6936804533563976614036) (lf 123159530176596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653084887) (lf 1035951066443415628) (lf 135804653084887) (lf 135804653084887)) (node (lf 1711436586065756268) (lf 990888684977258516) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 50031738707979) (lf 139646903238732) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 9298113870836938735660) (lf 12685107381) (lf 12685107381)) (node (lf 138553499295956) (lf 138003474546720) (lf 138553499295956) (lf 138553499295956)) (node (lf 3178785) (lf 7969876227838769135638) (lf 3178785) (lf 3178785))) (node (node (lf 3288670247) (lf 117653515976732) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 8265123225404600696878) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365787996326) (lf 8559982881516640485388) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3178833) (lf 6789194540624220913696) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 8560136014899087638560) (lf 548883)) (node (lf 3020251171) (lf 139646433067036) (lf 3020251171) (lf 3020251171)) (node (lf 14027399367) (lf 9371783757939645825076) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 990883186882166796) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 138547391594524) (lf 999902483180912688) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 126455917625396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 139646433427510) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 8560226076996030562318) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 837765197128482862) (lf 127558248792168) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 15436021862) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769429) (lf 1144037459110920270) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114718431) (lf 990906277163565076) (lf 17114718431) (lf 17114718431))) (node (node (lf 33537050976269) (lf 119855693889626) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 6862999539014284247086) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 972891875365814352) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 6936714446720102334490) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3375473) (lf 990910676015448096) (lf 172037)) (node (lf 6862972516324592599178) (lf 1144031961552699420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 8265096207105371308084) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 7674692288364302270476) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593105863934074886) (lf 1089590) (lf 999902483717783608) (lf 9961593105863934074886)) (node (lf 3691421747) (lf 12482887738) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 8265123232001670463546) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 7674539170375017906196) (lf 8121147479) (lf 8121147479))) (node (node (lf 117657945956486) (lf 1135006071070359604) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550665770) (lf 7896017206044386557996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905638552) (lf 9371927891819419615318) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211529) (lf 6125039690877872898070) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 639004) (lf 11476983971) (lf 11476983971)) (node (lf 1450145) (lf 1144009971319881774) (lf 1450145) (lf 1450145)) (node (lf 843875) (lf 6789068428839538032652) (lf 843875) (lf 843875)) (node (lf 3277117) (lf 7674692296060883664922) (lf 3277117) (lf 3277117)))) (node (node (node (lf 335889) (lf 3449251) (lf 999913477492047908) (lf 335889)) (node (lf 97318390243469) (lf 102266124582956) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 116553870311478) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 6124985643284297842702) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219409) (lf 15033475168) (lf 8560145037491505184828) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 16912449612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 981901273039798348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466164280) (lf 6789140490831622602772) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877015) (lf 981886982274367546) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 1008900880974053420) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 1144037459111116896) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293461) (lf 990888685111476246) (lf 3293461) (lf 3293461))) (node (node (lf 56628540137507) (lf 1008901980485435420) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111478853827) (lf 1035923578652573742) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798918) (lf 7969669056758351577100) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 122060555894810) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384601) (lf 3473791) (lf 999903582021468198) (lf 1384601)) (node (lf 34637904994343) (lf 116559910174766) (lf 34637904994343) (lf 34637904994343)) (node (lf 123159329702032) (lf 1008922871206674486) (lf 123159329702032) (lf 123159329702032)) (node (lf 974947) (lf 7674566188674247294990) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 94566925910060) (lf 990910678028714046) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 139652204838996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1135033558256894028) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 7969822183543728963604) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 120409073868939) (lf 123154228576334) (lf 120409073868939) (lf 120409073868939)) (node (lf 139100906021045) (lf 8486466138791496826924) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612375) (lf 1130506872374657072) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195173) (lf 999913476552523798) (lf 3195173) (lf 3195173))) (node (node (lf 3825541157) (lf 8053506076) (lf 3825541157) (lf 3825541157)) (node (lf 963880284776317062) (lf 9371927869829187059758) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 6936696424625011425292) (lf 1908841) (lf 1908841)) (node (lf 3473749) (lf 7969786161343779700768) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 999903581618815008) (lf 1204357)) (node (lf 3959808043) (lf 8053702684) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 981883680853688372) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 7674638245168773726220) (lf 1941707) (lf 1941707))) (node (node (lf 42333143965709) (lf 139646903238684) (lf 999903582692556848) (lf 42333143965709)) (node (lf 3288719405) (lf 12482723894) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 1008908577555447866) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 1044957168870948878) (lf 8389566549) (lf 8389566549))) (node (node (lf 954846693886673028) (lf 963865986695086126) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279119897) (lf 17046683768) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769369) (lf 8486466160781729382484) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089185) (lf 999917874464882708) (lf 2089185) (lf 2089185))) (node (node (lf 53328528777233) (lf 1135033558995271782) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819308721) (lf 8264952088618760306734) (lf 12819308721) (lf 12819308721)) (node (lf 123710025113761) (lf 5903597691702104670220) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506485) (lf 990883187821690906) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1220741) (lf 3482023) (lf 6936768495413189017636) (lf 1220741)) (node (lf 33538393350157) (lf 1144034160575987740) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 8560136003903971360780) (lf 1941677) (lf 1941677))) (node (node (lf 95667176464518) (lf 622597) (lf 990896383974686776) (lf 95667176464518)) (node (lf 12148170915) (lf 123157785346106) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 9298167921729048674362) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800631) (lf 8559982885914686996500) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797335) (lf 8926101558) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 9371756731943835041836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 9371981935014948159574) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 7674566193072293806102) (lf 3326217) (lf 3326217))) (node (node (lf 29140078338083) (lf 15033171996) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 9371783754641110941742) (lf 13356277955) (lf 13356277955)) (node (lf 15906709701) (lf 7674512144379207122956) (lf 15906709701) (lf 15906709701)) (node (lf 3277119) (lf 8560136011600552755226) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760605869320014184452) (lf 3219847) (lf 999895885439959078) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223439) (lf 126450682921014) (lf 6510223439) (lf 6510223439)) (node (lf 139654017630382) (lf 990873291411587086) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14026940559) (lf 983047) (lf 999907981544439868) (lf 14026940559)) (node (lf 101716973740181) (lf 14630469710) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587207) (lf 1144030862041055308) (lf 48934106587207) (lf 48934106587207)) (node (lf 1040507) (lf 6936723450620822208532) (lf 1040507) (lf 1040507))) (node (node (lf 12416458905) (lf 8926117964) (lf 12416458905) (lf 12416458905)) (node (lf 33539064438813) (lf 1144008871808434220) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890978005) (lf 138003474382860) (lf 123709890978005) (lf 123709890978005)) (node (lf 3227927) (lf 999900282412793878) (lf 3227927) (lf 3227927))) (node (node (lf 127005338427555) (lf 98961281417244) (lf 127005338427555) (lf 127005338427555)) (node (lf 954873085387358340) (lf 8265096203806836424750) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407277777095) (lf 6493947545257412608012) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391821) (lf 7674584212968361459744) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1006739467) (lf 229381) (lf 999917875672842278) (lf 1006739467)) (node (lf 34637770743823) (lf 126455514972206) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107603027) (lf 1035945568885194806) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 990883187016384526) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 954857687928700972) (lf 990906280519008326) (lf 10403111059)) (node (lf 31339772796951) (lf 14362280022) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653068439) (lf 1144052852273938508) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980484285) (lf 7010609506107596963860) (lf 16980484285) (lf 16980484285))) (node (node (lf 119859250946186) (lf 139646903238734) (lf 119859250946186) (lf 119859250946186)) (node (lf 16980091053) (lf 8265123224305089069100) (lf 16980091053) (lf 16980091053)) (node (lf 139653010940118) (lf 138003474677808) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227943) (lf 8560262110191096102934) (lf 3227943) (lf 3227943))) (node (node (lf 7046897705) (lf 102259816349724) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1144009971320422446) (lf 1646665) (lf 1646665)) (node (lf 8121032745) (lf 990879888347234316) (lf 8121032745) (lf 8121032745)) (node (lf 3178841) (lf 6936804522011184791584) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 999900283083882528) (lf 548869)) (node (lf 11879653541) (lf 116553870311452) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1135006070465806388) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 7231862344203410636812) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 8925921308) (lf 8560118009296671146032) (lf 11476770955)) (node (lf 97318524477583) (lf 102266661453876) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586627) (lf 1035947767908483126) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 990888684574605326) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 1008900880973791239) (lf 1044957172629045318) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 14630715482) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1008923970718318670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884832141422) (lf 999902481301864468) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537319477275) (lf 1008923970718318599) (lf 33537319477275) (lf 33537319477275)) (node (lf 69823216705591) (lf 8486511174787770613804) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556769312) (lf 936852084841119804) (lf 193520556769312) (lf 193520556769312)) (node (lf 3440941) (lf 6936696432321592819738) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3211625) (lf 7674737335355692335136) (lf 1335435)) (node (lf 12550774955) (lf 1035944469373550620) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 1144013269854945332) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 6936804511016068513804) (lf 2056363) (lf 2056363))) (node (node (lf 79174300680324) (lf 11678031918) (lf 8560226095687728234544) (lf 79174300680324)) (node (lf 11879702701) (lf 14630469686) (lf 11879702701) (lf 11879702701)) (node (lf 12544182333624451366932) (lf 1135009369000886330) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980549813) (lf 5903651739295679725588) (lf 16980549813) (lf 16980549813))) (node (node (lf 10256632912558071889926) (lf 1135002772535476270) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416622761) (lf 8264925065921484406828) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509781) (lf 9371981933915436531796) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260675) (lf 6125012669280108625942) (lf 3260675) (lf 3260675))) (node (node (lf 10625756950164750401552) (lf 1144052852743716988) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685090977) (lf 95662612332590) (lf 12685090977) (lf 12685090977)) (node (lf 15101305041) (lf 7674485122781442850828) (lf 15101305041) (lf 15101305041)) (node (lf 3309881) (lf 7674638252865355120666) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3424627) (lf 7674692301558441803812) (lf 319495)) (node (lf 90673421238059478307651596) (lf 1144040757645852700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 8486511179185817124916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909391) (lf 990899679556829196) (lf 909391) (lf 909391))) (node (node (lf 3288473615) (lf 1105998) (lf 990910677626060856) (lf 3288473615)) (node (lf 1482805) (lf 639052) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 116553870327884) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783959) (lf 7010483405318030360596) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893717) (lf 8926462006) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 837764093791649836) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350227) (lf 9298167939321234718810) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211535) (lf 6494001593950499291158) (lf 3211535) (lf 3211535))) (node (node (lf 11611185315) (lf 810742494416699420) (lf 11611185315) (lf 11611185315)) (node (lf 945866985711370435) (lf 95665565302830) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 134156258181316) (lf 5903633720499123699724) (lf 134156258181316) (lf 134156258181316)) (node (lf 3178821) (lf 990900780007997466) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187973) (lf 3473789) (lf 8560118003799113007142) (lf 1187973)) (node (lf 8707655931444491223180) (lf 138550008840236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 119852807864374) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479536) (lf 5903651735997144842254) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14027071633) (lf 16912539772) (lf 990910677894496316) (lf 14027071633)) (node (lf 134702591025317) (lf 17046683726) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 1035947767908483148) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056411) (lf 6936768486617095995412) (lf 2056411) (lf 2056411))) (node (node (lf 32437539397643) (lf 123154228576332) (lf 32437539397643) (lf 32437539397643)) (node (lf 68723570810909) (lf 8043735273822407524396) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232520916) (lf 138003474497562) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3244315) (lf 7674701301061115166742) (lf 3244315) (lf 3244315))) (node (node (lf 1035923583015338118) (lf 1144013269854748700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 8265105211006091182126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 7969687071156861091852) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408207) (lf 7674593220167616217120) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 7969840204539308245024) (lf 286731)) (node (lf 15637881001) (lf 126450682920988) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 7822257255745224917044) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 6936723446222775697420) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 116553869918215) (lf 7674692308155511570480) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 117659824472116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916739) (lf 1135030259721961526) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 990896381156114446) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 1144008872412823596) (lf 1044956073788506192) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 15033368672) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 1144034160575987790) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783983) (lf 8560145015501272629268) (lf 17114783983) (lf 17114783983))) (node (node (lf 18143888187405) (lf 1135024762902249558) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432213954964668462) (lf 9371981911925203976236) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123710025212113) (lf 972881979761164350) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457327) (lf 990879889286758426) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3457387) (lf 990906277968871456) (lf 1597603)) (node (lf 11745452171) (lf 1008923970718318620) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 1135006070466002996) (lf 6107553867) (lf 6107553867)) (node (lf 1024109) (lf 990893082486964236) (lf 1024109) (lf 1024109))) (node (node (lf 9961448974183116652550) (lf 12080021511) (lf 7010609525898806263864) (lf 9961448974183116652550)) (node (lf 11879686289) (lf 16912449590) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486509076) (lf 9371900854828492554298) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023543) (lf 6936669407425293664276) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 981883683739484212) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638710399003) (lf 810742496027377708) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509721) (lf 8265123247394833252438) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 7969687076654419230742) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 442396) (lf 11208532131) (lf 11208532131)) (node (lf 12416589985) (lf 1035923578652377134) (lf 12416589985) (lf 12416589985)) (node (lf 15101272225) (lf 6051198665889813790732) (lf 15101272225) (lf 15101272225)) (node (lf 3473723) (lf 7674674281662374150170) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3375481) (lf 990896382632509476) (lf 1368199)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364581849158054887438) (lf 1008908577555300406) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927727) (lf 122060555780108) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 14630469637) (lf 7969849227131725791292) (lf 5435957261)) (node (lf 31339638464533) (lf 15033172044) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 8053702732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077785) (lf 999887088138846228) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268893333) (lf 102263507484730) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 954857684640301100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 1144034160576233562) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178773) (lf 8560036930209727168534) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 1035922479140667420) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 963865983540903982) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 134156257886372) (lf 6936651388628737638412) (lf 134156257886372) (lf 134156257886372)) (node (lf 3162439) (lf 999913476820959258) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3383707) (lf 7674701309857208188966) (lf 1253521)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 123159329702032) (lf 139646433083446) (lf 123159329702032) (lf 123159329702032)) (node (lf 958563) (lf 990876589946519566) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 17046757502) (lf 990906279982137406) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 126458065109076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1135030259721961548) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675347516) (lf 999895884231999508) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404224881745549475850) (lf 139647037456460) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107373) (lf 9371900847131911159852) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195735) (lf 936839988602601510) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 999907978994302998) (lf 3211553) (lf 3211553))) (node (node (lf 3825541159) (lf 119852807667740) (lf 3825541159) (lf 3825541159)) (node (lf 118210990497987) (lf 8486484154289517969454) (lf 118210990497987) (lf 118210990497987)) (node (lf 1071984270166769830) (lf 6125039685380314759180) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3375445) (lf 6936768493214165762080) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 7674701306558673305632) (lf 548899)) (node (lf 3959791659) (lf 119852807864348) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 98961281613876) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 6789194529629104635916) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 138546786828295) (lf 8560136023695180660784) (lf 1155085)) (node (lf 8781505959783715618958) (lf 12080578612) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1144052852273938486) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 990910674807488526) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980840616371656237060) (lf 95666437718062) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136297) (lf 138553901154406) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865737) (lf 138546787582030) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114587327) (lf 999913476418306068) (lf 17114587327) (lf 17114587327))) (node (node (lf 10478020865789331144716) (lf 1135026961187028997) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140200551866543) (lf 810743595673223214) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321433) (lf 120960238510160) (lf 15101321433) (lf 15101321433)) (node (lf 3375413) (lf 990882088310046746) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3408241) (lf 122060555943968) (lf 303109)) (node (lf 1417261) (lf 1008926169741606940) (lf 1417261) (lf 1417261)) (node (lf 119860392116362) (lf 954862085102796852) (lf 119860392116362) (lf 119860392116362)) (node (lf 8389500973) (lf 7969840193544191967244) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387275) (lf 442375) (lf 8560136028093227171896) (lf 96216999387275)) (node (lf 3959857203) (lf 116560715481146) (lf 3959857203) (lf 3959857203)) (node (lf 121510330785989) (lf 9298140900131284402234) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 7969687075554907602964) (lf 8121147447) (lf 8121147447))) (node (node (lf 117657878806662) (lf 1144013270325116980) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558541550665754) (lf 8043591158634331406380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 977398781112287384) (lf 8486511197877514797142) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227913) (lf 6493974572352735019030) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 14227767324) (lf 12013854883) (lf 12013854883)) (node (lf 855787295642878112) (lf 8264979110216524578862) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 811075) (lf 6936642381429482881036) (lf 811075) (lf 811075)) (node (lf 3309885) (lf 7969840201240773361690) (lf 3309885) (lf 3309885)))) (node (node (node (lf 335897) (lf 3473785) (lf 6789194543922755797030) (lf 335897)) (node (lf 130304007577765) (lf 11543347244) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412365) (lf 117653516156982) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 6493920524759159963662) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 15033491552) (lf 7674728343549600366652) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 17046683724) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002017000365523092) (lf 1008922871206674508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466033208) (lf 6936714443421567451156) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780629) (lf 102263507845178) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504365) (lf 1035922479140929580) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 1144052852273938552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326229) (lf 6936804516513626652694) (lf 3326229) (lf 3326229))) (node (node (lf 56628540203047) (lf 1035923578652311580) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495683) (lf 1135002771931119662) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798886) (lf 990874390789013516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 1044956070164627482) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646745) (lf 3506559) (lf 990906278371524646) (lf 1646745)) (node (lf 26941189316623) (lf 117659421818926) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159329702032) (lf 116556286296118) (lf 123159329702032) (lf 123159329702032)) (node (lf 974931) (lf 990879888481452046) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 837764097616855084) (lf 999917877283455038) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 119861129461846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631495) (lf 1144040757645852748) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549853) (lf 990893083023835156) (lf 16980549853) (lf 16980549853))) (node (node (lf 102264984453258) (lf 126452897726542) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100906021037) (lf 963864886311043116) (lf 139100906021037) (lf 139100906021037)) (node (lf 123160269373654) (lf 855780692867924016) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260709) (lf 8560226081394077073430) (lf 3260709) (lf 3260709))) (node (node (lf 7046766629) (lf 138546787041308) (lf 7046766629) (lf 7046766629)) (node (lf 1035937878814244998) (lf 8486511175887282241582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032807) (lf 7010483400919983849484) (lf 8121032807) (lf 8121032807)) (node (lf 3490133) (lf 990888685782564896) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7674728328156437577760) (lf 1335429)) (node (lf 3154468875) (lf 138546787237916) (lf 3154468875) (lf 3154468875)) (node (lf 15638012101) (lf 1008905279020564532) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 7969786150348663422988) (lf 1941675) (lf 1941675))) (node (node (lf 42334217805837) (lf 139646432673799) (lf 7674728336952530599984) (lf 42334217805837)) (node (lf 3288719401) (lf 622646) (lf 3288719401) (lf 3288719401)) (node (lf 48933972369429) (lf 1135009369000869946) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566517) (lf 5903633724897170210836) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 981880385204600878) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511025036863824265240) (lf 139654889193596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 9371909876321398472788) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072801) (lf 122060555845652) (lf 2072801) (lf 2072801))) (node (node (lf 1297054836503805968) (lf 138547391594616) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819308705) (lf 8486313017503677579310) (lf 12819308705) (lf 12819308705)) (node (lf 15101321377) (lf 6124958620587021942796) (lf 15101321377) (lf 15101321377)) (node (lf 3522869) (lf 8560036932408750424090) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1351813) (lf 3506545) (lf 7010555471708161441828) (lf 1351813)) (node (lf 33538124849165) (lf 1035951066443415580) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 9298122882434240004148) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484269) (lf 7674701295563557027852) (lf 16980484269) (lf 16980484269))) (node (node (lf 95667109314694) (lf 622599) (lf 990899682509619256) (lf 95667109314694)) (node (lf 12148170899) (lf 126456320278586) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 9371954898024021098554) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986798679) (lf 6125039689778361270292) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410071) (lf 5100716039) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 94563100704812) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558312547387064394) (lf 1135024762164019286) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3195149) (lf 7969714098252183502870) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 15435874332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 95662746730542) (lf 13624713411) (lf 13624713411)) (node (lf 15906709669) (lf 7969660049559096819724) (lf 15906709669) (lf 15906709669)) (node (lf 3309887) (lf 7674701303260138422298) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1187975) (lf 3375485) (lf 8560081975002093977638) (lf 1187975)) (node (lf 130303739076749) (lf 119858310889516) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465169) (lf 8053686326) (lf 5436465169) (lf 5436465169)) (node (lf 7315726417) (lf 5903633721598635327502) (lf 7315726417) (lf 7315726417))) (node (node (lf 10805715085) (lf 1106040) (lf 7969930291925018607676) (lf 10805715085)) (node (lf 103915996995733) (lf 15033172046) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587159) (lf 1008923970718318668) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007707) (lf 7010510426915794632724) (lf 1007707) (lf 1007707))) (node (node (lf 14563942553) (lf 116557158711372) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 981879282807193644) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 936826794463068174) (lf 139103322218715) (lf 139103322218715)) (node (lf 3277079) (lf 7010609507207108591638) (lf 3277079) (lf 3277079))) (node (node (lf 783718705347707014) (lf 954862082686615580) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 954858786567913518) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 6789095450437302304780) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440973) (lf 990882088712699936) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1812045835) (lf 1089564) (lf 122060555993126) (lf 1812045835)) (node (lf 34637770711055) (lf 11677925422) (lf 34637770711055) (lf 34637770711055)) (node (lf 5704933443) (lf 117655797940278) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 999890386271125518) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 963864887183458348) (lf 999913479773749318) (lf 12013723795)) (node (lf 34638441930791) (lf 138552827412566) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 1008922871206674510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980353213) (lf 7231970434992514236436) (lf 16980353213) (lf 16980353213))) (node (node (lf 981886983751221386) (lf 116557159006292) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100905971885) (lf 8486484153190006341676) (lf 139100905971885) (lf 139100905971885)) (node (lf 139652943790294) (lf 936849884207251512) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260711) (lf 122060555862038) (lf 3260711) (lf 3260711))) (node (node (lf 11342766245) (lf 1008908577555300380) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 9372080992216517935150) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757367775272) (lf 999887087601975308) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211609) (lf 7010591498306157215776) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 8560118000500578123808) (lf 90119)) (node (lf 12416524453) (lf 117653516156956) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 1144013269854765108) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 990882087370522636) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 8926101532) (lf 7010609521500759752752) (lf 13624254603)) (node (lf 96218744414351) (lf 12080218164) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107586579) (lf 119854821228598) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 999895883829346318) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 94566926450732) (lf 990910679236673616) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 138553095848026) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1144031961552699470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 8560136008302017871892) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 1035945571099918422) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 9298167914032467279916) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556703776) (lf 972880880249536572) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457325) (lf 7010483408616565243930) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3359083) (lf 990900780410650656) (lf 1597579)) (node (lf 11611234443) (lf 116556286296092) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 954862082686828596) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 7010591487311040937996) (lf 1663147) (lf 1663147))) (node (node (lf 94567463469188) (lf 11677319175) (lf 990910677089189936) (lf 94567463469188)) (node (lf 11879702697) (lf 15033172022) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486623764) (lf 1144016568389845050) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007253) (lf 6125012668180596998164) (lf 2007253) (lf 2007253))) (node (node (lf 10256777027746147745798) (lf 1144009971790233646) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 783720901215895596) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764553) (lf 1135023662652391508) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293443) (lf 6936669408524805292054) (lf 3293443) (lf 3293443))) (node (node (lf 15100813457) (lf 11543085084) (lf 15100813457) (lf 15100813457)) (node (lf 1548473) (lf 95662746550318) (lf 1548473) (lf 1548473)) (node (lf 123709890896033) (lf 990869992742436876) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359035) (lf 7969786158045244817434) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3506547) (lf 990895283120865316) (lf 581639)) (node (lf 90673421238057828838834188) (lf 138546787581980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531337228) (lf 9298167918430513791028) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909359) (lf 7969930265536739541004) (lf 909359) (lf 909359))) (node (node (lf 5435957263) (lf 14228168788) (lf 999917876880801848) (lf 5435957263)) (node (lf 31339638579221) (lf 14227767372) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 119852807864396) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 7674566191972782178324) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825475609) (lf 138547391594550) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 9297996777246626889772) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350219) (lf 9371954915616207143002) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 6936723451720333836310) (lf 3244303) (lf 3244303))) (node (node (lf 12148088997) (lf 94561624227868) (lf 12148088997) (lf 12148088997)) (node (lf 1613893) (lf 1135002771931103278) (lf 1613893) (lf 1613893)) (node (lf 134156258181284) (lf 6124994649384040972300) (lf 134156258181284) (lf 134156258181284)) (node (lf 3195205) (lf 8560181047596826542106) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253509) (lf 3506557) (lf 7010609516003201613862) (lf 1253509)) (node (lf 8707709976289488486540) (lf 139649520484396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223377) (lf 123151745400886) (lf 6510223377) (lf 6510223377)) (node (lf 1657385143260282928) (lf 6125012664882062114830) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14027202705) (lf 17046683653) (lf 999917877149237308) (lf 14027202705)) (node (lf 134702591025301) (lf 117661971955796) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110882003) (lf 119854821228620) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056379) (lf 7010555462912068419604) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 8926462028) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570745373) (lf 8486457131592242069548) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553499295962) (lf 972865487086747680) (lf 138553499295962) (lf 138553499295962)) (node (lf 3277083) (lf 7969849206241004863510) (lf 3277083) (lf 3277083))) (node (node (lf 1384489) (lf 5100716060) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 9298122879135705120814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 990876589812301836) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440975) (lf 990883188224344096) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 990895282852429856) (lf 548875)) (node (lf 1400875) (lf 8053686300) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 8264979113515059462196) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 7010510422517748121612) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 8926461980) (lf 7969840213335401267248) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 119858847760436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1144037459110920246) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 999903580410855438) (lf 1728691) (lf 1728691))) (node (node (lf 83417800140907063963435012) (lf 810743599364210734) (lf 1044957173300133968) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1035951066443415630) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783967) (lf 990900779605344276) (lf 17114783967) (lf 17114783967))) (node (node (lf 33537319477269) (lf 1008926172224684122) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819325103) (lf 1144008871808794668) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 120959030550590) (lf 15101321437) (lf 15101321437)) (node (lf 3178801) (lf 999887088541499418) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 999913477223612448) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 117655797940252) (lf 12550758563) (lf 12550758563)) (node (lf 5302214667) (lf 1144013269854961716) (lf 5302214667) (lf 5302214667)) (node (lf 893005) (lf 7010609501709550452748) (lf 893005) (lf 893005))) (node (node (lf 9961593089371192508422) (lf 12080701492) (lf 7674692312553558081592) (lf 9961593089371192508422)) (node (lf 797232803100295312) (lf 17046683702) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510599237843) (lf 8265105217603160948794) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523817079) (lf 7010456383720266088468) (lf 8523817079) (lf 8523817079))) (node (node (lf 83573018345606) (lf 1008905279020367877) (lf 83573018345606) (lf 83573018345606)) (node (lf 33539064422427) (lf 810742496161595436) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008925627905638600) (lf 981902374564741206) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3383707) (lf 990876590483390486) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 12482723868) (lf 11476967587) (lf 11476967587)) (node (lf 1515697) (lf 95665565122606) (lf 1515697) (lf 1515697)) (node (lf 15101206689) (lf 6124985642184786214924) (lf 15101206689) (lf 15101206689)) (node (lf 3506491) (lf 990893083426488346) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3408249) (lf 999903581887250468) (lf 1630343)) (node (lf 103915460059277) (lf 98967589650476) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920481182758551566) (lf 1135009369000722486) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 1044956069225103372) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 14630469639) (lf 990896384243122236) (lf 3288604689)) (node (lf 33538661720085) (lf 15435874380) (lf 33538661720085) (lf 33538661720085)) (node (lf 8117540287063797563540) (lf 139646433083468) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66527500640313) (lf 8560009907512451268628) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780631) (lf 102263507501114) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 963864884029259820) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 9372081016405773746266) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 6936768487716607623190) (lf 3195157) (lf 3195157))) (node (node (lf 56628540153895) (lf 1135001672419213340) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953868501719538221060) (lf 981880382318821422) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 7010438364923710062604) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 8560226083593100328986) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3408255) (lf 7969849215037097885734) (lf 1384593)) (node (lf 26941189349415) (lf 11677564974) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027391120) (lf 963886874261880886) (lf 14027391120) (lf 14027391120)) (node (lf 958547) (lf 8559982882616152113166) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 783720902088310828) (lf 999913479236878398) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 14228062292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1144037459110920268) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756220) (lf 6936804515414115024916) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10404368996933625331722) (lf 117656670355534) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 16980091067) (lf 8043744281021662281772) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862875) (lf 936839990213214246) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 7969930271034297679894) (lf 3244321) (lf 3244321))) (node (node (lf 7046766631) (lf 123151745204252) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 981880384332185646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108013067185733798) (lf 6493974566855176880140) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3391829) (lf 7010555469509138186272) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 7969849211738563002400) (lf 77978150488493595035746308)) (node (lf 3020251147) (lf 123151745400860) (lf 3020251147) (lf 3020251147)) (node (lf 15638012103) (lf 954862082686812212) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 6936768482219049484300) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42333143932939) (lf 138547525812252) (lf 7674701315354766327856) (lf 42333143932939)) (node (lf 8781505959233624260750) (lf 138550545711156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569923) (lf 102259816497210) (lf 14698569923) (lf 14698569923)) (node (lf 8121131093) (lf 999917874062229518) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136283283) (lf 95666437734446) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136281) (lf 139653412798566) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426865689) (lf 139646433427534) (lf 66526426865689) (lf 66526426865689)) (node (lf 9408965512754617893054) (lf 8560226080294565445652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1318945) (lf 1135026961187028999) (lf 1318945) (lf 1318945)) (node (lf 139650796044462) (lf 7896017207143898185774) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025179297) (lf 122059750137936) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391797) (lf 7010510430214329516058) (lf 3391797) (lf 3391797)))) (node (node (node (lf 565253) (lf 3441009) (lf 1044956070567280672) (lf 565253)) (node (lf 33538393350181) (lf 119854821228572) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921869) (lf 9298113875234985246772) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 990895281510252556) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 1105974) (lf 7674701319752812838968) (lf 783705509597364358)) (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 9371927876426256826426) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800679) (lf 990876590349172756) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 102263507337270) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 8264952087519248678956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 9298167937122211463254) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260681) (lf 6789122477532624715798) (lf 3260681) (lf 3260681))) (node (node (lf 12013887651) (lf 14362001436) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 837765196256067630) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 7010429357724455305228) (lf 811043) (lf 811043)) (node (lf 3162431) (lf 990895282449776666) (lf 3162431) (lf 3162431)))) (node (node (node (lf 598041) (lf 3539321) (lf 6936768496512700645414) (lf 598041)) (node (lf 130304007577741) (lf 11543363628) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465229) (lf 119852807847990) (lf 5436465229) (lf 5436465229)) (node (lf 16040911023) (lf 6936642382528994508814) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715087) (lf 15436144742) (lf 990899682778054716) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 14227767374) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834291348) (lf 1035944469373550668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13872496542763149099064) (lf 7674584206371291693076) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416393365) (lf 1135009369605242938) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504349) (lf 94566053675052) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224362949183415074970) (lf 828739303894351884) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 7674674279463350894614) (lf 3162391) (lf 3162391))) (node (node (lf 88858040197222780681601030) (lf 1135002771930857500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295802051) (lf 7896161322331974303790) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563297027211302) (lf 5903651734897633214476) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342663) (lf 6493992592248802672672) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646761) (lf 3539327) (lf 8560226090190170095654) (lf 1646761)) (node (lf 34637904994319) (lf 119858445107246) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 1144030862041055286) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8560009904213916385294) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 94566926090284) (lf 122060556189758) (lf 12013707411)) (node (lf 34638441930803) (lf 123159664394326) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804653068487) (lf 138546787582028) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549821) (lf 999900282278576148) (lf 16980549821) (lf 16980549821))) (node (node (lf 119857170497674) (lf 8926462030) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685058221) (lf 9298122878036193493036) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621479638) (lf 936845486160740400) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309861) (lf 990910675344359446) (lf 3309861) (lf 3309861))) (node (node (lf 3825606697) (lf 139646432886812) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 9298167915131978907694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274537) (lf 7674566187574735667212) (lf 7047274537) (lf 7047274537)) (node (lf 3408215) (lf 999895885037305888) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 7969876233336327274528) (lf 1138823)) (node (lf 3959775243) (lf 139646433083420) (lf 3959775243) (lf 3959775243)) (node (lf 14564335817) (lf 1035926877187440692) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 990888684440387596) (lf 2056431) (lf 2056431))) (node (node (lf 80999653353768227677749252) (lf 139647037456412) (lf 7969930285327948841008) (lf 80999653353768227677749252)) (node (lf 3288719377) (lf 639030) (lf 3288719377) (lf 3288719377)) (node (lf 48933972254741) (lf 1144016568389828666) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 6789077440436839301140) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087049461892) (lf 1008901982968873006) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94300641405253634983526424) (lf 6641611587432091074604) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048106303450790821912) (lf 8486484175180238897236) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17047716064) (lf 1044956069761974292) (lf 17047716064) (lf 17047716064))) (node (node (lf 10625756950164750401552) (lf 138546787581959) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564857) (lf 810743598491795502) (lf 1564857) (lf 1564857)) (node (lf 123709890961617) (lf 6493893502061884063756) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424567) (lf 6789194537325686030362) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3539313) (lf 7674638258362913259556) (lf 1613957)) (node (lf 59926403915789) (lf 1135030259721961500) (lf 59926403915789) (lf 59926403915789)) (node (lf 12248998395249496195084) (lf 9371909858729212428340) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 7969849200743446724620) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1105996) (lf 999907981276004408) (lf 1187857)) (node (lf 12550824099) (lf 12483231802) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 9371981919621785370682) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 6493974571253223391252) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893719) (lf 8926117942) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648939) (lf 954857684640120876) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558312547387064346) (lf 1144031961552978006) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3244301) (lf 990879889018322966) (lf 3244301) (lf 3244301))) (node (node (lf 10773096719422698307588) (lf 983068) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14161584323) (lf 954858784151928878) (lf 14161584323) (lf 14161584323)) (node (lf 16443580613) (lf 990873291277369356) (lf 16443580613) (lf 16443580613)) (node (lf 3350935) (lf 7969849208440028119066) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253511) (lf 3391869) (lf 6936804525309719674918) (lf 1253511)) (node (lf 130304812884109) (lf 123156845821996) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448841) (lf 138546787221558) (lf 5436448841) (lf 5436448841)) (node (lf 7315529777) (lf 6124994650483552600078) (lf 7315529777) (lf 7315529777))) (node (node (lf 11879456909) (lf 16912449541) (lf 990906279847919676) (lf 11879456909)) (node (lf 99517816152213) (lf 15435874382) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1135024762163740748) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007675) (lf 990883187419037716) (lf 1007675) (lf 1007675))) (node (node (lf 14564139161) (lf 117656670355532) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860061) (lf 1008900880974069804) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 138003474399246) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293463) (lf 990895282181341206) (lf 3293463) (lf 3293463))) (node (node (lf 8486285992611741450374) (lf 1008905279020367900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 9298113871936450363438) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805324288199) (lf 6936669403027247153164) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457357) (lf 6494001599448057430048) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1812062219) (lf 229383) (lf 6936804530807277813808) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 138550143057966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5704933395) (lf 1135024762163740726) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 8560036925811680657422) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 981879285692973100) (lf 990910678565584966) (lf 14161207443)) (node (lf 34638441930775) (lf 139652339056726) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 1035944469373550670) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104127525053) (lf 7674692292762348781588) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 981886983751221386) (lf 1135023663256404052) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1135011022429913260) (lf 981879284820557868) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1843297) (lf 120958627897400) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 6125039693076896153626) (lf 3309863) (lf 3309863))) (node (node (lf 11879653543) (lf 1135009369000722460) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 98961281433652) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 8560009903114404757516) (lf 15638257865) (lf 15638257865)) (node (lf 3227993) (lf 7674674284960909033504) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p33282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86c1c18332a48b063444952438f1a1eb28add15b0cfd48de91b805a9043208442987e6a48319242e9473590961cd402d523f834648c429047fb8ff61d5e42c8756a47b208c405484390c2210c33f523b833e48be917875aa4731ff43a7c85b0e9d48de39e8732a46b1dbc0d2523381da049a3cfc8530f3d211642988450cfd1e5e43087968fff212c3ff474390b21d0a918c7ff245f212c3b7522d90461eb239ec85b0e7948ae07280788e6f0f1c25146eb8fda129a0bdc05b0e6e20020bcc17b004605e226bd1230d36181c37544cf899e1a0c26b52298f621f0440748138dbe0e143844805902620123fcc8530ff1445e24591169053191422b86171052112a8f5c6430d7247aa8b0c6df02ce4582913c7c10f6146ae152828e90d70a9414948239076208a383c6df070a46aa33bc86b0f4e1b6c3838677066548968aa885c902b218440a51d58dce0e5432c86290aa210cc21891d506a11f8e42e886d0fc5175e2d985d6a4471adc3248704a443036405c51d5857e475290fc3e30ba548762308586a43718dc04e914ea433107403c511d8dce446c1a7911d057e0b048ef476382da1dac42c8762a42f1dc490ac73700b5446e3738627045e08c488d521384121802414c82910c21f923d2c8110f49481e29292068e5f1cbc3c052118c86206a907c8070e0948363218704905b20b430b51db8dce1a3c15f82c123b61562905c497005d30d634d8c348e571cac42f51ad88ae199a403c6dd10d621bc397872b10ba201c8d686070de1470e36e842b0c66470a904c6e704560e3c1a651d1845618a28cdc6e704560e5432c87170d120d4240dc6dd1036466c8e8520789121402902c6e704560e5432c83490d121c5a901c50909a1466e40287050e5e19ac8cd520190da20128e8c6dd0a8214fc30691d0a2971b9c0b98433229647fa385c6db0e1547fe373823102e60d3a8fec07100ea06a28fdc64f0e151c2635d870890371b64435886f0e5e1cac42e880723f51cb6396881aa3f7150429f86070cde1baa8fcc0fb026947de32186bb0e0947be381871e8a671a8c268452f861e0a641da45058c6a47bc382448f8a5e01d4299448d891a123c01744ff8a0a1a1c27f51f58ca21b6c35d83890e0d47ce36d86eb236a47c636d86b70c921c1a8f7d1b50de147b610181fd0b8d47ae8958704904f1cbc41386168de71bcc30b885d10da209a3c4c7e1103a1e22406c72d101947a631991e78db6478c37591e590ba1cbc402886b2285478e216864f0db619ac337870508e214f28f0c861100d477e21991daa3bb02440b891db886200ba238c471100d47660158176a3af0dd431e8262a3ab0b0401751d3a36621c28e8c6750e09473e35c8704a39b21943efc83b0fbd472e3188457084e027422151c98cca471e42f8861106947168908832a38721bc395880710d61cbc42e86eb0cde14f28e0c643237f1b6c38351bd8d4218e42e351bb836a07928dcc22b052545e631d9178a36f0a6c33351b5a32a21aa8d9c853104146c6108829b04fd46be311861f06de0d22894d1290c2d175e1f185d6a35b1b7429e866f0ddd46ae15b8332a353182430a866704e2113a8d3c21b056e0cea8d2c153025d468e31691a18db21baa8cfc61923311c1636d8704a33b171c89985cca337217437551998d42171a3ecc80510da1f628cbc805232b21b442e478d90761e328c9c1dd0cae07828c8c04d03ba195c1d2473790621cda17ac3bb07e90bae175868505e9463e0a080ef021e06848c6c74f10b61db28c5c4910aa9462607c80f70d21461e15c8348a30b104c23751838d121a3c27e518189ce13ac3485007a00e3fac0fd8ff8a00f07dc0fc90068bcb1794314517f8d520bba8bdc04f22fd05fe8bc86290dca05fa811d17b20461014818517f87820fca8bec1b3046545ee2068409203945e637382250c5145de07a8118a2eb07dc18e517381ea055c08c517189ee13d4348516f882611ca8b6c04f082e01e28b5c6e30d861a428b4c0f505c60462051c03901451dce42d8772875b01348b443a583fa45aa1cec39d075a0e94843516b809a06b40f0516983c2007403c5167809a07fc0f14001801e001c000805b07ca1cc43e6c8590f994596397885d0de5458e36c87a70f5e1cbc396885d101a14fc2a0866f0c0e1bca8b0c3390cfa150a8afc42100f145768ae86f310ba1cbc3d388410666184c33f515d8c0a182433f833322b7211442987aaa2b301b4298515789221b942ac843107e9455643687a6a2a71b6c15b86bb067644f43835151a282160a409c86d102511c6395886e88d711ac0388470a29f11548a6c4270885452e3478558a23344642ac51498dce08941b6834c8f531b6c3d487af0e561cb4437880d0e0a18342a051478c7a0dec133514585720bca8a1c6db0c9e10b438286750a7945068908812a27f1a7431a83630dd944f6437913b90c21ea289cc09d048d44de15a8332a26b11542c15133883a18021cdc26307360bb2898c6db100a201c397872b10ba21bc37586030e091fae3a188590fd544be36d870910de1cac403842b0c6e44b433c853ca25b1b6c32882110e0e44ae30b886f2253218441451278d2a18cc3765125856e0ce2891c6dd08f614f2890c86d10d5447e3518700a23b155c347834ea237155c88cc497093200ba88bc55f0aa5445621383e30895) (ReplayFast.packedGroup 6 0x4ba60368538a5cf0e4496d52e58c0e4682282c3670a094b8e1128348a5c30ae434842c78f961fc442284a7058e1b5296fc80d10ea470296ec6af0d2a44c296dc22525a94b66117823109194b5e04280a289af11ec26b52d586d6461a969c3bf07b54b261c79290a26344c429e86070c1a4b22968d1b50e09135e34d84d7226214f4437860d0e094b3e1ee84e0a59b17cc1ee85e8a597203429f52c98e0a4b1e43792c58e56468295ec5e90bde186432b91ed257a0772961c48b09994b068da86eca57f06c40e547f58fea219a95ec1ad0b8d4aee1dd83f2a57349cc22a9233a466219a95bc6550d86105421185e8816b08b405a8292a56b080c0ee52b3a36213fa958d1e10a794abe34d9272a55b0f2c3df805aa557214436892a98fa62132953c84310dd49ee31c927aa54b022405b52a38e56213a950c0fb253f0544097529d80560fd294dc20d0c014a6634a851309ae213c36a529785260a5411481e0a52b1e4c399529382ae0462948c22b06914a3e9418540a51b0ad419a528b811202f2944d18902314a1e0e482eca50b21bc8f09118a507465c37652818c6a1bb226bd1e10e56135a93fc7570e5149f635385c4a4f71a842e252798d4e133293bc089244149d604480b885530aa41538078a4e718cc8d05271a32e1bba423c455108d49ae10d926aa4df465c8d0526b86be1bb49128336a497036c05d52418a26160a919c72d0b05487e215853ca3d710b429e51d5855a0aac03c51b181f604ba8d4c6970a261b428d3c42b0a81463e2b684910aa545a628786d0a2c3086c19d515d841618023f3c7e70ff213828abc0d90175454e108882aa24b1c8439451238a1a1b4288cc42b2245445611591d49d7b1b6c8f54829884e20a243bc6532351141636c850490db1b648ae4861809249aa42dc42b22c1135e36c84d690b306048c748538dca4462428c6bd243d212e027915690930e148a948478c964452420c18f249520ee36f8ebc9073010c91948318b664902417c647236120b61c191a68e131b6c384481f82ae45a219bc6df066d043e019810e8ba716cc2e941bf806a06fa0e0c035038106f601a81bc879b00dc1e643cb806e0f2a1e7c037079d027e018809e814300c40504129808604a2093c043024d04ae021812a824b010c09241138066044a056c041015902c602080b0815f010405740b3808202ca0ecc04503b1075e02281d6822b00cc08a43d1806e0f42088c0330221207636f912487cf011c1f343e9808e0fa21f2c04707c90fae02383ea8bab16cc2ea478390c21e0a3edc8610fb51fbe43087ee8e7721b439d47d390da207a392c8310e491f2641887c88efb20c43be477590621dd23a0c8310e811e4641887908e9320c43a447d190621f4a3bdc84b0ef51d6e425875a8f83212c3e8479d8f821e723c5c7c10f151fd640e87f48fc320743f04769903a1da2415c83b1059204641d88388773214c1dc47f190a621423ccc8530f311f2e42987f08f7f1efc3e548038f7e200a3ebc7bf0fad1ef640887bc8f6b20443da479390221e4a3bfc8110efd1dde40887768e47216c39147c790b61f1a390c8590e411ede42c87b68ef321643bc467f909219fa3e1c8470cfd1cee420867e8c2f20bc30b47399056185a1dcc7c30771016e39d805a8e671ce402d47318e66016a394c73100b5005e39480168e4b1c9400b47278e4e005a391c723002d1ec63d887c110ee46fa8fdc6db23f50cce36f833286771b7c19d43358dbe0cd219cc6df06711bc636c86f0a24f1b6489345418dba150229ec6dd0a7914fe36e853e8a871b742a1525f8092497a8d2c04b234948860249220a37701348dd519183fa46428c9c04d2325447e370911e85eb013c17a51d7844a475a8fcc04b23f149b632791cea3171b948c551878dce461a8b9c03b22e545de01d917683bb01340ee41df809a077a0f0c04d03c1079602681e487ef013c1fb43f5809e0fd21f9c04f07e50fe602783f88e2f1b8c38b41e3809a078a2aac6e50aa90d4637383508ab31b942ac45538dca154a2abc6e50aad445e3729116814f00e405340a58072029208fc03b023d046e01d811a823300ec08c40bd809202f2098c04b026104d602581348267012c09940bb809202ea05bc049016d02e602480b8815300e4054411d80760472097c04b025d048601d8120839700f40e543db807e0f6a1a4c6e706910d2e373834a869b1b9c1a6434f8dce0d3a89fc6d9227d1c063708700a4c30124930525b8db2496a92cc6d924b11c863908016a4d702dc0459269811a18a2791c54902f137166e28e9d030e3c8a933c231045e1a44249c493092a00ba932d05720fe0c047a752638056008c21a526181b6497e04680b8a4bb01240268290a4b71b7436f8cb4a4b31b7436d8d4ea4af013c27f5255884e115422752538912134a928ce411e12063480c524f882a106c1e2524d830206346f34e659e3a06347264e519cca366c0c38e50a32b007c0108176a2cb1b648b243ad875a0a3a42fc5b30c9a1afc8ca4815902a217a8cac1d50ba91e9e36c91948e5f1cbc3d346ed8db21bb23c3c83b0f0d44de21691229eff3e0475f81871bdd1bbe36c86ee9d7b086c89b4ded9efe37b40c38ebca32b1bb433bd1950ced1fa641d87e89f0b492c6f981871f09492e0c0818d1bbd45968b287a6a4930b0c34852478dbe)) (q (ReplayFast.packedGroup 6 0x14e2a5fc14d01e6046aa5ec5a527cd52ee00f805d014952e604080b6a96f055409054b5824e1fec28e54b382321342a58c0f5023d523e0a6948ea95f1d0c05654ad8ed652ae3ab8124a953008c05254a78276049aa52c7c90eb9528e30a8542a943120429f53b3883e4ecaa4fc1570241527602d87bf07a1526e437913b0669521e39a9486a52b4a541515499897e4e1aa4bc42d0a814ca6354932882f705ec28e54958c321874149549388020edc24f83e90a3e1f4440054918c761712a47c0f3023152363e48800a917179c0f054898eda1d3c08754878ede068aa42c20103c1520e0d681caa9030afc1178348a8ff17c495a85e89f27173410485c4977b118422d8bbc9dab3e4c70181871da94c860b99320a8fb05648bb547b9c72412411c9092a837144c357941b0b09482e313822f2416154a8edc68f23b551e6313822f0462214aa3bc6bb237d51d6363935789124d5aa39d2c10e09005e3df801690a316cc428511b8d1e15142a7911b06a1465e8cb8542a48346848cb91ea900b20149205471a34251be95186d0a8db00a40ee546b8ae61c5aa24d4490cc54aae32285b30bea4aaaa34c7d310b9519e43288110cc5476e2ac843323b5519624884fca46b1cd491a54638c76099aa30c0830699517e2af911ea8bb21c43f886d0a76f088c11393b6a8b715b48c55459a24250c2a2bc6a10e0151563689453878e17cc2e254518f2e213aa27d1bf0c1e0ccaa26c7990fe22114169849d0da9512e36994498fe220daa23c6c70bd11e064138780a88b4e3c8df5443a5a60f6c1dd84fca8830acc39d543f87c649b4a1ec8730fd2112aa1dc5010f3e048c1845439878e10f2a1bd1eb101a219c37854358c8618bc2308662a867085419954318c8650be3578704a85b0724a15c26304d20ab4052439b8c5a0e6aa14c68905d9509e31686f0a84b15b427e542385724514176815702352ede2e184d2964f072431d82628737507c37891a106a60d9c349869528462c9c5db82b9044a18ec1cd53a1a74221c2a11c6950d3a2e7aa10d121237d20fe26382ea8f171e2c41f541f86be1bc2a0ec69d06b21bb2a0dd1410e0950668e28704a82f18b434e91a0a82b11842c153298c764ca2933c6e724cd504e34d91a0a72300a4011812d2721504607f80fd0d21004e009800b089202bc1f2874b8fae1d2a39fc0c701421cfc3e0844907c9503e11481db83b6195c147540d893e502e0768112a8130afc117834ea80f043c18e87a50ea550160aa811a83b317440ec54038c76171aa00c15104020ca29ffc031019a1ca29fec5db07e94fee2ef84ef07ed4fe60648031008603b4398874f031a04429fbc0ef030204429fac4230c014fce35485cca7e301b405253ef8caa1c5a9f6c60127d701cc29b53e981ce11d29f3c0e108e54f96092801103ad2d8e9f285130a1e2d8a9f2cb690a162dd29f1c15d0a6d4f8603b806f08e54f7e07d91a4a39318b48e453dd88061cd29edc63d27b31a9438053d783e600d4021813d24294f560a280ed09be04a29e9c4b109821a429e8c2bd06514f3e0808690a79b00ac1f953cb81da04429e4c2df02314f1e2e09188a78b07f40ee459f8b3e14e2298c4d90a614f0e07a811aa783178c30053bf89f20fca9dec08301494eee04781768e8b01ec05780a10e7a1d129dcc5ab08d94ede15e802e816301ec05853b5897e046a9d9c4730ecb01b429b416f81e205bc093875b0ec94ec604093af81aa02e29d6c6730cf64eae8df913da27a0cca9d4c0e1014947268e491a0a74f04ec9cb80f10e8e1d6c09353a58356070290cc03f24314e8e2488500a7431fc4369539f8d561234269539d8c0646fa9cdc73b10994e6615b886ca72f01fc05750a79fea429c2c090a0a72b4e54624869f1a514e5634b869918714e4e95186eea723124c280538f8fe221c29c6c1ab03794e2e1b393898c6a1bc29c3c15902414e1603881a8a70746d437853818a16043423c84a6a6ff0374054537d829e04ca9bdc0d701754de63a78758a6ef02240bb53758ca246fa9b9c79905a54dc6159936f821a0b4a9b6c6950ddd4dae1b393698d364a029b3c7410ea14d961158350a6c710ac22253618d5e47029afc6330de14d7607d8130a6b70acc184535983720f1c2e653578d561a429aac10d03294d4e036811aa6a30acc422483b86b220ea9a7c36d25c51ed634d86ee8e4f1ed4393534d8d6221129a5c22104cd4d261108292a68f11ec29f53458cb20e5438b534383920bca933c2b924ce461a9a0c3410d214cfe34e9272a50f1aa4943533da4ce0d3a99dc6c70d214ce635485c4a66f184429e52f18cb24bc299ac63523414c6e1c7931aa6671a548d0439b83920e6c1a453318a1a138a997c50d09454cb631192d4a657053409753298392171a8e9d1d310bd4c9e36385eaa64b16cc35f8844a6470ae41a551538ca6454a990c23106994c7e2f985eaa63b02ac149531b84564b5298cc365262f1a743775315826a47e407e834aa6271cec42e5217a42e0672988c7350e8d4a6635a9298a61f16dc390530d8c4e099a985c2b706694c260a98132a60f08040f1530580de01cc0d453038be6171a980c3470c514bfe35384d0a5fb122426852fb80da11d297cc2b905dd4bde3628716a5eb096c31452f3829e04ba978c3930e2d4bbe3a78730a5db0724975c63b0b99) (ReplayFast.packedGroup 6 0x35cc2e785e30bc2422c34883b702020f3c7d087c50f7e1f343aa83e927ee13649f18fec83eb177430041058bfe42540fa903b0052079c2f381cb0c7607bc82b81dd0442099c082802323261a9ca9f83d927e2540406a839f2691179e0f380290bfe42540f7905703c207d481d80210036008c082848d0936016402a80eb1ae60b1415e86ab022e0b64a3a916b1dca179c089908b0ea21d543e48803176e423c0af950b0a6e01c420d841f211242341db83cb2a2654a25dbc0fd1e9e016402a84df0a3a15fc2bd90928bff008400d80290046041424681e7005635cc8c08ee50bfe422c20b954d20ae07a481d93d10d560b649fd8bb6a7a355642e08bb6a303045cab145ff8042006c0148023020a123407e8f4f03ce041c2ff82c52ab2423c26f918124631a9c269518183ce041424d805900aa014c20e9559211e0ca4036815b1fda557c91845ff820e041424d80fd1e9e01540f380eb02261d343ab85ff21124604a71908ea303057c2df955927a2170c17945ff81d60154082849b02261d443e48059076e0f3a082c0fd1e9e35cca45908b0bfe0b1415e81052a0a3b94aa782f30b864224ab3908f2a9246048495567876e016402a940d093e1d443e483ceaa9f1aa42ff5505820a17fc15e81e7005235cc07c82e72a0a1a4482b95438bc20782aa0d3b1269152262d19090820b00a4a45954f03ce42540f7905703c21b1c2e785ff057a03f434381f520760b8c0828ee521163d3c02c805500a6522484483b72ace423c0af8535091e107c038857f211a55043e3876d0346550aab3c05509be17eca495489a12a07d481d85ff03920b8c77282c501d6008cab280710832106c846908f0146385ca97805500a616040c69488aacb00ac1ed53db805655922ffc1e7005200ac9ed85ff212a07d481d953f0652559603a83da8bff522c84580fd1e9e01640f380292ab2423c26f85ff03c2415c0f4903b0b8642241db95631dca127c1e787c50f9a1d5c1f481cf27a9558e0ab8328a91b523428e45ff81fa3d3c84581e72ab2423c02a805301d617fc194806d02b63fb4aaf81a30ed655863ab94e2aabf15fc2c0955d88e64232aadc39f210d55660af8328a7b7522c84580fd1e9e01640f380290d02553c194815f02ae423c77284df0b8240ec0f4905703c2173c2df9089076e127c1f493db079d553e0f3909503de415c0f091930bd155362f181e0a91352240cf553189b20fcaa45d54f29163b94a98952ea917079c0148d7302ae462419495052916415aa98d54f2a9a423c0f380230042006c014802b1ae6556424995312ab6415c0f085e30d8e425434881f5057a40ec1ed953eaab75534847955909b2553c02c805500a6079c6b981ef03d2425481d85c32112127c918857f0b024234849917122de01b49e85231a462068aa98c1e7082e0fbca98555981fa3d3c02a805303ce00acaab81a30eda1d3c9e6807508220ca484482c52819555e2c0908d2aab104c1f9554faa9a03f40f386830d0a1aa4194807502ae056c0828fed2a9e4f32aa9c1dd20ad553e341868101fa1404aa790910dea55462a48564aa9f136407e8f4f00aa014c075857f245e529aaa6c15f082a14d4aa5c4e9212548be91781a2aa93057caa3c4232a8b542c29b5543a126165c7f65541879a10ec9de8e16aa7f52440e5553d830e54dea9d8e16a95b52b40ce40fd83ce54dc83f815101f948ae010801b083248aaa9dc0dd014954e626c8132aa6f07cc81d81fb212a35cc0f3802903da415c0f085e12a4d03f607e8328aa1f543c740553581ae02e2a99c0dd014554c684a81ef2a4903f66b980fd0d525042a96c0b91d0103f616280f31dca03ec7d080fd01d61a04177952d2a5f0ec47f6552d80aa014c0c0810f0e9e1db40ce552b887654a60528e16aa4f1704a08552583c2415aa91c49b093e54861ed9088aa3f0eec20883daaa3b033421d80a0aa371b3ca8cc3b120fd545e1ff83e4a47704ec91d8126aa2b122c2ab55138876424425d9088aa231e943af550f8512421aa86c41507e5542e2ca9092aa134ec4740550789161552474c8ed11d201e2a82c1ed03d241fc171903aaa0703d49da53dd808e4f72a80c01b004201e2a7fc019003e01e2172d18902350b6617282d90d2153f60219216a9bb5044a6e54fb81ca11b2a7cc41f29ef13a41f954f589760f6a956c047076e4ab2a79c4210b4a11d216dc11d05b60b9c34853f782824fda0d2c085010e18a2004c033034a1db43b7874f0e6a0024088548383fa520aa78c76f033953be22480aea9db01bc03b80a3004e0f6aa63c033298d53ae01981450816531a9aec15326b953a606a80a2a9cf00e406e8078a773107c9dc53db8f8e1f3a1bec37d27b5539603880a4a9c7137c09354e181de0b3408753c180e601d49e041bd83da06f2918d2310a39537e2c881a8a9bb054c2768130a9b70114a6cc7330f4a0c72a6bc13b01e248ec09254d5822248e428e54d383e60bfc18e53b582b24ed28acc07122b1534610682070b8d521e06794868507022c14180b6a577104495d515f81ce457aa67c037080e4852a66c419098e0f6aa65c07f015936a617384c9293d21064208da9030a36d29d3c0c3274d532609c80ed024906f617e831c802300440de54c7a42a1d4408854b981aa52e2a62c03d007209a2a61c0c900fa027aa60c159097e))) (q (q (ReplayFast.packedGroup 6 0x14d624f9089021710741ed40fd8936026402a903b1dca424421180fd1e9e054c29a40fd8272108c01980eb29ae3fb4064810b021e0b3483f815f01f9042e021842300a200ac3a892150d56422c1fe952081fb14e42c5909281333b9404c849b0216529470b81871f42424407d8f4f01fa503484794d78b46057429c540d81fa308601595228bcf108c2f3410b8216126c019805101d6008c0158fed030206347d08e17212203eca498f4f008603f4a91908f29ea42249d4908d080a48543b8875d294e1364247826b8afe068a04ccee5006601440758023281a522c7a7813901323fb40c0818d1f42385c848826b211e3084845949329ae102c9d4908ca9af04e4021803300a203ac01592150ee21d74a5384d92aae068aa49c0bf27793086021840109be538c3ae8761242a200c0cd851c84d73fb409c8043006601440758023005653d484486ab21160ff4052806d017e4854a85875d0a6e1364a5340999dca5034a458f4f0272015481d803300a235cca498fa102060404a528e1721220264a8080bf01ca4234135908f0b4614e429b84bd2a2612ec348908909de1014956908a84d7039484680bf0272010c019805101d6102c90a875102260b34a8c40999dca0154a06948b1e9e529470b90910272010c81d803300a203ac014815d02b6423c83f82eb059a044c3a8877501324e3482b81a72a9a422a04cc0510132027490a840b211a169c60e851918410986130861d04d55296011953aa927008ca9e548b804203ec7d08181030e3fb470b814f29cd503603880fd06223d3a07ec423211e1074844841721160edc210908d07f601c401184df01fa1f34a8b939f889254b2188c02301f63e84082c1872a510156772802300aa3d3c07d8fa1020a3fb49cf953d06214e7e0a7849b0b86422424f908f2122108c2d1853886233b9402a8f4f273e1f240828fed029e0c4402880eb0046008400d94c7017e01e4210908d019a54a29cfcd73028a050c847907f2a4e460627995488f9300a49cf4105820a3b9402a8f4f01f63e840c08141062201440758021003600a48c087c9211a108403c8153211e127c9cf94c727e3032406193d1aa12385a9cfc047008a422caa690568f93460418880551e9e03ec7d08ee501a24e7c847815308461f229cfc0d10302050402880eb0046127ca6380412a59460677280551e9e03ec7d0818102820c4402880eb005601c403680bf0f92423c24f94c7008e422c9df90928f933b9402a8f4f01f63e840c081410622014407587c90936542ca638537008e13c484547c980aa3d3c29ac5350b3f13b484943d1893e423c2cf9090862301547a7802b07f60c4484585c32112101c84784f107e5015601580552116170c84483d1080e101484787c5a11a1efea7c90928eab0574072950087a3015484583d10d57105c291c02b29ee424a1e8c0552116170c84484171dca423c24f86ab0f9241fc291849f082e04e4075802b23020f443e287c70f7e1d5c3fe8755281a0fcc26c81290626147a8c0c023014a385c21d909129e64232291c49f0272010c019805101d6008405f872900b64854a63875710061efc3a883d1281a21647f6818d1c2e038484681250b020c4c29147c98f922ede036832890b301b4a7380e51c2e10ec84647c982720144011801b22da02940ad8e1727f23fb2355c5c11dca015484585c3211204e4021803300a2008c00d82c5057a0724a0682ef0ea2485405f916d0146056c70b80c91fd917760118021003600a49cf40559dca0c4402a908f0bba04122ffc0cd2119177609c80eb076e127c1e795610f89069e07595610e99015618880551dca108c2e19089034e0c660918021003600a405f807902be057483f92651fda0bfc0ee80c32a1d069e1db84230272010c019805100521ca439a805b0f9a1dbc3df83cf09360c64a8085390afe069c0d18fec8633108c091806d02be41fc93282ff03c2077484385cf05120f9c740844908de4232188c3fd020901567728139008600cc0288055211e108c2e19089076e0c44849831900b61efc1e7849b2122162c24743198042006c05f807902ba3fb406480d11c2e42342c993e68623108c021805101d6008400d84d902521d7490a80bf00f205742968fed0192034470b93e72119015602a81058b86422207ec139008601440118421211a4ffc02cd4e51c2d014602c80fd1e9e041483f81fb212a014420b8423083a422c847908906323b94ab3831100a90c66082907f03f642540f9903b03da415c0f380291ae60c62028c10520fe07ec84a81f3207607b482b81e7005235cc0288319aa864f1a028c10520fe07b482b81e7005201440f04055893e0edc9ea94a5079d0146082907f03e640ec0fd90950b86422477281ed20ae03f47a780550b9e178c8458051211e559c26f831929250146082907f03e640ec0fd90950bba170c84481ed20ae178c84583b70bc2173c2e08ee501fa3d3c02980511ae617fc29a848f02ba15fc7f687c90d22040c35547c9820a41fc07e8f4f00a6014408086ab9f420604a6b831110b117fe07e8f4f00b2015407584d907d21f5c3b081268bcf0574a7345dd8042006c0148023091a3b94082907f03f642540f9903b03da415c0f385c10b86134c0f0950b020a41fc0f9903b03f642542e190890042006c0148023091a126c0f6905700b2) (ReplayFast.packedGroup 6 0x444210874c8773103c61080430066014420c908d01a2160491a439d8056136426f908b08220fca18cc39d2116104402c8f4f0086015484a8099211e103c02b8ee500a203ac01583b920fe056c18c95008773422c208840f01d600ac3679523022248e428f439d80b23d3c0218055212a0264847840f00ae3b9402880eb004600ac1dc839d27aa1d643ab874f0222029470b93ff211a1064a91439d9dca015484a80570132423c7a7804300b20ee41ce94a91c2d016e3eb805a873b00a402a90951e9e026484780571dca0e740ee8523019a03048468e8124560a240ad908705fe41fa291c043081e00cc02884298e5210863ab8838873b3d3c82b9265060a0e721e6c5cf0ba254921dcc40f00a203ac0158071063302fc135d523298d01667a7804300aa425404c908f081e015c772803300a200a4135908b09be01647f683b921120c6405f80dd01ae03949ee87291c2e3a0484687470f9a112405883eb04da1744aa943b98132423c26f8055212a103c02b8ee5093e0edc1e787c70ffa546c28f43198632423420c90910b4e11b218cc055212a026484780571dca008c18c952900aa425404c908f02b641fc36780750086103c02b8ee50066014401580cd242a2004a91851e8633010c207803300a2008c0528e17019a485440081a90afe546c2904059a12a423c2078023031a016418c426b9e9e008c13580710826104484690892a560c8c04c908f1dca127c0218055212a103c02b803300a25272191c0cd018e4f42135cf4f0086015484a8099211e103c02b8ee5279a136418c826b1fd90c660198051004600ac0c0818d01aa3e8470b908d2926548c2c0817a84d74f3426c8f4f0086015484a8099211e103c02b8ee50066014407580210036049c3af875d0ec21e9490a8803017e01e40ad907f0d9e147c086832281fb1ca4059c757014354c409340998132422c20a8522813302848468099017e4ee204cc0991fda028484680231dca02cc06ac18d2752385a059c04700a2015484a840300ae3b940198099242e3fb2050c0991fda028403a806d0166422401587c481673b94019804700aa4254201805100ae034439887c7004602ca050cee50066011c02a90950806014402b80991fda034439887c700460284a80841b211202ce1db952b079902860288055212a015c772803301323fb406893dd0ede01c4135804700a2015484a840300ae3b9404c8fed01a203ac0508f4f2916531c24d85388143011c0288055212a100c02b8ee5006602647f680d1242a1d44394875701663e84050909281674fdc41c849b0a610286772805701323fb402a909508060344023803300a21ca43ab810100ae03ac01490911e464b240ee81250246415c93283052ab5026602b8055212a0144010801b02ba0264846840d01423d3c02180b32116424c2cb80d529ce01e470b80bf01ae4ffc7408743089201ec05740d582ba4e12059d093082a057427485970a6d02860ae80a12116105427894890a6d028602a909501324234206815d00ae3b9402880eb0042006c01580470142422420d948b00f202fca63849b07b5028602380fb1f42103401980510142385c0c3807d019a48dca8e40a182ba037484885a30351026620f875480af3b940a1907f028254ba02acee50042015c02a8141028a3fb42f3908e80ab015c3e4809900aa40ec772803300a203ac010801b0142423c21185e71fda02cc03c9545017e035407084d91d02423407e88391e9e03ec2788fa1211601fc1ff931129dd03f63ac87570e9e1dac088819f093615fc29c40b388461f24019805101d600a40a9815f1e9e41fc166810f0e9a1d443a987430eae1dd43d286ab29a6422c84380fd07720c640ee921504da0a2474080b307be20e21dcc0eb047f043ca55874c81fb4e9482b40a19dca02643e4805700560284a54805101d602fc07094eb2119028624d853480af3b9404c87c91c2e03f40508057211e051421080eb00a200ac1dc8429047e531c200848387e6422a210c05101d60fec21085ff298d10a626c8e1701fa02640758ee50142015c847814502221d343ab83b92a0204b40938f4e877303ac0a281110ea21f2402880bf299e16fc84440578f92014407580210036108c2df908900ae3d3c09c83b900f2551405f94c707fa552c84543b9827201440ae86ab1fda422c1fe93f880af108c3e4805101d6008400d815300f202fc02b94c707fa422c278954480af03ec7d0807d0036108c010815300f2015c0a081431fda41fc3aa885901ae55248468e8109b213c484583b70e7d02867728d73014204e40a281431e9e423c83f91812821028670b80a1017e08fe0608e81034f008c05c40a19c2e03f404c80eb1dca04443a887410e9a1d5c3e48055207600cc02880230042006c014802b1ae235cca6383fb0142069ca7584070802422484583db091a5034a0886911e9e04047d0954d00fa415c04f81ab047e1c94214843d0fba0ee42418126834f3b9404c8e1701fa1f240758051298e0fec015908f034e42243e2c3db097642420d3c02b07fa10143e2908a81431f240758051298e0fec08887510e82008c0158d73014201f403d8fa11d0203ec08181011e9e1a440d3908f27f6422c1ff908d294b036c05c41a781d60144a6383fb022200ac0d3908b281b177c1fa40fd9dca00ac24d80fd211e)) (q (ReplayFast.packedGroup 6 0x140039057040241fc0fe903b059a0f9400a81c0800f001403780232a5a00247a780f31dca03ec7d0800500de008c02b939f211a424c00381810131001e0048f4f01f63e8402380b301e63b94019800500a201f47f680c3242a1cd43b88747000e067a02bc047016600247a780f31dca00cc07d8fa1000a01bc028802302060fac2e890950412083481d907f01fe485439987510eee538402b81871c2d03fe002806f004603fa081c0091e9e011c05980f31dca00cc002806f00a2008c3e6872901ff0304a9440b380123d3c0798ee5000a01cc03b8145211e167caa240098012001403b84d900e602ccaa2908e81ab040c9e740b38012136400280770056137c24140999fda16bc982800480fb0014039806f073901561268628801300247f6800500e601bc02a4057859a4e3411a80a28013010c028802b027600247d08103020203d4772803300fa42340688057085101f60048fa101ea3b9409d80eb00460354a5387590e9e044424d809900fa422204cc49b000a01cc03b83d080fb001403b9564801303aca5387570ed6002403e908d027602640d040a18356075a04cc57f27c2001203ec043027603aca53875d0012001403b80510056034491d8581211e424402c94f52111016601b840524290026002806f0046060ca9440078afe01bc03b80992ab9001602880eb0056001c0798f4f008600247f6813b000a42340598e81018601f484780ff01c2385c01880a121160414a53875d242a0ff402c9088820b1364849859322b212fc84840a1800a423403e908f00561efa03ec10500123fb40598e8101860014846800701e63d3c09d804300a203ac015807d21164244a669089299e1d74050407d80123fb40598e810186001c0798f4f0276010c02880eb29c61d74a67807d211104160048fed01663a040618005211a001c0798f4f0276010c02880eb0826107c20c908b211e4224a7194cf0eb902ce002908d01b602cc9d88e168167001c002908d01fe423c03e908901e63d3c0048fed027603d47d0804300a203ac01580c9030602cc0cf94cf0eba049ca7184d92aae422a07fc0210036056420f8078816701f48448037000e03cc7a780091fda04ec02180510ede1dc439a94cf07f6423c0ac950080fb0014846800700560166a669090800b00247f6800701e63d3c07a8fa101f203dc02880230056015c02c8e17275e02cc002807d212a00ac00380f701f2015c0048fed01a203d47d080291d0203fc845809908921d1c3e083cd07cd03fe05980372112001c015841107b6131c84840b38056001c07b80f900ae00247f680d101e63d3c09d804300a203ac39492150eae1dc409384d90166422c1f98415211e16040d140fd882a01e2059c00701e63d3c0048fed01ea3e843a18051005603dc07c805700b2385c0689509013301fca77407d8056001c07b80f900ae00247f680d101e63d3c09d804300a203ac04c87290eae01f4093908b09b2538c84781592a8d026601b80352112170c81d407d882e03ac00380f31e9e00247f6802b027602ca02bc3fb081a0ffc84a8057211501660c1803101a204eca7e40579ae61014205908900fa423a004c00701f203dc010802b1ae60554004908d00ae5404a738e1700b21034202840b07fe4254844908f211601f62df93fb0d21016607a8fa101e63d3c06b8e8100fa00c405f804300a2026484594ef0e8e424439a813f00b2423a04cc0f31e9e00c4021805101d600ac04c908f027e03f204cd09100b3168ca60405780e2001c0aa8055a12606a42c890908013001c0aa80e52122169c0d4400780a203ac011802100363b9402a909500ae0264847840f00b203ec7d083190012053c003908d01ca48ac03c90890826127c8458047020a531a003c0590012053c04c908f1dca001c24f908901fe011c020908b1d02104406b950081ff3b9404c908f000e00ac07f80712a4503fe77280eb0046016407d8fa1001202648478007093e4224a9e805700aa42542078051063200cc90a8751021e0b14398873d0e521de43a1814f0042006c0148079014a104470b908b00fa027c11a81cb20760b340dd907f29de3a0405b826d03b2500482b40078012016407d8fa11dca008ca9e80590012053c18c8055212a0264847840f00ae3b9402880eb0046008400d94c70222011c02080070ea2422c740874101ae01e420890892a3a54da004c31900b203ec7d08055212a0264847840f00ae3b940288fed030203fc8468581025a422424f8008825b03ec7d08181081e0144075812d298e011c845909309f24aea096c58101f63e840c0840f0066014461084112116011c91a40ff9dca016407d8fa11fda060418c8055212a0264847840f00ae0144075802b01fe10641358021003600ac023804121163a0406d83f3025a01e207fc31900b203fc02a90950132423c20780571dca01440758021003600ac844849f298e011c020888d21163a04269841301b61a0403c93bf27220fca18cc0bf00b2008400d831900f2053c9f88fec86330c8c03a80230632385c05f909327623a040618fed073b166c0d44319817e0304a96405980aa425404c908f081e015c772805101d600ac7a7804300b20c64844849f298e108426c84df21160fcc20983238646423218cc0591e9e015484a8099211e015c77280eb073a0c647f683b90843) (q (ReplayFast.packedGroup 6 0x1ac436954e98b6653a2a54c06d295154668c4811ea49300ac0169248aa2708b4114802eaa1f115c188550b81aa05d2a84c7250eb954166bf944caa0316cc325882aa9fb07142e454f989221a42a7bc64b104d05862968160a2471a5c89143378a86185419b53d58d2e4f52997c479265d53be32294eea013020c0be4efda012063477e51238d66448a3c5c78b0ccd53d642783c70fde128aa79c0d502f953be22b86628bff17fca1954eb8f56150c3088844a85707249a8802728554f160b38b08a75f08849e293af0822098aa74c6bd10894c7e3c6881104fe19940e6931ea9cf17cc99454e58caa1b0c2f554e38a1a129aa70c6df1012203c42292270c260ceaa26c6972899535e30d862704d1535601e803904c1534e0e685eaa99f10dc33343bf804e00ac0ba410b877e042a998c6b326614d463ba810b26514d0e35493429f4719ec415479b8d6a4d420cac79b0ed20652122c09d0c6e091270ccee71f46061c70c54cd9e0638dc0c6900ea987064c80754c1877a10d2a4ec22505720dc41a74a43948e17d4521549388f652362168542a35b19148d6548b83aa4caaa44c5f50cc951e61ca947784560d328edd47923b60d3aa30cb15155a075453f54579dd63ea40c38e1ea8970e549b2543f9022199aa1cc1b905a950ce23d9400a85304347814fad9f5a38a40c18ffea81b3ebc80181831c59501e0c781911b8550062158542a7fb069405253fba856020c13453f981be02a29eed3dd1fd94fd6a1c85c4a7e3216c99c83daa3b3009c8ec53ef877a0f6a9f6cf81031637ba9eece1703063e829eac6b30a1a1b529e8c5f30372171a9e7cff51dd606047d453cd809e0fc401747d38fa620ca9e5d275049936066c08d7f0e7542f68628ef5093e42f29e2c267276209329dfc47b0a854ebeaa08266a75b547c2e2841727094ea6314843308624e941ed94830b994e7e9cf83eaa74b0a3c9108296a73f520c2f085c6a34b460c8d28506a33f1a8431c933922ba08148cf5391857e46441a8538d8c02171a9c2cf930c0217120fad48303ea467a99cc85b00ee107499c533da3da077a99cc1cb0b8d4cae35886410bea175495486d2a6031b7423d884281671a5c05952eda8f2476c1a8485b8b9a3e4c0e546178856185c41592271016216a958d1cf09024ac443752e18106029a963c82710654b063409428a55b17cc33252ab8456461a947d28b017a022c1a752698d5e1aec63a51df8d1e0af48ef8558a4cb10cc017523b892e10c42a95239805e013c3ac5237805a0f0c3ac49c986be0d744e4522ba3225022914d3a126c1482e20b83f2a32300940148176a30310ac9474781853608443c08244a2bf512c3325159804a088ca155109814e0214a305101986210ac60b5093871242249c79360a11f4b048df483ba83a489441d508b856a0d54a19508986261ad436950578dce4cf2740c6e726011d5631687548ea718b43a94d738d0a4d3a6b8c5a508d5308624492fe8647101c1914bd387fa4ab216dc15705b52236118920a90b3050ca0348518d7a4aaa414c62f10511d9635d87648b2f052c2cb48398276534a009c0c7002520c6033939081e703cc995482d8c9e50fa412c20d27e9207e21193ec9007182c9d64761856e1d823acc6550eb116fe36285be825304fc09441f5840607d2082c43102091d16060874483770dcc0dd45dd822e17723fec18329851fae20b93fc8faf192c42840b1818202c23e6c13910711f2635b88308f8b1b7c41647c18076207a040c08129d11efe0aa93c28f231b0c9f747758d524bb2208c1ad23210bd620882f48ecb0e143d887068ec308541c283328eb31b0ca3f4755a58e51da1f3c2bd07cd1d4e96094768ea30634777473f828a5352355d22710d21bba301c1670a8117fe91483388bdf150423891be8bcf208c2ea45d18c0618249d545cf884614e22dfc65527de13e42f84205840a072a173c15702420b9c17245a78816034c39440e181c202a22d1c6a70b95167e3e38824897312e426586908253137c07881288b2f1b3c19045938d8e17ba098c029026114d6021813f0e6914c699c81ca8507036405b828324d1148e06d92748a3f037c07f44f381b24a92234c7eb08d1120e30c862304c511b63c887708853082c8af44218122023c31443eba3da07821f3c2bb005d0f460d693c4879b036c23643cb90a60ee60b8802e873b18cc215843c864752341e543198dce4b82188c42708790a568e38666851b104c1fa426b80e21d92126c2950c460a320fec6470501076632c865517a5070631c94568377461c352861d0e010686437913b2615067e32c839304560ecc149412d81ae49d2088c4910ae6154a082c0270056125c0ba855682070d5c19a40ff8106028a059c6bd0a1a4aaa04cc62d283901f6113809280af086c42440519d2e44242249100802b1acc28786952555002609c93ca800f046ca3a8118800b001c0048f4f000a01cca9c4007802a001c84580091e9e13e484940158056001403b8483000f00247a7800500e601dc6b9800708020ff4201908f211242542df954509e65042003c0091e9e03cc772800500de0c4484980091e9e03cc772803300a2011c0598005000e415c0fe903b040241fc07d8fa129c21d4490a806f00464fc47f68015273e01f4846401580123d3c0798ee500a21d443ba874d0f9a) (ReplayFast.packedGroup 6 0x322cad9850d0d6617d4a3741658dbe0adc93581651a6e48b46a84165856e1ad434b835f2b661b049cc886510c621744c289831a6a11fc23e882310221fc48aa862d0bea1904a9686650cc656bc3688335039e074c18b81650e42169a935ca2d147a48b62fa939a99731244acd946b0ae618842ac8163197232344f78bab0c5a49aa65cccaf1aa22fdc2fa885f8f8a48b442f4caf856e468c42e9155066a1f141af89d2989b1c7c58787910ae61a5c62689ef2a56218cad94c4d93762ed61af86c115ed179e65d85e7258a179c6578cbb0d2e2ed432a86c32b6e468a5dac49b0bce123c65d8caf189a1b6465e95d91945179e62686b519760cdc34b95eb19721c7cacd946b23462ed431f88650bea07542f355eb8e3e15cc3c852c58c5a32bc34b8cb90bea448c962884eabb3143423c86b524da21c43fc87f12bae576427155e98bea115ca3355e78c861d52aebc6972bad57960b1820f1091578e1d2828eabbf0884593525b90ca218c41187f124b6322ca95c7910caa1b0c2b995b118f1496e34b85f50c82448c2e986d118f20f742848d8f8ae654aa6c6c49b091e16cc6c6850d1a690cde92d8697093615946c795df2bc611ec19b86b5108a1eac40488632bca528c8d18cbaa947059ca5155e5a34628faa51d4a30675578eaef849b0aca35146598a3519064da41af8b7b219e0ddc1d38c41062642eaaefc6972bc6577c19bcc8d13de0cdc62655e399660adc64155e1a3424cde431885d108a480499b5369842a0d749b492250665577e34b82b7197655fe31691a110ba4804abf55dd88f647ac56e55dba962047c160834aabb30bec9ea55d788f214346c68844abab4f7c28355d38406078aae8c1d52a594e7636c8843108a21bc431939ca9d31fc4a7482f727a9573ea20885cab9b17d42e955cb8c86473aac9c6dd0e0a21c4ac9886e9f470d6c10a86311f454e6e34b84792735558e23c9562aac3020ca9d54558fe21f2c34b94550959514e39d87ed109a5582254c50d08f21a5c3e587f128a612a29d5c3870ca2086c9d55453a8a6448aae4c42102e91bae34b84790a1a1cec37555c785361992238c4710a7d571614d8a78ab8721cc43888110f961994a2984aaab8318c43178b52ab7f189c1494111a8d61884088515b90de44ec84548278ca6109c413486d885a21b2365c47b021a1a5c15a816706ae1b2c2a186150c22456c19c55bd8372090aaddc62304cd4e769ce91a086371a5c28b831b0da9499691d92650aa556e68d086ef0c6a2cdc1b289caa9ef193c38254298b6653da19bc35f066d4b968f0872b25ca4efa682ccdd1a0a472c5b84c3b8d2e18b48d088632b6230ec1b294288167285c51689cb13be02cc89f8a3d10c61954ad855b7ab62218aadac62d23422174900913716011f0e34b8c451a6a0434a7146cb856a1a5c404880f101a1f2c3cc9227094e0b4c19c86cb0c261f0aad9c35f0ddd56c6359850d08f21fe43f884e1259a448a297c5f52a3614bc332536986ba4da2ad7c69727aa546c69a4d438c5a1a5c8d0886310ba1fc4900951b1a8644dc687538d83964ce49c655ad99da115c68855ab98563072ad4c0a504c130ae22b8c2aab4f029c97080870aad56963628690ab471b9436285730222462c219950aab431f2c4319272ab3f12442b98558ab3b00f401d82f2ab371964a35c6c528d5415e3639056866f1bbc19b885cab33203488c559788e244daacac47b0cfd564e42291e1266d19fe36d867eaad355a499444998932155aac8c85d22424d82a10d42110b9563e23891eaab1b1eacac6467f900619fc42292272b1b21c4a2748038c26200a8e8c6e30cb24742ac5c5f518895626210950aab0f154c3438716ab0b311c3cd8c8cab072a443cd8aa6ab0349bc89b557f996644dc651557d868618a29d2cc3b1856311423c850d0d664e92a89cbeb226e2f4224cc4970932544c314543388f6478439594330a864b94676530383721a84981543f88b61914a1f423f81da04e411f54f3884253ca6ebc1931bad55ee9e6947eaaf3208ca96480588b6201489b5577872a4a42a20c6b5288117a632a85e8a7371acc9cd9122aa135424093557590222062ab9c6a12ae318e42e6556fa24630eaab6c03f007a1732ab5c6c509f94fd65b8859317094ee69dc841f25d1218606b88608e6f17cc9fa46d78d2e1f2c3f886d70daa17cc33a87370b89538e23c94e2a74b0f8c27041ad84424d249d293b1035a0992ab4c5f32245559e3ef843caacb16cc325842d10554d362d9934caac71434ab0d1232abf514c251555d8f3a21a2aadc1a5014d555e8ef86908d830adc34d86c09f473e8c19c51df8576477aaa9c3e70d21553e013802d020a10c42c78852a9d31a6c36c847929d11b0623c86c0aa9b44dc653554b881a1cd2aa4c1871bf5551e0868934aa8b109c415486d8ca620aa360c6c110d9550e0b39492866f4554900847b02ce0cdaaa0c181094d54f6026804f0be154e631382648efb075c3be875ca9131904a4453998d6a4e62a26c6b5289954de2158442a89b0acca265531905e2c4a18cc6a9063154be5bf8d49105f0754417552d8c8217d435885d4aa571b14a3255298c761722a93c60d0885549687485a521c1548ea9185a90b4a40baa91d10b0b5e40d2a82c2b32a09548630a821d088a00c4892551d806600dc255551b8bea))))) (q (q (q (ReplayFast.packedGroup 6 0x159461d86d92b7221742978d2d189a33b40b1834b05624cda297c697038e016c0dd87190166126caed8565187656e442e920110c61fc44328811290218b468287bf02c60d341a5861d0c4608c434282c12a26191c69a938d1a864c14189852f188934d6362957b2b6a25ca3dfc1bb0d2e071c02d87190166126caed8565187656e442e92010f7d341602d81bb0e32071c24d95db0166159461d920902c635d2676d201268d313636c8c411b122dea61dcb87188e28fc08683611e051efe9a38b008167071c02d81bb0e32126c2b59109022230ec05987bf069a0d2c31393ae8167016c0dd8719038e126c2b5910918760444abb82b10d1202ca61dcb8719da311c51f809d06c238da059c49b091e06ec35a86970db202ccadc886510c61f7c3fc87f11a0a11e462695d68f7f071c0dd86972b722194431878d0fe21efcad7831317362cdc6228d35105d1efe02d849b2bb61e4432a86c30a9230ec05941c780b606ec38c86b50d2e126c98d82b9230e0d2c30e8163235e1aa43e1915b038e1efc97c830f25ca213ca19919f1a894b9634b849b0da656bc2f986c3264946be02d82b90696461c31181bb0e32126c2b586272b0e153c3878318a33f1cac972933516f5456e37386c501aa4eea6bac6970db218b48d0886310ba48049a38c4116f60c4c6c483630cf251326b9c61124024efa69ac8631a6a53a458547c18e322c3a0ddc1bb16211efe07a87bf0f82046c1da8cb980da0aba3e1c2b905e603d4a1141bb8376016c38f836f0d6a1a5c24d87c30c7a08949a791491ae60ac4344915b27f606e4a378643237e21c43cc87f115220c4c84482d52a3617cc086932514792fd698283b48f87016c38f81bb09360dbc36d94810d6a1a8431c933910b635d4321919f069a0d2c31182b10d121a3c160951f28fe4e34382807310e621c4097853910461f2c2818cb917ea57443e1519f80b61c7c1b781bb0936576c6ba86390d42520442d81c126721b6c35a919f05621a2434785630a9251bc9b08871235e123c54889bb2bae043477d836116e146bea8f95d52885467e02d871f06de06ec24d8d75038218e4350948110b64ce437391af0ac64b4ca8f85490d2251bc9cf936110e22a443f8879f0d6a1a5c18982b321120c2436b85f3024614242f684ff0d9135d6350836f290218e499c81c10dce08ac904856327520c0e32b919f03ea4e3403793ca83771c7c02d836f03761a9424d805b25b60ae41a59187041e4c6c36d86b50dce158c970952b0a961524a11869128de06e4181867908f210dc6ba8651273221cc3c388110c5e20ac2138b5f254f18bc14d94cf048535d6ae78e42886f1ad45e18cdd27321b1c4398ceb10465742181c05b26364b6c8c3820f0c3a126c15c834b25c254aca37942303720f4418186db0d6a1a5cad484370ca24e6443888451aea0a6c52f4d758c0a570c6ba81071ab30ebc8bf44378db6573c9b08d59254d0c0e36d86b50d2e126c33e867b2b520c0cae78651273221cc43888110f9618bc4158439086e128c33186670a1a17cc2fa829b0b8a547c9fa55cf964a56de04e89a88607383c18182f91b9e4a7c71355a994162d4c5e186512732570414d88732b861e1c120819304853606a208d81293e35826c4c363227e3624ae7559786260acc1b2936eaaf31b1ca3f552b858205c41a5546f871229e20adc15b035134de9ea8d36a6e74dcc43154538a72140a9d7c68f0aad4cee3f88a9106264f5457b4bf597ca2fd423c85b326754e661c49374a677143434b945282cb0a94aef405b82ca1c6402d53318626522a02dc05b16214c962e2951f2579456e31e926aa2670d5c324405b80b62a9a516d15b26c1200e248933a80b72aec1c286af02ca1a5c24d805b062619241a9835706aa1a8431c89cb26c248a493588710be617d43f885c50b8e28f49ea951f07a2164c516464986260e1415b86af0dbe5634401944c80b72a440b2849b06f24e6402d847d8eea4d4499481c92266009c037820b2b51016e55d838526c221c43f888731022208c15b86af0dbe1a5c9988b85120a24045a985b30c92546c99285f52b824e6c18b831508fa174c33286d10cc61454069845700b6545a9ccc16506f218e424d93990eea4d440e4926b2856547c015802d0c4651fc34492c126860c9c08d539994be4cc655d8215070a190c9b095c10eca21cc1ad87df1022282c50b91ad084e115c966c23b08854b161ad8760a4d70a949d7525b8c861d92375c10d0dd548b610a87649a5b11ec23c8d2c991b00a40ba4c8b88ae328a63cc5f50d6a46cc3f8952d05fa1b4a4c2d5972861179e23c9431191621c223fc4270cc64b342254165961e059455d847f0d2e2c0431691a110ba4804aee447f8d2e11fc38f8985191a31e4359925b0bcd261623f8985161d3636aa0881c9a6b218c3f88865104634d4a9682fd2b5d32e693585b31479261657b8479130a218c645c7f90fe231369ea82ff2661261634b95b31375179ead989ee848f06e4123447f961e1a5c2f3959b28d618fc32a847f1756322c31685f52342472443282732af111fe1c18bf50c5a4684432886310461fc423f45e78d2e179c64789838d5e1c8631691a10d832174890920c8bcf0e14588447faa360bf4a9643378ad6462a19ac7b1067505962f383370d2e313438f8cb91b1a059464689ef18f2) (ReplayFast.packedGroup 6 0x142409181b90a0213fc340951f0b95266e65782f70ada4d8443987df0936308c5f28c2d0c5e15b443988230f0e1b9415c8cbf2ba21aa4401959d08fa2e2c04e829b0422090c4cd91db03721f0a65fd31b17a9308e248936110e6208c611931b178e574467986c7063132be17b89c0976b048c3c7c6c70a010bde34b95e68137215c35a869709362ed404d8cc314021b6431691a110ca218c42e87df0f0e1f2c3cc87f118f2241465f8c13193e1aa43c78cb108f202cc9ea8b85020e0c3c17b863b05d61cec6578b488f1f327c500856d197a329c9a891cb1691026e6158ac0812f109c22b91cb235a198c22181f90be6026c04b8d3505460f743c794af089932f63638491020a0fc42d084fc995f06e43098367227130ae34b898297ef516442e4bb5976a330c64f869724e6219450088630f32241460987df0936280464f8bf707420e5caef8b492396329a5fbc62d1402327c5fb85a90b4a329c2138457088640540c890ca97ef280408290cf26a20d9c5a44bb58d2e4d84437872b17692f96317842708ae110ca9281912a451f262fa87c8976b2b049398ab0970b1a5cab14b7186c2274e108829b0489215e02d8aa68f7f0c4c9ad479d8ba2423a383c47b0f3910de42e860f22aa1c1a02dc7bf086e274c02d47bf90ae10dc35a805b07021a5c5b887190d2e016c1c086b510ae10dc5b889bb07262c043df8167195e2c3a3dfc8570f7e32ea5b8ccbd1482351c36f82b708f6059c592d4e129d6528a4e9c3911621215e4e9871910ad274e02d89d307221c7a4e9c05b10ae0e4c1c0871513762aec4e98bb5161d274e15b805b07021a5c24d833702c632bc5fb87c50f561e644808a3d188d241634b959692031aa42b595a290af10dc58844ab8436215a254c863234510de8f78639086e47bc480836f00b60e3c35a83810d2e1a841cf936110e21e643f8890513a612ac25449d3946a277c23d86430566564a482c05b07024d8415c928725f2041c52f86430d2e18c4580847b2b8a570a255c8710db61a5c33e867b2b0510de8f7863923de24041b7805b071e1b841c086a103820e7c1d083a326c221cc43887df0f321fc42558437185612a654886970626043484493d105a910de02d838126c221cc40888230f0e1f7c43886b509360ae417692f9250e06e408394bf09525154284890513a612444018691275a10dc27f8549069e083c5b88b252ba22e125b8c09d0c6e090c8e5829b17a1274e5f28cdd16e25704108829b013a090a482c9d31416272c32195c11a22571a255c05b07024d8443887f10f960ac415991ff15220ac433e86b50d2e126c17692f9250e0f4408394bf014e12ac1e385c50be61b4c17c82fb1e8a3ccc7a38dc7047606444e54901a3de18e48f78901120930ae34b89df141642243508d10920b1c0c02d83810d2e0e5c482887310e220443f886a10c86350c8448c1d0c5e30ac3314d43893617cc2fa85c52a3e2c2c99d8d358cae511a480c05b070224144808870920b1ad48e049018fe247bc55d86a500b60e6438183971a6a09b41d086b50d2e21cc437881122764b146a186d30da20c5c18a85152bbe24144808b532b82190c331866508c64a526a1cabb23de1a9469a886f22764b142f9932914bd34de36393249a6b016c1c08a0b0c864d8431788730fbe2044696cd110cc6285e22b8a169a2318bc2f98a170b8a115c1e383109a0b059c5804ced86b60912626c1890165311618993d4947b0c4c086835705a5215e8b283328f7f1a5cabf479da73a1814305942123411e560b187c48ea7190c3a946eb8caa1b0ca6941c786de07020ddc62d2b01016e02d8aa681671a5ca71405b80b61a5c24d86b503761c64059835306d6071c6238a3f06260acc08682d30f2a1bac2b28d450dba11ec6c046eb80b606ec38c81c70dd63544059836b188e0c4c34b82b306a628fc08682d30f3a215ca8d46eb80b602cc1b581bb0e32071c62383130d2e0acc1a98a3f021a0b4c3ce88570f2215cc69b41c7893606ec38c81c70aca1baa0e3c1bb038e1e4402d86d901660db41b583530d2e56e4432886310461fc43df8c45189a17d4acd956e8f7f1e6434b83130566513416985b3021a28f2375c6970166016c1b5836d2b72219441188630376071c3c886d90f7e0d4c1d386eb189b3114ae88b9a8f7f06ec32c805b045602cc1b5835307520e9c14786eb039a54b462241c780b602cc0dd8719038e126c2b286d906da0dac1a98697074e56e4431885d24021bac620847b0a7a1844ac146eb8d6a0c4ca8241c780b602cc1b6836b06a606ec2b987bf189a218c36c86b50d2e1bb40e38605166e272c5b882b30dd5313634b87990ff24e944dd831326e11efe02d80b306da0dac0dd86970caa1b0cadc88632b622bda059c05b03761c6434b849b0166452496d81630f7e31346a28c470dba11ecaed8565147e04346b095851012524c6884c4d8f7e06ec02d80b3269e1a2416092db2292089467687910e2e186431f8177189a020c1334ced8f7e016c0dd80b3269e0b048a4817701221c4c02d9179016521ae32c886a989b1a5c14c8d4323920c4cac54c3b86264caa3dfc1bb00b602cc9a786890d1e1c6424d87bf0e2e18842b585528f7f016c0dd80b32292154438991788a5f0d9ca6641c7a27e4dac4ef40b380b606ec38c86b50d2e126c0e395db0166)) (q (ReplayFast.packedGroup 6 0x1cb444b4b818c9e506a597c9db06b62cba592c6df0d2e11ec5924b61883613524e9d285237d183eac7888c8bdf0cec30786150bdd265e5b08b81132b10b4301498ba3c2150237fc75f0f9906fe0d581be89af262c1a98385056e1ad44ca958d0f32265c26b89d306261a641698ae3056e0e142e8864f237e21cc43787df22764c2c4e086ff15a52e2e17a8502966b143c2c1498b86a6262a4cac35309ae26544cb898b13a7274c54b4b318c1a150a521c09d0c6e453251ec6c705e9274e1bb8a64939f310c0b389e293370bd426949978d6a265a089d2ef0225265e34a8436932b1a644ca47778bea1f5a3b0c55f2a0d06fe3bb81be8dff061c8a744d786a6135c1bd83790dfe1a643b089d30e3a266a37fc37906f60d4c1c282b70d6a56343f887990cfe11dc4e789970d46274c189908905a60b4436a85f3020e06e428484d10dfe46624e9c385056e262c59a89c502ce526c9b049cf86a61ad41c282b70cfe11dcac687f10f321c744cb855f0d46266c18982d30daa041c901499b8abe0de41bd8353070a0e6492d8215166e2cbc22d846b21d9265e1a9837906f6135c3b08353070a0adc35a958d0fe21e64189908905a217cc0dc91bc932b0d4c35a8385056e19fcac687f10f3e1e6426b831321120b4c36a830901da04e420784dd29691d8661387611661263633c8542914f15742af8c328c93059ca0044d78e06192426b871e8ec3085432787648c93135c02d835306f60de43248513070a4d84437887522761cb43b08b2f112f116c2c144d786a61a5c44b83850d6a0adc26b871d114e0ddcaca8b811317085492d48a78e3a135c1a98697070a1ad415b95950d2e225c3248c42912f1ad421b488d8c9e46fa3cec697056e28f226bc69706a60e1435a82b70e3a19fc3248479086e135c61e864306ee1d9410a8b7689af0d4c38e84d706ee1ad434b84370c861d9410a8a6489af15b435a83530d2e10dc1c282b70cfe11dc446958c886f0adc1c285d10dda10dc3ce442f86ae2e8212ac6c70cae17aa124ca43245107f60378bb682df061419d415184920954314409b8e061a5c04d838509ae05449b0816f10e21fc4af38d31188a310a0b7c3850d2e579c1c2936110de44ec43887f11a62448c2f9932917024b1451c415182a20e1434b95e7070a4d84437913b10e21fc43cf88730fd21e3432184d9056e1ad434b8997132a310c189864906ae422418d83092a361b5418385f30bf6352c0e686c70b2617ac68583dd0cae2fc410d87c501e205bc093807f085e1d5c0fe85a7089905461c286b50d2e126c9b0887110de1fc489d815114724b145c0932903921dd42f992290da20c3c284928725820bac34794bf2a3e140a26bc70301360e1415b88570db61ad434b84d7112e190c9b088710f961fc40a888a508f24f5433f88450626184c4c689e2914b30f48998a30912f215c381809b09ae0e1415b86db0d6a1a5c24d81510c864d84438886f0f961fc4452913b112e229c4c584790cfe2114309898d989a21224c5c98b131a2ddc9a881c90c76553caf293fa914f28c4ab489ce912f1fc43e592c5042a28c4449889710924f543548163061e477c1778107016522963f886970b2a166457e95d708f2143489183a1108a364c3308d7891474edc59344d7870a12442b684d702a24d84438888d93822e2c54b44d78936054426b88a3111a2d82451c38526c221bc89d92c51439135e1c2936110e61f7c26b488d8ada11f465e935089af238447289c115a6472c26b935114c9179e4f18a432111145e1c292c52116278a26bc3bf2a9d0bde50889cf0c5e115c21391ad259a1d820a8c38505ed015e32880568137026c0a884d7196a261465244d78d6a135c55c4151996e330c34b862d23422174900954c8137026c4cd8151176a30ac2f38afc82a3266c0a88b1d13a6270a0a8c8570ada12441c0952b2642520424d83890a2e238447289c114fe00bc93291db26364a442d094b1152e1a248c18313021a14041f883ed025e2c5403981510bea180477c45178c860e2442b83810d2e18b428b888d2342219443187df0fd220443cc8c79120a2a4c5438a69012e2a22446c3890ada12441c0952b2642520434b89b11352220443e9273252200bc93288630d12168463c84fd07e226f228bc8570ada54ac990869726364b6c8c38a6f115226a445388a51146029c526820f111a49cc1b3809d0b5216842d288651be638cc71a878708be145c12282a1290d266e42b899b171a2ed658e86970c5a46844318799195e2ed44e14caf8c5a1a5c8d088630fe21f2c15c8aff184702cc9ea830f020e45fa5dac90515312e3642b899b163a215c2b686970c5a274c5da91a093a718b434b88572342218c3cc890510ca20443ef856d0936274c6128c2f084e115c8d691cb08860a6459d8095044a518a4e9c62d23422194411878722961b9415c931b0d52200c23e80a7184632bcae88b8d06ce274a657cb2906ce027471c4c239792574467a4bb590c61fc43cf88651046124435a86971846279418982b32a361b541848a450a122ed2611c6e505724c6c35489a910065744522499b8d2e4d8443887cb0fe2266c17b8afd08f214349ea84a7061e0c4c0838a9717cb1aa497c499b8ada12449b08871195e266c5c5c7f10f3e1e6435a869709360c4c159810d21121b5418482d50be6) (q (ReplayFast.packedGroup 6 0x292a2ffc2150bfd265e0b3847b0dbe56cc431885d1ae62112452c6b50bea574495491a8912b1b8c36286910a0e460c0a98891a82204ba2dbc6390d42144c34b87cb0fe216da424c3c70be649ea3d9c6970d6a11ec36f82b70f661814af047b388f61d3642284a88e7f17d458a472788f61a5c4228809226e2b8a383c51308f61a5c98085e68dff51248d4467f8d6a0c4c1ac93930da917be15b92468bcf1cec42787ed0b6f557c8d445b584360cca2c4c62f2359145e88b84dd8c36447a26bc1c926521dd4a15847d22b217cca8f862304421b4ca3f830f2581117611181dc86d31a9ca48433b88b646da197c45b0ccd0bde14d82ef88c218bc33342d38c86198a124c62f16b107462bf871e8137026c2bf82ef23dd06fe0af83b481370bbc381809b0e3d05ae09f94b482d311742254103808a010c186409b870a28640df82350206026c1c2936110e60bbc26b86b5056e17bc44a889103a205ac0b4824913c6059450889d70c5e10ac9d5858906d216d42db8726849305a40b58891112a126c1c2936110e21fc43cf87990d6a0adc189869921120c2436a85f30bf21a9c31d85c7142206e4317842b05aa0b4439f8009065e3af43a685b5261d074617784d700ae275c0e8816513c5074615b838526c221bc89d833b0c26015c4eb88710fe21e7c35a86df06261a64844879b060e09242f98481039a095451841bf870a286408182ef13820e149b0886f22760bbc962936110de14ec8f0899682070e1450c81bf0136040c1c282ef09ae07449b0887302c60b4c4088643265233a42f9862f0cc6115c68542d38916156c2ab861b0c4e10cca1641d1837e026c08182b7070a4d84437913b06761824107805710e6204417784d702ca2f545938bc7053246b20dfc38526c221bc89d887310221f7c17781bf05ee28720dfc38526c221bc89d82ef258a2992081c38526c221bc89d82ef0a2e040c0e88699070a4d84438879f056e1ad4189830706121fc43cc90890daa17cc2fd8509037e28e4245855b0d4e18ec26885c7020e50e20dfc8710fe21b543cc835705a219fc16981bf09ba1bfa0e8c2ef152d040e1c2936110de44ec28b8a6481370e14383809b14320bbc26b810303a21a5c2f341d185de040c162823509ae07442f3ca2902ce015c50a41d1870a4d84437864305de1ad415b847b14424c0433f889511220da430985b50b6e1ecc424816b02d21c92081c3850d6a0adc4e48699056e0e149b0886f22761ad44e4810314520c4c43887f1211217cc0e885e68207059c08145e7870a4d84438879f056e1ad418381cd0fe228849ea85e713ae095445249c9986e28844f141d18a7621c43f8879f10de0e1435a82b700ae059c4e7816b02d228a444a889106264c049ea85b503a1026e1c282ef09ae0cac04d89c914331a54af34a1582ca2f7a4e4c2ef15e11c1e1c282ef09ae1ad415b832b13921a5c04d8a210e0e27024e4c38526c221bc89d8a150d2a27243a94a1596d64b145144a098c6655124c8d4d10651263e2f98d3719ad1d9669b8d208b131b7c328821b10550bbe2c4898f0eca0e149b0887310221f7c32182ef0d4618e44d8862f08561cde23087370cc5263e177871d0eca282c317838526c221cc40887df0c861a8c31c8d2c92c71a6484448a3838645623b2c5ef0b130e149b0887310221f7c32182ef0e3a1a8c50c8589146a282431784610cc617cc31c85c5078e0c4450a4589931e0e149b0886f22764b1443988110fbe0bbc35184d7143218e40e0956d0b121d945a88c1b12c6228a3b2c643070a0adc31784610cc617cc2e283c7088e10f430a876503160cea4c7c38526c221bc89d92c505de1c7450c8b7b09ae18f488f8a190e3a263c4c885891882228e3ba8a2507ae131c1d788a3268528960e0883f839220fc3ba41d18d6a0c1c18486d503a204fca8447a98dbe0854318882a8bdf0e1435a82b702ce1ea42f74a2182ce2c9250cc4d705de28162af81c0939b40640c88e4085df1c74177838526c221d439688731022190c350863915d62734502862f08c2198c2c185f30bea143c5128d371441273626b86a10c720e149b088750e5a190c2c489cd151650ac10787651092061490e8ac6939b0e149b0886f22764b1443a872d10e620443ef8643056e2d3431784610cc617cc2fa85c516ce0f1c992843d0d8e18545b1816f0ec91a9622d84611989162631c83850d6a0adc189869906ae56343cc87f105a24c0c844416f8c5e11845db85890c2a05ba177c71d10ae144c34b84d7070a1ad450c8b810d4a18e45da936110e621c443a87df0fe2515436b872d0da2041c18785f30bea0bbc99485c50d122d2c1e393250c5e11844e68589031a111a5dbc4610b1206442214b818e3a215c2898697070a1ad4350863926c221cc43888750fbe1fc4a2a86d70e5a1b4418985f30b8a0f1c5db8b81031e27644ed862f17e12e062898b810b12309e2308c14976f0e149b0886f227621cc3ef86430d6a0adc2e8930b0eca18545db89d913b62fc62308310976f061c0c0844517023052516c8750e5a505250cc71d10ae144c34b84d7070a1ad410a8a2d0d4a18e45da864326c21d94438835b0fe2515436b86d1020e0c3c2f985f505de1a249928a18965f17cc1778689264928b610a82350e3a215c28983850c8628b43b28b2f176b0e148fd8b8d90ea) (ReplayFast.packedGroup 6 0x1aec21b4be98712579a349c6932345070e1a38e8127f6070c8ee46778ca2086c1c3835f0cee18125efc39125aa188c38b4bc786d60d2a5dbd2a3255d1c8e39185588f6b46d43da4bb58d6218b42fa9470974718b4a96946923412e0653f829b14c92de635793a128612d363cc82d6965f28b4a184a218726566a50ac6330cea19ac937921e93ab4d9c004499788d6442a40ac45b0c5a160c40a91a09203122c2ad8552908b0deca2f48438d4e171a418c14903f2485a3bdd38f239d1d6e3ad877b27c9200e03d80ac84a30944a4147f7885618dc04e8443080a4d8a3d9c15522ed1eae16083508f3b06247cf4795874a171a3c2c42102ed1d9e05392e104620d3a3a6c0230e7701b408c47258a1e4ae20b6c7250ece05b239bc1b90b451c9ea9386628e47021c05346cb890247aa08ad18d022919fe07694c68c2710ac415460b890a1c8a302c69b2b6517fe0c694c28bd308bc9c8459783f6165a009c3ff0025179e02f883082cb0ddc0b244d78dca200a163c699058d12a601a94da82470c9409144a38c7a447a1f8ce6520690c3636185e8848f20244078845244e184c19c412384120baa04bc0750f65016e091871b00b60c3434b8097048e11e428989b7169a2b621f7c1b303c90c361238479012e0c3409142478d6a0adc12386e9012e126c1f7805b091e144c1f8856b1b310fc634b86df0e99091e1238123012e126c1f7805b091e144c6cc87190ad50c3638c8afc848f1ad409186df056e1a5c42187f7012e0fbc02d8513109e46a42f982470e320c3439f42478e321b7c289824687df1c6c091430d8d864b3c2f442478d2e211440b941519bd05be32a86c307a217aa091c1230e3e091c23c80970136048c02d85131466285461f86b519c21aa431784610dfe34ec24d848f0c720de40b787f10dae51548d4830f020e2cba0b7c37919c211840b7846b21b905be40b87dd0f560adc1ad816f16f20e0c0b28be8848f1a5c35a82b70dbe0c3442284a9048d0c36091805b0a26025c24d848f01361ad430286110c16366438f86fd0df21bd46c385b70fba20dc39b8a1306b62d6c1868a1518490c3634b849b09ae53d43ba424787de048c02d85130d2e026c35a82b70dbe2114421873b27361e1442787ed0be61b542518313078e091c091805b0d6a1b7c15b86a10c720c321f7c12300b6144c04b849b091e026c35a82b71466285461f871f0dbe144c35486390b6e0de43ee881719c218bc1868611176e361a186c5130d2e210c2f34123812e026c091847915fd048e34b809b0d6a0adc36f81232346218c42e87cb0fe221148aa951d061a14349ea912309460c5c18a840907e2184c2bf85a50b4216a46c983ef1acd0fc6309951d0afe36642d585ad1b2a35a41f7c0d107de227491a43ef86be3632186c6970d6a026c09191a310c61fc43cc88650fbe025c5198ce10f3a30fc3938b792396341a091c123012e026c186850d07de17fc2ae8cfb0b4a16841f88d928bff026c6cc871d0b5633ec6ca83f188ae34621f7c6df056e1ad404d8097061a143434b884510861cec9cd8785109e1fb42f993d509460c4c1e3871d048f292c67d8c4b0c5e1c9c3548b910b96085404e835b048d0c3638e8d408247025c34b849b01361ad415b86df02460c3437491a30ad2218c42e87cb108a455430983ef1a6628ec286835f1b320ce42d695411ad10fbe34b809b0d6a0adc4cb89c2866f1f2c3f88b84861b026c35a82b70e3a353c5258a2107061b2a091c47b08f234ca04bc3f10dd217fc04b85730d8a1a5c24d832b25e2048c1af95b310c621743cc91550f3a17bc534871b1201048e04b85ff0ae61b1497883f109221a5c24d86b5056e2e8c02d85130cfe0cdc32a879107320e7c1c093690c5a504c431879f0fe246a42f985eb0bd207341e883ef061a048c280853902b20baca8f85c90c76293a19bc3f11746016c04b85ff0ae61b1497886e909361ad4316941310c621743f89155235217d419b879513a90fc604b85ff07e2126c1958b810e36016c2898a1512022a5a5d1c71b012d2e0638c809696d718e4ab64a258e36215a1f8ca35012f0fc4512869701362e045b58b1d0c5e0d7cad9886510ba1f7c3f4881122aa17bc572809715012dae5c083f1144a026c3178697163a2b9458b95b30c8a57a204bc645012d0fc6512849b01361c7402d8513142a2e0454c863908c20de423583f114ce0d6c04e90dd16d602a423ec07125d10fc6a1593510392059423e91590c460fc4abc4b8181362b525b5ce33277238d25b3c37927b12d6640889ce944b026c4e147b380da11ba393c63b0d2e126c1bb84d68dff19042fa86fe8bff1c9c34b87b3144a016c28985ff160e2b6c5a6d5b308b648ca592d2250bdd17fe38c85fe8f6726e4393c5ff0d2e126c35a82b70dbe0cac51287b302ce265c38c856502f2358c39347b38f6617fc51ac7191381289638d85ff8bfe026c5844a158d2e1ad4189879d28a21b524e7c64508b6198a4e4c6410cc517fe3d985fe8e0f0e0c5d145ff8936272402d85630e3e026c35a82b70dbe0704350863906a60e9c1bd83790e0e35fc18989e5184a2cec0b385fe939327241c186b501360adc38e8a4b0d972ff436f86cb1896059c23d86971a3219142169543101620244078845244e184c7d1833917220d4c0b249c981361ad415b8a210e3a)))) (q (q (ReplayFast.packedGroup 6 0x13528a0c48b0ab6155a4d0c71d118515863bd88c3003645042ad8561132626844ce51418ef6230c00d803b007e4ba44c486a709aa122c4c991358c8633723bdc9671186006c01e803f16d6168c4b485f30c5a1a54321877b0ab644d44b0477b8d5e00ec01f84cf25d214244af877b0da144d68f3895aa17b0c4c15982d0a083251c04d931b12ad377e37e8dde944344d48a0913c934347a44bb4949a43e24d633a920c9187006c3818b6b0e3d006e00d88c312d62dac510801b118626844d286951a6649cc43187f1126a1ad44a44935926a1aa401d803f0da21b4c284830f09a61a3c9014a218036230c4d089a50d2a34cc93988630fe22882699c03d007e17cc2d14a218036230c4d08963129108ee11d904091871c6c033803b007e01ac38c8a211186122429b8567099d236669991a091a7143c35986d491871a9c38c88e1007600fc269850911b2230c4698f458d2a2052510c03b007e122c918806700d6288429b4ef78d02134a779cec91bf2061c7c54ec386da4c02756c6332301366634784d4944b1a0434384d492b31a3c26941bb8d3606ea463cecb2a923e3200dc01b118e25624c0cdb51d86060c756494f828e3bca481c6c52745231e46c88c7144a006c4814943928e016c4ab4903918e240c4a1805b16d6255a4a1cb6b128d240e2898697102a24fc02d894e90fb1ac42fa91a8875b088431d8f44803726041d68659072a08ac00d834d07523bdc149452f928624b41898992875b19641ca822b00ce0194034806b0f2236641d6401ba6361c6432c839504561b9c00d80191dee067c149886b0e360ea40bb806700d614e40348659065200ec01f85490aa218a431591b5217a14bc3f2c94712660c4c4ce452f8d364684395852f11f223dc3f289028a5f00ec01c852f10f946d601d803912fe23ec297888a9def019400c80b8930325244d08981263624d418982b300d2019c19486970076226c8da8ef726164c0c01d80391b66019c0328eef29be4c3a981c35306de0db498189a4a61f0644760530b807646d477a5303921618d44234959929226044d0805b12b12ede5db9122a6030a94a6a52f98b5a3f42974c03b007e14942674b6b8d422daa972c04d0092189c3108296a30b036c8c2446d88da068a96fd19326920772172d3870d520b9296ec13b29594b3e25984c50d21288e8cc8a22997b32f452352cd859a3c1a94cc31325314b060aa81a88efb1df409252b187fe4852236c46d05454a1e26f817a82d703c40b5467f827219fa942c571035149be1ae86eca4cf05740d4525b81ba06a292ac58f0dfa159a923c0f1024d490e37e856aa47b157c38f52338046501290ec049009a0a5a905c665238e1bba901cd45126947fe9e289c29a5706044234cc3998634aa383c7071825327e6308cdb19f2016c64f40a3a9fe028a42cc2cd10b12e262308b88a39f0b2c1669046a36f107c2394d239a462c328dad547113546be6258a4b021a34aa8d6c6a92b3a499a8d5c5f5162d291652285f5149146960648141031a0672691c8571a45467e31691e6a333215c586516991260d84499516599be1b52299c4890a65211e9b986ec9043211c41087d68fcb20d43f286450b12495414c931ca2c3120496e515b8c661a542fa946724e545660bc817509160094932514f8b423a668858e990892440a5dac6951769423e3628491211d20b6213882c971b2e3489e514d8d5e517489ec64f285d2d665ac8872a2731954361953ca2670d9437742d786ca4c64aae82d6a23f0dbc96451178c7607148ac508f8096013c28350898d1246927a2c2a504c903f602780fc9e1304bca294efd83fa0ed275ecaab071229f25e3c2b9178d399631e87009c63433c72081931e111936acf862128d5175e91e85d684ff193413f46718ca219c26f9c36528e536661d492049b2b1204a4648458c7a21126c6c62f0c8e0a6c3c582449b131b1c30045d78d7a175a6c3c6a90dca10ccaa94d818dca1a426bfc6a90dca12442b986c52aad35e614d8588888f2174378443f888e181c21f47a799d22172338c7a71af219c489e4d79a37e19ac3d34d758d76513a3d7c35d0c6a08543d7886702ce1bb433883389ae717c42f583c1241509fe1c185ef03aa490c13f4d698c5a20ea6a7c2211a9d080635483d103ba08041764d63a8120d2c1a686850d120b0430e86230462216ca3f83bb005d358615f822f06a1354e1eb84d49663448490084811662473a2ebc64b0bad353e32c91aa9a974b7c2a041c386e2070a6a3c6e529f11ec633e8675070e1ec48b04d419a821bb269fccdf1aa6142c69f4d458d5200f401d82f09a872adc02d8aa283871aa415c959d0385350691283389a77195455e4d359572016c5524d33a38e273a698c67d0a7d070e0e1949c9a5b191cae34d218d6645a268cc06f016d34460d782329a17016c63641c383864b6a648cabd00b63242661ccc300b63252683cefd1c6133d698d8a7a9943319404d8ca099e72a8c8fa8a7499d344848fa4ce194e647d45504ca99952026c6394c6b994a026c6354cdf8a26215a66ec42b2561317e04d8c5e998b0e244d64cbf8d061a04a124cbd813627d265ac09b155932be538931b15653136560931b14fd311632883870e15310e10d886c987f118c22380cb0ccd30ae55f931b14f92ff6321870a97e3298c9738abe886f) (ReplayFast.packedGroup 6 0x91609f813d218901ae5888aa7070a2aea034c13f024d019e2308c8a807f0dcc8a2403d895a19bc252403b84560a3a01cc39f269d007617f94c8803718643118268803300e401d89550072006c01d8913007e00643ba88f5007a0a6c32386a90b9617cc00e80658d2a472201dc019007e1dd401d801d00ca23cc47b890700ce0d7c44140678bde4894893406580ca00741ae803b00ce20d400c86a90c8e0a6c47d4067803a44ec39585ef0dda1a544a2403b80321aa400d803d007e4fcc2e587750c562454477801b0be600ec493806710ca204438d891f139e245a033c01d06ba006c893892280cb006401e803f0c564fca01cc7e50031007600c87e500ca2dac4b4801b124a255c10d8947007217bc3d68787003a242403382451125019e5b58065003a019c484401d803a0062033cb6b00360a6c492403996d6255c0328039007a0d4c130890906b6224a032c01900ca00fc3ba406585322dac4b4801b124a006448487e512ae251c449821106b6091439785ee803b0ddca6a40198032259c00e806500d6223c38d84730032006c033803d007e01a4138826f0be624544b2845b0b46172429c895d0c76337c15788f70536427a138c01916d618b44b4426f803a223c38d8019115625944e788370fe2258c49d401d92b6006644788ab16d6006c01e803f003225e448b869d0c66191c38d897308c249cc00e886511f2204433185f32a51007600d8019122e191c5b589790c6622ac34e86d900ca01ac2378039007e01a411a821106c60a6c1578e1b213a35dc21c86f28033223c137801b0032115c3228b6b124a18cc455801d00d24cfc43288110cc617cc349426f8036006422b864512422dac00d892522b6248a00ccb6b003223820efc62f04ee09ec2c488271065006631788ab0db21a748d084570c5e194c213806500d611bc4478019003602dc00e806910ca21743f488110cce198c2f98271089a35741ee8827061a09bc0ef8e7884e3115c317801b003a01a41388275104e07746b6488f807625ec44788651022226c01d801b124e00f401f85f30b9225ac31d85890536242a44dcb6b00762694316801b124e191c331845712d5223e01d8b6b134a22ac34e9133113520ee1c1883a910b4a8c4b14755831a06046ed469383ba539213fc21b04fd185e34990b5059e3be21d6c6dd0c2d00ee5b583ad00761f94447403b875a24cc44288b30036019401e80690eaa2424157803b22d240ea3aac3ad133a1a643aa803d007e18ec47e85c8807700e401e8e0100763b441d683ab248a3f5a442c3ad0eaa0a6444248fd8be6424c4a348b3875a1d5400d8065007600f401f806911660abc1d483af05d624cc4ce86af0d3218ec2e494c50be608944ab838711160b2491448b3875a1d54459888585362424a6a836d12ae22144ce48b3875a1d5447e88b3106523f61d689690b1225e247dc03d007e55b42e5862b255923c616782cd1c49230e3549144916733a44a3488f928e255c04d899c91170ad49d548858d5e0d4c3aa83ad27560ad41bb89328eab006c1d68b6b12491a4e16492cc875b1a4c1d6838911650eb63aa83ad12762514ac892ae875b0eb444295e68eab0eb444286430eaa2502442c6950d3625f2349c3ad0c86006c48c869b0d261d5448846938d261f9400d890f122a0eb448c92af10c61fc434d801d007a00fc034892303ba24441898c7912c64f5449085f312361b1c2f586190b911a4e1d6801b110a245448c8913255e21748908692910b0eb44428951126e1a6c5f448858c5a0e1c338835f075a222c321869b0eaa2212443c69b2bcd206e08680b28ce30e1c3384693902624421d6c3ad0dd247ba1d6c6a7230246d41d6862d0c86221c4b0895f10361ae4907816706ca25343f2892a875b0eb434983ad0c8646044478cdd23461a544c9488fa36a49cc34a8988875b21748908865102218b4321803d007e168c353956d0be646d48c0863b0cca223c14d83ad11f9223e321801b1236337448e43ada3ea0eb2338c21b0ce11f9601d803d0d520dac8a2477b8d3618cc94191188cff3b3478a85811e35193e439881105a5158632186648a5f010c33f43ada4da24fa00dc3ad0c9e2fdc00d43ad8ac20eb431a93330c9d0eb6327852f00360eb447d8ec312a2026c4a043ad8ac2193c1d6931b1d8623c4441931910c61e6448288f2875b00e401e877b075a23d23bdc01b0c9e00e401e809b075a23ca369c62d28e5193e2b0852f003625f434d864f120e4c04761835312aa1bbc42e912110262512327c5610c6a25143278367111d193e00d86bb0ac214bc4be869b28e6193c4bb456196d6267400d86d310e21582369cb6b133a1b4c499877b0566251a3bdc52f16d625fc4ce86d312661fc43bd889306a61e6434b87e526dd1dee5b5852f12fe26743bd89570da624cc01e803f25921a144a389630be6172a3bdc32b1285158689e89788a5f1a9c4d085610a5e1b4c4998699134214bc2b086d3003634cc3f28b788da7410400d452f9186460447f85610ef61a544b7852f227e4db4496835d2636254a297cd331186460400d85610d5e00ec01f88630fe21b443698509061e134c3478d450a5d25be00d91b523d245844b751b5807600fc244852509a523fe4d0877b1186006c01e803f0d4e173431d8909230223fc8f488f8a30300ec01f848b0ab6)) (q (ReplayFast.packedGroup 6 0x269423a899101ca0ed23f7c36f03821c741628719161a33e452484610fde0d344c589a3228e2e3c1b0809d1ae238ca4d1d3bd2ac23bf24c5c36f0e322dac67c871d161a1a84230863914921fbc1a681631926071c6a6842b0c5e268ca4082c50dc20a641d78ba308522f4c1b08b8f24d62fec3238667131620d2214c9a508524fa41ec927a97a742bc86582fd20d12e8e8f691930fe618a421082a52982216a5b5c36f03821c740e3856296cf3bec77782fd1db52d8618986b50da919a631784610cd1263632386628f2f475c31e822506de4fec1d091488f1718c436e82110c8e0a6c333883523c22634894455d88561b742308667243e20d433c9128838f0dbc0e0855f0e32071c57942ed842236320e3c55d038e1c64176810d0f161a8431c8cf919be318434f82b306261ad43cb478b8f16282638c8b1a902f0e3c93547f3a3da07723f7c20f044a08ac5c787f317f51e2e17686a10f151e5e36a884f0fde1e5c01e935905a91fce1b08d8c8f17071c34f810d0aba337c31c84a7102e505442b44a78f96515433a84a685db157438c8a13148229242308cdf0e32292431c86a1038e27dc2c183130dae205a0e3ca0911661c6438e8d2308c218bc0e38c3926362f841768a2b0c8e2d840dc878b16d9071e38e8a090e32348c45984610c5e071c624931b17f62924176864716c206e45c7878b813a084414d878b0485071e38c89c316c222cc38e8a090e32348c2308cdf038e2cec2c188190fbe486c61741c791661c7450487191a4618bc23086ff0d520ae40e386f914ce02745b387f310aa2c5c5c284d715fd2d9e31787df102210fc424872696c31c644b38a9894130dbc50248b38e322b52176c36f05720bb4459839f2a551f663ec8540939318f44e480e10df2437a4e4c6f91c6d005e00b83ce934b01d497d420d8412083417849a18c5e11844e4499d96c213423b1c18501e204ec196876303391ff611c87fc90b354542ab80f902391c1e383838507122e4a22ec22108b903be077885893270bb415d81dc8fa31f44a7847fba5fe0f6a094c0430252100493f4521827e14843fd80689243432437e90b29237161c0c1953691f7191422d8978901f4b2c4c4477dab322622335c66b0cea24823adc36b12350036405880f244e23ea005c1eb0eb61d1c056800b001a1df24c4c87517f925fe721823d209d25f60a594d892f710ac8cb92728bc317841d249798b0655d433146138dba184a4bbc1190052072a48ec301123925ce05380a900464d4a16bc69d05ad25be31693832b9525ae0418174812f025c2d84441806200dc213862f08ae11024b4c67d0671259e31d822506e252740e493fa92cb04f417f891f2a2245d2484c277121108fe180823e8fcf1af41f1864b085a12043f3844a803300646b14961803235fa4afc0191b0d03f600c80fc92bb0064976495b803245624abc0192af5255600c91da92a7006493249518032415a24cc0190931253600c93cc928f00648ef4945803248e21f3c01907cd0f2e00c83ca8853006421449438032446a4a0c01925b1124e00c849285530064154493f8032475249dc019222924de00c911c926700648ee448d80321232429c01910a524b600c916c805f00640174079803201e2495c6e70dca05e2493c13f250d24961338227044a05d2426c96311da2132491c6e32b492486938853e923f04f4092489b875235623c0c6470f01011e023889a8fa30c143e843e582ba0f9248ec0f125b90b960ac82e492370ae48d649198d1e422248bc8571951245636e8c428773023c1dc443988ae10e2489c63524dd24460a781a8921f18846b947b18ca21ec2485c697265d07a634a8ba2821f04e4087403f8d5200fa050c1e90141240e2b989029213030ca6549078726353a401c0c1100521ae1c9886a85db1aa417642f38d520bca47fc573211d1826304952091fb185495348fb8dbe3e8a0d6c02503591e063188780895307c425446ff8d621bfa47cc6dd266d23de31d942a91eb1a6484941698c8a05a2479c6d914111f0e35487c291df1a7c9b7486d8dba21b2476c69928811e6e34c879a91c300dc5e948b38d52508a455c62f2a1d21ae110886a84a30ba4128410f81da043a44dc0d12561224e1b3836313c91e9e3d39272911f1a7c9c047e58d8e54f222ac8ed118a22fc22a87e5115e1a74939885d224244f446e445588aa22e445b809b11b9115645f88c511aa017c02e8455035252ec1b5902d1c92437c0c888808fcb1f94472863916cd220e04d88b68fcb237446286af227a21c43f888e5115e1a8434c87e50a12223a3f2c8af0d32235489e88710fe21abc3f28883111f1b5418988b69107017c010850f19be232c46484912965014626f80508fcb15e43f248279eda11247b947e5918a013c0248e988773006411783b88fa309cc0f5875a85e31aa4178472f89da4c22379c6f319be2c342858afa8de72bac573850f15dd0f968fe8536815f056496782e4801f1d243e880af001e0f92375c3b707fa0f3a349c031019a1cca329c03101821ca22e4c6e7057251d2256c07100de1802252c6af0d6e3522241c6950d3a30d223fc64510221fa422b847e889b1fc43cf86b50626258c18385f30dd510e62138645089509ee13b827520e109c67428e7b04e63a32137c2a5269209342088482848318c4108829b0481) (q (ReplayFast.packedGroup 6 0x1e7c3f88103061208642fd829d0ac1086610c821d0c1200dc8924309862e0c2409f86d48ba7204441187df08c618bcae885f52a5a174ca4481eb2a2e1f3c3ea87c70f261bac1518949813a4d8a3cdc611038e1574357871d18b2319c3cbc42b0c8653dc22b8c308db7184438e8aa70c221c7436d95ab038e190c3cb855c8db7071c321855d0db61e5e34c8a408db718440e3864306de1c7460e842b17f6202c439940123ea058c9048b9a8c23071c321855d0db628d4a17887110de47844a4879723d614f4308879b18291e5e44481c70aba190ca1788750e5a27cc2c3894910e21fc43cc8a35150e19f43378963062617cc8de81b90f2d27ce22d81c70aba28d45624949838e157451a8a9c8abb1c740e38b0d0c86157462e842b08c22fec4058873129115760e3871d161a22248fb887310de21d43ef91e10e5a1574568488986de07042af871d038e26e444489f3161a283c2308643085630c48fb48898e3a0dbc0e0855f1372071c44489d9146a277a444c1c70c861abc38e836f0382157c4dc849b0d421a6461a888913ce282c1598313285e29045bc887310e2120424385f30bea17e42fd87e90f321fc450391bd141a1b540dc86c7257a146c16a83dd1406531c2168168986b071c1b781c10abe26e451a871d137528d62158643186a50ba4eac189031636aa4c0cf851301002e13a800a813f275404f49f583aa07a23f1c45b0c8a10b422587e3234527be4fa89e913e627ac4f786950a1e4ae44f349ed882e0bd49c248d98eb208cc01383f28fcf18b446c447593d227bc4f589ed13e2116c3f34419883211d24c1c5f3237920ae34a89828663310c19889c3070a26b2198cc43105631241988a3498931c6c4dd482b93520e0c4d643318c5a310c36f83810d12196438b89bf0d2a31244db8573137226cc3229241085a468c33c886510ba20ac90083310a8131264df86950a1e20544d94c43857226ba61ac461186321cc5fdc62f10221f7c21e88490cc52fe637286c32a152fa61108bd98c7618a25e9d15522420adc1c28d749793474c8fa41af835e072a5d1c6850d1e13325c4c1450292052c7604b83896e15925b5c089011e0a4a5b3c07319712d9628591512b9528b62858a2d2b952d7e7578f87031a3782594c02516512d6e0da81e093f3279c509838513f12d568ff8ac2969f414c16690c28d6f1aec35b86b918f526462308990969b061c0c18ec4969726ec6828aba9653008c1614a4185661aecac94203809a080c03c489f91562d7a3f7c7ef27e20f6c44f4a3b8fbe4784396855c92ff262c4b48e09059e37024b4c19303223b3211ecf0b21a2390c0c98968847751ec11d8237047a388211dc23b1c1125a678590d1209e25fc4b44a1788ae2f424e2cc711a3e2d944178bd8934744042a08c309333285c505499188ae2d7a4c5ce391e0a0634808496da1b23c1424f90e692d30b3c4e242af80e201dc157406780ce326c22d8c96875b0d6c1d6494b8c3a186490e492995060e245344921806e00d40188e04923709cc535490d8d760c1a44fc1b10b99222e5a58b550fae2d3a3f9c167101d1fbe015802d05850eb610a863707591f6689d91e102ce180c29f861512d11ce61ab888a8abb10ac31784611236150226dc0bd0176009403781dc8343068440941f58d6646cc3f8934d0ba6136c36841c78e3a1c6456a8719038e07d498d896716222a0453384610c5e191c14d82110cce20d48f0855c83eb07d438c8a9888531a5c8b241c78e32071c58441f58e3228245578719038e1c740fa839f08521ce23cbc2d1031e0b5239cc31308d615e48614429885233bc22d8cce8853118422b8d1284f308948a341f586de1a8438e8639058a071c38c948116d61fbc0fa8299075e0ecc3ec9149269e49ac156879702c60ac43f993bd037210a413c8a41113e0c4c39c8e2520be42b47fd818d060a2d9ca478f54913f31842308c8e8e730b141898739113e389c6f88305031e372ca478db2913f064c0c88ec11ffa523c1828f368e73382c0c88fe084f31a6439c889f147627dc50989a90dba10ac189862f0c8e418485b8d7d0cce09e4963489f913e0c4c6448c6117661b74215862f0c8e199c41a91e10fb65004a9b8679032244a480a82791fc9227e71481911ffd10a69f4806308511ce66c290cb1b0638cc8348bd32016322463089f7176610ac317818d0c8e09e45a687388fb30dbca4086390d420b1499c8b6b03ea081438e93e910b6070426383af038e1c642bc878b133229041b089211e0a0b34824478ba1c23c54167905283eb18e41b78b6b29021a8438e82c5038e1c640fa8225045608c442d933907ae262c3c5834b058200bc44f896d121a252c494836105d91e2e35082c5290218e442d83c70fe644240b1878b221226420fac63906de2daca4086a10e3a0b140e387190dc20d241a682c11346451c42d933907ae262c3ec894b005e022421081f5049a26464cc8a4106c22642520ca4108c2284a4cccb8916b5264656a809d1c2e38bc706827308c22fe24a5c96d08c226623ecd4810c721a8416287d9005e013402f889f121a252c4c8836117a51f6635082c5290218e442d83c72672058c3708089084207d4126878b96521f641b08a3b142626a4215878a8fb32e0c5ad862f08561f6421e4b29a11a432c8348e3304e62ca4adb8bc89317) (ReplayFast.packedGroup 6 0x87608581030e3a071c11d809504f20a6411e83af043908f63219269238221cc4088aeb05de2b1a10ec10b06de071c38e81c1020608ec04a8279074245240b1931504320ecc31c822504d20f4424786a12332157411e821d1a5e1524aed8a2f12d2434211ec6af26c2337c43890cd202e42e4a2a906f1ece0b2c0c8823e84771a8431c823b233208f49b08cdf10e621c436b811d0f961fc45c28c550626306211dd269238221cc5758ac7023b20443ef8461286a212421f410b8432040c38e81c704760e04085811d04834664575411d8c86047493491c110e620441208ac71022190c317846117f6199c2138bcb05362d8c597424196d2336417b8bdc823b047411ecafb043b0fac5b2411d8c861a8431c86af26c2337c34b887310e21b5c253878710221f2c3f885b7170a46a433c85f3237a06e408e8c19172e2ccc31788fd2259047618982cb168209045d4410b84760dbc10c81030e3a1c640e3811d0216466431c86a11a6e17cc1c08643043a50d441991210e150876321810b0c721a8469b85f3070208740b183450aba135c6638bc116a247ec14d82a6843b466435086392812216c1e3870b10e621d43ef872d08be2b12085c6390d4234dc2f986e70d8e0e040e092690c8646fc439887110221fc410e940910b64fc4a8f810b00561a4448c8579077a50d4563421d8702190c8df887310221b1c3738163068a135c348847715d6203ca1a8cd2823b08ec1c0821902060dbc0e0871d0c721c640e386e7023a0d141a3823d0c8649a48df88730f1a21bc8f088710f3e058c10e854d0cb618a211ec1630c861a842ae823d0f1a21cc8df86ad1a8e129211ec1632332157432186a1047a351c35691bf10e621c43ef88110fe20c5c231943508c217cc93d83c7087e18264df809d14c5118e2319198862f0c5c214887d183e0c4c62d431796ae33c462e882f178908f68cc83170479157623d880e862f46643be831708c7337c5974317990e54bc5f7423d9782339c62b88a519c908764e289a30a8214fc215867d19b22efc629821d19ad0476350836f020618e49d68219038e190c11d83a307021c74a04885b26724fc49c683c725a600ac03994ed023a3c2435691bf10e621d43ef88230e5a118c1b781c70c8608f418b845f0aba174e4c08191108115764d489bd143622944f4445f9156225c66f8ad0862f0c5c4558a7319b2314cae88cd6862f33fc6318d012ba22f2a11ec58707d6506c352423b82061a841b7871d0c72520442d93392a3e4b4c11d820f06964e34344806f00e608f429c83171222140a18bc36f0c721a84a40823b041e4e3411e871d0432040c42d83c70382158c0e386b7032e190c382887310e221d43ef882310221fc4396831708be118e8cc8cd5115633f222fc6b70c861c1443a872d0b0a161c1f5941b0a1e1b3c3668bd718de522c68d43eb88c2116c66643178d6e0c5c1de8585286a0fac6668631139d0fae8d4850f19a10ef65869199114e258c6394317911650d444f423b82060dbc0e0871d0476158a184c6c70a050c0e5fe94311d790a9e439886f102247842b086070c6218bc2a08b50847b53441da82050416171a11dc36f03824b84a40810304321c740e385492bb611ac31c86a110b60a9c11d91bd039653445fa423b8be6170c0e0823b161a466463988a711ea2f6a11dc30304763af411e4303925208f211dc6430d322de41878313076a065c11d941b167d0a9e31c86a1076608142e385f3047a3af4494869916f21e2c4bf8313133211844f3421982060dbc31c86e7071e08aca3b948124d61a8431c885b26724fc41de83030c51040e1b781c10d4218e42af922b02060e3c40b947704324e341f582a68207040c1b781c10abe1c740e38309161a31046718c8317d647d447a88730be61f7c93d83c711563422184c1c70c86040c1b781c10abe0c246008c1b173247d4230887317f6109c6144309838e190c081888906de07042af8309190e339c5f791f50c5e118443987df0f0e20445b894350cce2dfc2f9829924f609e41e38095087d0c26081836f0382157c0e3830924f617cc18b88f518ae50d44199121227a319218bcbc1062e4714a1a4309838e190c081836f0382157c44483c706122f043178461062e21cc3ef8811087e199c04a809d053209e45914317a27a2f3a184c36f0382040c2af81c7061244f48fa8c64861321cc1b781c1078e040c2af8889159620443c387df038e190c317846111562dc4333843f16ba0b5614c809504f10a9e03782a72795087618981d5121908661158218841f0d2c1a6820f0d12188ca9e420fa412452400c4103838e157435788890e3a184436d866f0cfa1e6c0818c1d06263324a7b8b7910e221bc2f9879923c246f4a4b81b905a2062416a41038f361b6c3378611038e190c2ae86af085618bc3cb810317f621cc9b091f5041e17d463c883705a5083e38e821c8207071c2ae86af0f2e1e6c36d84810cde184424d871d08be118c081885510e647d4107821d97a208ac10c8d0e841f17d4a8d89630da20c5418b892f126205ea081c1c70aba1abc3cb862f0f361b6c2438485090219f433c866f0c22190c444849b0e3a1f7c4088613041e174c687810317a208661b781c10abe48ac35086390dce0e3c40b94770cae216c31484212981040e231845f0c5e1abc1c491f510e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ec353863b08422fe241dc6e30d4e18eca7947658dc6207c0bc855112fe092e12592f48ec701fc2ca815309831bac29b841b06d111ce0c38df680ff0dec03f43eb82b24a2212dc5f5155109663c886592bc501fe38d839900fe097c12c8791103e0da426085c680ff1c6c1cc8791103e01fc261836880ff1c6c1cc8791103e01fc258836880ff1c6c1bb83ab074e0ea41cc836d07d61a9c3c8881f04d60d4c24d82350dc6267426a853708e60f1c0398153113e27cc125825b038a01fc386862903c21094483893100ce18441c188a680ff4bc405d8765215601fc47e80670c22229c3b1865f107501fe0238fcb00fe27fe0c08f1293e71e4431d919c87d71c6c1b6839913e627fc4ce83eb0a6e040402f895a93ff122c0bc43eb8e360ddc1d3839906da27cc3c8881f04d60d4c3718509133a1354348853708e60f1c356870d00e6054c31d919d04960e94314842512620fac889493191122a0c556893115390fae330865d07d51d963b2902e93e71a0434187170c42154c0bc45e58dc65394186917b0bc9279e9268f1e938b06346d349a38d4e354a4c7c6a71aa600ba497c92f061925fe353940292cb40ec83f82cd1dc9253e353873d128b13542458574813f1984875407f9d223c4c7248fcb1ee201fc04f49318c5e4c5cab38864925f13a43c8492797fe116c60148c1858200ba453c79b154d09767aa90ad060a417a02ac25d00a921065ca845b1735033630d953880a7014c066480f94a60d6453247fd8f2218023eac02f091a0f12098c1530dd614dc03b841b02621e2e353953e8a7314e48c693f68edb1e2c3b68eff059a41123c5c76d05960b2476b47719dd2420c166903e849318b431882488edb410c77882cf215d0fae3b6911308b611841f585f519951db658688a70bea343c22b8cea8e9f108c909473d8d4e1e4451284d50e2e122430c881f0b8907c693d84230fa900de0198037006236e20f7c6a7270a071426a9139091906762d593b281df07bc023c78b118100d60778841033a210401a876d0ee21cf43a7880f03e2011c6dd87fd1dad03be76390151ffe3f6c79d8f8903ee03ba0f8c1f703e23b4a087c10f1d3a04f4760491d8f362b32486c57524be545247ed5ab08b6309a297c8c1204614bc3b941e783ce078c13c40c181823b2a3c5c0cf0f1523063c580d3019637da01ac033006a00c46d648a780ce56ac34c86d110aa213c408872b291202646a8489f913e4262452c7910d4e168c2e6881f0c324bda44fd0f90cc243b244bc15f1117081c19444099f9e3dd474990e3081243c2444c889216e3d94180906c911322247ab82fd1e91222617f830520c121f617f830520c5216e17f83051fc121263428d98908304ec0a38f56888322ec22088c0907342dc7de8f65123a41b2419c2c90021205e1f9830c801314e43b6874f00124fdc798480fa7ee002479547659fea198481b465380861d92297c6530a5d1f5630082092ae11036068840d24691f463c88659252d1dce3b98ec688070bf479941ef880607ba22fc6c50f22117a385c1410e15117e17a85068807117c8128f3b1d8e100c81840ef85fe03ba22fc66108bd1e5e76384bf2059117e22f83ff20511dce75f86611d9d194e229845f0cc21dca058c6530e8602c2297d0230a5e3cea3b2c0450082397a060c4530efa3cfc81b87972005014e02980c10ec91f3e1cf839307a20baa3e3c58121511e8e5c4894e83df3afc7ef8ff903de1dca3b1c79b161d102603f8762821f050c0a081391e6d033677490a5213a420c0668f5080f73b1c6fb810f00f63cea066c1fb0811011e75980471d61030606080cd1d051e5e20681fb0a5d1d966d88d9f1c46386c6e480c70ec91e2e3c580c901a2386a3c5cdef019a3fc23bec77d0f2e1e2a3cdc46108b62b123cbc0cd018e366a3c5cdf7018239ca3bec0c901a2030c6d247739fe23fe479a8765881a14ba087c0331ce239cc72e8e770286010c08781fb081a4bba385c14702763a7a375c4230a6d1b6e316869524151b3676c827d1ca91ade7788e291d1201ec7ab46a58dc6195421089448c232ef450b8bc28b6f180489c80788b1b37447a187fd1e5514e60a0819c89e33c5c7678ea31dc23c3406987d08807100c29743c3a5760fcc1e184d4894f010c493407b80f6027a08ac141022a4692204c4090a5d106606d8418894b09cc13b8e5288c703c44b2445f9d9e14bc7a043bd8a6e14e426c849b068f1f349bc8008862f105427881530a6d0bde37186e50aed0b566fc818b1f150a9e35482df0d2109e613c82a703f207ac83242a784f241540f7908484f307b40fd81f720b909a665e89fe847f07ecaa5423d8b1a269210ec285043307fc0ee401183e60bfc41c87a10f461d5c3b980110249007609c82ff003a0476a88831c82170b0448c410382160864081871d0d4218e40e3821d047a08fc08e8269038e1c740818219047a1a8431c8a9d150e2b44189936119be1b5c4384269838e18e4350871d02060864085821d047e08f493491c1023a21cc66c8bbf18a6305c41188f52ba2263a11fcb0d233230cc5ed8c7311ea17cc2fa8764823b071c08e887317f904760e386431022047416a82ee847b08f4550838914e508f675e919919be2e345388389153d087610c81030e3a071c10e8ebd0476118c57586f3165d08ee54e838914dd) (ReplayFast.packedGroup 6 0x2124245857508ea45fc1cf873c88eb0e9c0df80350d521354245857526122894260819d0506002428483a925e20e6412d890d08e906fe141850909761c640df85ff0e5d106e35487130aea09fc4af9514837f1c6425d82830a1206fc1f8872e84b70e945ad82f0837f12ec25889a307320ea438c841b0a6e057c02f80352612207c260826b033a0a0c371870f0aea4f4c4af8b5b2a2a49d49e588a70182096c0df910c931f0f943cb8661021d251678f818d1c9d1f46261898f0b451d56375803509861aa4371870f131e172a060c0c11fe900d638d8035098600240ac84c112ee1bac2d142ed8982556203fc9fd00fd043e08782ed1d750f965018755030636c2176c18d1bd5014e7dd8f07030e38ea01ac71b07ca014c01a819d0a121c64049c91d0e5e438441c902e80a700d4260826b033a126c00483530756024c25d86fd0ace0dfc1cc83a707521e4440f805300964d744ae40538f220bb493a87d103c6243413c89a900a6222414d89c6921b2474444902f13aa225e528829b14d50bb68cd82ec81270eac01a819d07321e4440f879107e2227a01ac5090e3200d40498b5d07ca04562e9872e812700d438c870f0e2a0674004850907ca17fc13c8093112e1db44f089d913be276c08a89e2912f130437192bf12891cbe4e089bb136626fc4d881158d2a4ae2049c15f0dd614dc20d88970b4500d638c87130e2a1304135819d093600241a9837f07560e9c1d4804701262d746b081cb0e5e243405c80272a1a24743cb80351dd21dc470d81151fe11e5e3cb894f1b76060c759494f830206346f147979f1237dc0c38796921b46e4176cd61123a07744448a9d135a29ac1768a50812709ac04992751219024e004871906fe1c3c38a86e301260d044a2d3d3129d0cfe4e28e5a8183387c0c68eea8127002438c837f01261a9c4a240938e2a358438786e308364f4c29b833f0582017c06085750866024a5b4d02d21be06447244b6588c642425b1c27d20b12d762a48566968306247c64b3f8e36123a575c6b30d6a1ac463d42cf92ca0b3c165903894831a54428491d8f36247422b8adc80170c040054a3596963eda004c71b0011285e0ac93c2941b106c9f74a0b85760bc2004c009091d281e778818d1c51275670d818d1dd1266695b8999061906fe13d861081db493475b81831b7d002600485a104d603b49de80ed0012168413580a5010e12bc0df855913a906fe07680090b4209ac0528087044e1b8c0d8c71317b103b600484bd0dc603b43618a07036206fc06a87910742249631d8924837f281c00480ed0b4206c43c884af0e32159c1d0870b0ab106c600480ed140e06fc95b84af097a45ac32a84bb0dc60a940d8815182a24baa0d8d4d722f606c43ac49d58e32159a4c0cec7032637da0dfc715140e00242d081bf01d9174e2e9898113aa375c7524a07801216840768655097612f437183990f2218ec2e6824b0a8e15d2501c7551d5127fe6ee818d1d5514be92483f2806f401c01b852e93fb501c71d818d1e0d20e60c781911b751dce1ab8365189d130603b93ea86630cc413c8838821f06040c18dc281db00242d089fd00ea130201bc10f008e00dc80387732046371402180ec93fb002425d84bd13e50fae1f580ae93e718ec9c249ef8dc61b0c8b583eb85ba0faa4f3c1911bcd26768078dfb03163e323b2c9df147e0d644fe4409a06e3fd4330902c84f709ec13842838b5a0f92098c1ff16b5044e6fb818b1f1103b6076811280f7222454140098dc6002409885950e2a1c3c31d828300f613040af815d07690a0e35384c3131e173203dc1310e2618ec371859500120a9414183af07661a9c13591b70e1e1c5424d8575129e537495d911700f651fc40f407b8c7608d437185c7061a054412985510bfe1df43b28279081201ea0dfd2b727c606fc29b4999a9ca0fcc01681dc88eb09e4444847482631b8c09884c5098618ec1b48f930b9a108c30086c3131f05648c493c9015d24c600f817488bb40dc727819121d504c6004871b0d4e18ec0988931256e1b0c32a853707864bc403985f108ba0f44131493182621c6c00486a704d646dc371881f26520da4258841b27c614dc0af83b50e220e443488b29014a17fc44fc765113d04c638d8009038218ec353826b236e0ecc1d783a105560a943c8881f233a4ca412981c5026217fc99e88a784f222244f7489f84f244323b2c9bd0bea26fa3b1ceff03023eca385c61b26191ade30c95ba818312344c7407b8bfe3b2c060900b0d6e0b2c03d45ff8e1617fc765470ba99a06440c78dbe8bff17fc6fd407fa0263b3c0c98dfe80131b8c03f870f001213140ac83772511002603f859504d61c4c371800904be4ff2278d3cf09e219842c6d02d13fe3f2a278d0371faa060478f410f8e16043a13fc6e32b1109e64cc846108b6280a0f7cecf1bfe061c7c8400980fe1c4c387859507520db43b28009256e15d4082951507e6186c0668433061a170c0f740ef8b1a3cea004c07f0b2a1c54387871307560e9c1d487630eca09ac8db804706da0d4c24d881f107615d4486848b2a2a21ac4bf861b0d4e07144ce933d0a6e04dc077827904b6279c00484f084b71984444825b155509e69e789a9135e26f413f89ac81df09e40778dc5279e4944728885b04ee29aa41dc41507f11d961b686e30eca)) (q (ReplayFast.packedGroup 6 0x12942da827304ee36722dac9a31b45129625281870b6a09cc13b8e668b6b39ac13a8f96894b129476e82751cb115562aa8eb9030637022aac18d030237a229cc2cd04722cb2278ca2b1402016c4fb44d58c6a12f610a8d40897712ec7fa80cb1bf512ee06780c91c3d108e34c8697186d0cce2da8333042a293220dc9c71fdd10268f191e50ddd0ff60128c8c852f0acc47741318cb208ac098829687d318b490842958c5a0a54a13411187520442172c6430c822c5a088c2e502220fa437e871f07320ff425e8489097610243a78b5d1149102636284090f210ff621185cf2aa201cc3fe43e982221bf438f83990c9a159a1deca1f143627ec04d89e8862f0edc1fe83e885cb0ef418b84ed02220b9424484bd0dfa225438f43bd82220ef4172440993aa3c8a1dec4890a4e12f437e871f0ace0e643628573125e193428383f513aa0efa172d243022106fe39f8b1883770a6c5a4415f8fe2258a088c15f07560e64088871f08121bec1bd837906de06ec172947d08d64b840df891d0be607c44df89bb1386269c4d9913d0c622d620dfc111037e227a172c5290a4e124437295150aaa1884275846b123a556c1f583bc83774e1c9dc847d0222142412081bb01fe24740f8853883774e1c9dc8111123a163444f415f875611ac26a86e30d8a057c24481bb0d4e0fac46341bb89aa14244df89bb0e3227047a289b282bf135436286e309e2108c1d5846b0b9e0b94039815f02a618041cc87190f22139c0dd88c70d5217041208a2321da43048508f711e26106c8284a2388b62b5c5708ae315b62a2494c8a9e918f2764388c91d0b19135627883ab08d61c7c20486e10df60de41b783a702f21c4424484d509860fac36388c689ab15e426a89450b8615e44dd89b31356116c5a78f128e2305e428493870af225145118539937e270c5c689b289e30eac235850909e2122429c86e30d8a0e6438c892f144a09ec37186a70e21289651289be8a7313c41d5846b0e3e1bec1b78179093615e429c84c324f9227e4df89c3135e026c4d644f188d6295437186c505ca11f41d58399125e227c0df84f102f20db407f4a5587561c7c1bc836f270e05e427889bf137226ac4da89c3135e1a5c15a847b0c861abcac94a2593822ed44de4a1da2a248323d1c0af0d1b1a14346414182821e8a501c6dd2ac927fe3188d2c93fb18b44e749538116254a4f7c1392815279e0aa925a92c323fc4b049e38c8e4c7a4f0c69d1a551c9e317872693b718bc61f48478d3a211a4abc6c712ad126637284988e2306fc278869101aa1c424ecc9d502f10ef607684ed1e260ef47b8441b83ee106a4afc04f09de257a20ac41507e927563739340938f37d411c8fd88007000ca5349c585fe0bf47a549a384ea383a346c68d07d5263eadf849892a70a1c8be4561a38247142b04539928a263c4a991132156198429c490f921e3f2a4cec6190c3a0a3a4cccb5105362f024c7c98f01a2033c851498f9fee034c8174539a05e14e47e649659dd6198478f495b92b6259476581851d6d25964ad818f1681256e781900f03023eda4a9ceed1e42198478a494f828e04ec7ac49459fa63c740c090349263362c0c28d64921f3ea43308fd488131bdc38f41bf81821e1433081bf081123061f3837f1ac22302333d4190ccd243601280a491b324c44ad48c788464e12453c42322b921262b3856b0fa3122c2ac479799760d5c6234785928a40da3b6c4570ed91dc65da8ade8ecf29541ad8ab08eab18b43178a108e7b27fc0c181811b6511ce2398eb3129e3e22239c473129e060c6dd447388e63b1a164c2c912c91cbe15f802e8e23020c1a081748e1b3f3c73784491f8d1bae4df89b5135a016c4d741bb938226e44da81bb136512fe0d981dc87cb2a5c527835d15090b3e1f28f7e85930b3c77182c91da112ce320864714f512c60c381891c6d12be75d81931bd511d677487712106007484b441b859a0072049d0a10126031474843c394220cc622b8a1c8127024c85042838306392213dc4c507d503b607688c684e309ec1388b632131096e74581851cd907c681681bf9e2606347244037837e00dc6d881911dc906fe7f68def03263afa0ced23b23b1024e7b890c120ea3a44005c13d001500de0c6818f1c2d002659f871b001100d615c8766801300d4004826b015100d614180350dc6142401b84b3097e056408b80930e321c6c29b8063037e07c4344870d0e2206744ad81150e5d06761a4861d033907c601b81590e361bac01a86a90dc61f420dfc03702b21c6c3aa419da9020d2c4a98784822b267408a8e3703063eda08ac18513cd024e01b8035098612cc35482e913de1c6c40f85ca806f0a0c01a80090dc6142401b92b70d8619540ce87190e36130429b815f22fe2f9417582bb01261e4497887cf1332236448785bd0c51024e2ba80930a9204520cec035006e4adc0ce82830a121c6438d836b07321e442ba80930a9224743cb872e812715d424591390d861aa41e1810509aa0c342dd841a806f1c6c12d8037037e067414180350d5214240f8809284b700dc23a82830a1215d42a4855f022900de23a81bf103e13040ce8283006a002437e83a707520e64984825b006e229c93e88a50c3a09644864037808e12bc35482c509361b8c3878b5d0d2200dc4c7833088eb06fc01a86a909aa) (ReplayFast.packedGroup 6 0x3f12621ce751fce3cfc801800b1fe9310630e915d0b8d30fe2448ef7240d2d6e5ad85e3095930e661c8dbd03063ad261cc18d03023792616cc2d1b5e060c7534c2d831a06046ec4bdb985a3e023b1cbdb0ec530a6614902b080e4072614c40b080a407a208d349082209325c4cff30d9e3fe20a0c141171230a223ac4751ea127ee90385e68baf175c51d89fa986f403461b8fb488b311646534c29a002050c0a38ec8974330a480649819f6a38d40c38f008ec71d8c8054305944a060c7df8f99060a3cb2201c4031e6d249e5c28b8d1862249c17f8ea11e4e061c6e643ada77a0eb49704839974220e44c04c37830638d261ac149247d30ce7198fb30306402a3cec2cb0f3930c67d98eff030e38ca60ac45b174d23c647882391da92e8677f8ba1182930b60c48ebe822730b408981850322378a616ce331f66060c60a4c299e02063471a465b8bb6196a5edcbdb030a063c7594bdb9f1206247634ba1831a38ca42bcb0d10ae2f6a4cdc489133655aa5cfd48f293214025cec40b02f5179e090811f270e179a5cdcb9b17422e545cf8b9d09061f9a613cbd718592e1e5c390b489a3122c2684c1fa1ce137c7b04c1d8992306260dc1871e0530660aa9288982f3b9470b81871f41305681686fd20151f663ec886e981f085436f9428980f1bf48704c0388b62cd2600d0fb09be3dc25fecf192066063472547e78bea1f9a446d0e10b024042392c6950e4901f603e87d4852b0a6c14a433b8c8a0cea3b9c48111f110be1b28357085e1dcc660888d15792fe61e89167260e0984ab083b49727143c5b0c69916c121a643485ee93f70d7c4fd4a2394462db25a3c62d0a7d2cee61c805b180d1fd6217836506be2e4a3a3c7f50e8d175e51d85d7182128ee1b0835706ca2d1a25ec2b50979224e439886f147621d23c4c78911260d9459d4bf5813a04342868dbc97d7029c3a680a897a73fd47d481831c3d2ef677a9003031a38b259cd3ed030a06446ed4a039c2a3e7c0c18fea8ea338943a88ffa8fa717d43e94915813a10ac3c0488d8d324cc2404cd3d062631fa339c6b90c95183e108842d0dba183c33a867922562232307c42d0dba47ac307880b0ce6454a3fac36506ce2cca3ebd38926da4d7c5ab478998960d845c84747987a0d845bb46d18cae0a4a1d6c2ad1df9091e21583ad06b6091a35ec80d10ea44f232ec42d0856325a325c6af0d7631f22fbcb710f12472a123c66d048d175e1ab835b167114d634a86d089cb1a6c34a8caa848f19e4339867b048d13865e9913c88b3345c6858d0288a31fd4485421f8d9607542eb4169a39a22aa056c3e30c961af42d98481085a2ef440588090fd2208c3fc8451089605a43eb84e109ca197422c85f70a6a24545018747043e02b25e9c86f0e564db21b4c3c706d1111e1c286bb088d19c66358d14888f0adc1af844687370d7c31691c10ce221bc395839a86d317cc1b44b8fa3962e3a223cbd3088d174634a91a2888f17442234bdd8fea02ca5ebc36506be302a226c2b30899181e0b3853f0c0e15023e9d5d10fa627fa0fad51b05f207d25e8c5f512c5250696a8941063114fe376885d2402059c2a0853f0c2a19f46a045438fa6198a123c2470a852f3e34e8eac9797393437e8e3888d3031c2349396978b040c38f4bc3886610c4972802e88ff18bc23f4bbf8eea131c9a142478dbe091a5dec1671b292ee61bd84a2975312043244b998bea1b6a5cbc3c71155181636c869b08f24c4c302403b8cb200ea39ec73d172d0a0e81682831f952d7e07686fd0ba50dd61ba8e6490d3489c4349426969b2d7c5a68df5030236da5cbcec11be2061c7c1498b8cc21e124b4c98b12d237f40c78dc080170314005427d84ee09f482d40b5a32602d230bc61721a5145e2af8516971b3ec477d81871c5d13762af84dc8c2f185c7dd4b87a0fe19848574617a16a42547b1904b0c2e118a5c2ce251dde061c7d54b7986a20dfa5b1c6e50c3618849fe4b5b882e4f041014a3f806600c46da48f19b6a23c470149cb9e26430416590de914b1a9c06a43e5914a29f21aac35507c906bea4181ae883b1074101480f85fe247a1aac80f06aa0d8c5604797947e1e5c4e54b598dce0a945a9c70b0d6e2fa25a7c94722fd12f634e84bc91b303d446c4b3782ce3eda3cbca3f06ca0d9c59b47658eca1e5c3b2835f06ca303a4c8c99116a5277e5b383b49397277c1b189ca947f2e1c51f8361188d2d265a48e94926324c46b54b499d22160473a4b41829204ec7bb44dd89ba545259fc48b2b4d28bea1895cb145d2cb60e0871e965726a466289c293d71ae435d89ea94ab0d5c652426784ce08841cb464f8c9e2ff20d7c1af052128967158dd306023842511c29b17c128867be830520f91c1e4948707180d286e5738d4315f528066618d5493f70d9c59549e9993a317c67b49d7a1e643b42c09018885f275c2178bb8912b225458c494f8a262882285cd3f1a3a143c2858d28848b253c1228f3e938f4394807858121bd268e4d190348447088c01749a3a216160488848ef81ea5722463cb1b15862abc02d8af289e313c452448a594e629ac02d8a6c912b32d456047fd9ad6060c6ad45cfa4a20cfc13e85ce867f0cfc73a474f9932026c62b45cf9c263b7c0c68fe684f709ec9c345558aaa3b346fe81871f1d16d604d8aa6894b))) (q (q (ReplayFast.packedGroup 6 0x27a467d44c5875603fa133c3e50536057207fc0050af606bc13385490e3e03fc262846b095e07c2262c5ff022214ca07fc00504ce15242bd896b020200a438f8b2d06f61bec37b80ff09ae01bc9c64267800a15ec24881af0e3e2d7c13384cd08d61312266c4910dfa0decad344c58ec612be3cd824084cf157c5dc95a6836f06dc5ed8185031e3aa20dbcfed1dca06047d041af835e03d40ba808f004a0014372947d296215248bb80730a9e1544a47857b0e3e1a8c5dc81cb0c7246f49c686290612195c32d41af800a1c7c0d783ab09ba52da0d7c71f095e0014133839906f61bf437d86f7281a2f4c0db811f024203e4036855724be189c3108293035d06de5e9940d0dca122ca8a86270c4211ac2bd8455098a13340d7898f051e497c0db948300de313a0d7c15d053606ba133c71f095e00141da84dd022a047c37c86f5005600a413393f089cf135c2bd44af800a0bdc38f4305804a00a439d80a485ef2fac422811f29520482049c271012629e216ac0f512d5056e0ad8abe84bf044400440e381c64b0212bc3052001064661b82d5032206146f241b58c122b420d7ca7d14d60c4c53441a5a52e0f920aeca5314ce294404d8a6282b7059c58240df81ba056a002c0050ae9027e04f90de80fb095c06f807c81cb198423940af84be01f617b93fc800b05e40d283ab260a0ecc1d183b1000a139c27584e909da499c0ae805d01ba039423e80d70af21b8c38c8713015e24bc2f886a71832248c0da81af10d60984385946d0b8601f20d7c1790bae159c60d40af8dc614240578179252e078c03d8c1718620974252865f0cc22eac47d8ba6815f046407b80ae800b06941d883a307660eac2bc86e30d8a1c643898765000a244406b81af0b7e053ca47930502f204bc014941125be1a9c2eb879c835f523c0a791fd29f64c1430081af025e1a9ca0841af82f206ba002c76523fa53ec3718179000a4dec06b953524be4a141168155051e062406282610bae249c76a82cd0ace3c0a062cbe9290500163b291fd29f61b1437180c5000a140a0d7c56512ca306a002d13923fa53ec982817910d61b441269495045a08a40d785d709260c245ad894d000a178c6188661095d178e42194b68a0705e4329868b0e0e0f442f182610a06175c244879d8aca306a383c5f109ea1c1c2b392fe8d174c9c1e88261095e175c60b86611861194ea5b81550d4e4a22062c6c5260a47f430094fb09b205e494b81e703c6194c03d825d170e20cc0d480bf0d16031451f8c17130230c40a1849b0f391a2e3458119253a140a419c65323fa53ec0bc813702aa031451f8c17130230c424d80d30f3b12942058c1502f51d9637180dd26fe0294043808517b11c1e2b2827107c910be48692de881f21ac149822d2a6501ee3b2840f085e116c03d40c582f215944b280c4831306245c244af895e185a366c1e30d3f0f942528c171c321b343ce8706834b0694267c7190af11316275827a88232b5456883879562026c54e425387ca231c1c4838715350916949802304a506960bc81a50aca0914616811501da2ca41a983a7291e503462f82ff15422a6c5418aad154a1a7c5a34245834a15941228399074e0ea41bf93b1082205e423587108823523c08f8121270e00a403989a525be1042122c1a50aca05e44ad948f293e04849c3871f0e2a269412283b4834b06940bc856708d6247414141a5834a0e9c0bc871f0dc61b142b3895b25261a9c8c4425383fa02920d2c253022215e4389825306fe1b14371825f091249540a281a52982133ca478503078210d2208c17901262d2c208425382f2094c27585290af21b8c2b3895b098a4a22129c1790af21b1438a83b504a6523c2b3895a84a7037c244850322de159c122c179048a271c51a42458bae1d94207823504a6275c22d90c120a240b47b88245106531ce35794450da931c60fe80a898cf523ca589387024201d4425425d98ce09747ae830120cd30e677f8e33031a402a132d49504c92eee61c8ef283df2dfc14d8bee837706ec5dd410f821e07ba345c6830d161a1c2449518973f3b9c84082cd2079179e2f38b9e98df400c0c88e2c831306240c581931d5506266d981891bb912be25781890316370a633c25d05fe0bf47a34c438bfe45cc1da40938126319c621487d90fa27147ac4c6b874e0ec42ff4a3d891213fc62c8501147a1332633d0a7169216047bb907900164312208c4111f5d318e8588faf031638b262fcf3f1baa060c7974c2d8746309e1cc811488db033c236484b892213fc28086c71095179e24485e68287052c0a18f00803b00748434bd79c363e940c18ff096f33e9c0c18e1c911b22348734a5587322de2164c6e72af900767a782c91dca007483f475197421b3c3a8440f97ae2954613424f985a37b20a2c24f04be18a2062cf032122433c74590e521d63edc01981450082031413b94cb081e4c424b2c90f031225947894c5b87562cb262cc6810d06140260dce3718363eda208cf2f1cda3ea40058f9a84cb0884208826498ab426474690bb1ed2002c8384c53934a45da594cfc1097340640c18e4085873f440edce4b030640ca0dbc489291e12e48c4850325122ca416182f500da06dc0ed80b6989f1b1c8ce4c499e3206047e8473588160ffc87f400380861dac3b7875700061cd2623cf0f0302) (ReplayFast.packedGroup 6 0x60c7944085810a1ad435d8b1a810b2aac3578aae80fb02442a8817680ab01542a484cf16ba015603e805507660014081812d260a00141d194810f661c7c38980af03960ec40cf8e3101621e5c0ee8084816342c48488f031c6e3a2c82391cf047209dc58f40858a060212057c70b22f1021613880851082116c1b28bd4810f0d941b38a4e810b3c4c0c98e4880ab0014081800500fa17fca5880851886314c8bb805f28fa1c7c389808716ce4a445d180af24ee11742ff947d296245dc5b39291174609b4a408703026e017c8b980f502c60cac098830d077600bc990877d16d201544e6879718de0e2c23087b9117a22ec11f4055938e0152057c6e70b760f5c49d8421086a4742043c00500fa17fca58871f0e26523c3878085188652048bb807300ea51f407a8b59269e07743478ba3010e53945c580050aea15448bc4087a2ba18ec1eb86a4810b01f438a8b2c80fb0eac002836f00fa0214a588087099212dc4ec809f8e1e1c7a043c08522ee01cc03e80f502ee4ddc8b9948f020e4644002833d06860dbc1a986e707521c7c3898293084207743158c5504e229ac53f8a69138a0acc4234085800a0dbc5ae807d000a0dbc373871f07520e9c3878713018211ac0f8808526ee035433087850b72498c164408583e203045de81f7000a0cf4928871f06860cfc149827704be0504043885708b60212043cc210ae902160208bfd081602c46fd858114f101f6002836f0a92153c2a883a90e3e1c3c38989d5059201f435394b080fb030423581f10b72262a02acb01159a2c3c5e78a9080a73ff41808fe2803b104c9f34005800a007402a805301c6021c03e8beb010a137409089a5095e044a042c01d00aa014c043807d01c62fac2eb846b123a30ca03ec01d00aa001404282f700fa1c7a042c01d000a015402980e3010e0214a478191013e04843798903134a1c7c48e8112813f038c08a85470dca137426384c90e3e1c4c0a84085a9324e1c0428115055a2cfa043c0531e46070400e80050dca015407a947d1e46021c8bb82d502c6038c029871f0bae1c4c4d295c916d2271c31588fd00ce264425e95ac810f015407a8175011e001437294b10aa221140d8871e810b0564a4c811516c6216202ac01d0766014c02a846b010d015600e800500a601542a4851f165a01f62b9871300f901562e985490bfd014e1d4801d803a014c06f8245003a021402a8053074e256ca5e8087923a1d8a042c07500ee0ca203dc68529210156029801d074e0e7c1d64053803a001437283b1074e014c8b98157022a36a402a870f2511015600e805322e60ec41d38115293e48f40024053874e0ec46358f230ba500760028087013e02bc02993b107560e8c38c870f0e26103c9bf80dd1222279c8fe94fb0ae64f8c98286e5003a151c042401da76210bc372810507e62d8c02a85f12a2a180403d81e70c2e03fc330801c81ff1bcc86e408597b20214a9d4053800a021c057809f0ae61b9407f85470a8a0eac1d187190e1e1c4c0d785d7035a47f4a7d93e3260a06245c68981182e30c40a1840b01a6014c9be8927030e09b412594830289092e0c481f7147e3b5447882cd252a010c7504187a6f6061c13b8610835f06b41308be923fa53ec982937d07a205142f5807b00a630c20d6cc1d296d051630085c10a5e17c207fc005010e02bc04f86e507560e8c38c870f0e2603fc2eb8653183503fe372870b04c203fc5f48c1b26f6515c3fa83d1094902be00280870dca02bc2a381ad035e05141da41af8e2a021a0d6c005015e151c04387190e261c541da81ad0dca0dfc2b584c70992092c97541ad813e11ac48e8472829f1edc1c640bd817a1d3405d40af813e001404385730e321c3c3898715076a0dfc0a793b108d602bc435806f04d61c44a47830503ba024a0a7c3b50ae61b94076827b01fe186c313843308d603340a7886b120e06b492f83a5178601c49e385e4829f03b4a4780cd017a0f4404940ff8dca54542ab86832a31027e00280870ae60efc2a4854f07fa03fc98291fd27c604b41f9814f29f60e8c38c870f0e2606bc20781dd0eb2180413887f5013d06be8fe94fb025a1ecc0d7830d0612175c04fc09f21210c268fe94fb260a21ac0f192ff04e22e6c30889ca835f1ecc8fe930507fa0efc30085f125be072c2eb84e92161053e1d580ff810e03fc38a83b481ff00142a880870dca03fc0a2c7190e2605141bf40ff810e1c6423580050a92021c372837f0e2603fc07a863b2b9103fe48e81f0810f001437280ff260a47f427684c50e3e1374299814f01ba4dfc48880a50c7a009c0128087010a0f6c13186a10e0254fc2a28538829f03fc00281af09da131438f83a323fa137498286e50382151437c814f0612139a029cc170cc2014a273d1bd24f6072c01683da861347f429993050d6e4d2c93d886107b6547c01592f306121b320a7c71f000a03fc27684c503821bd437c84dd029e47f498286010fde139a0a7c0ff23fa4c14300871f000a06bc27684c50746070437a86f90a8a137429986e50d6e4d2c43085bf029e13ec9be414f829e22422dfc30916b61a7a29cc6010612176c5ec4309861215ea299c47d24cd140e8fe94fa89db00142a48c5b01fd13ae1b2835f1509061e72b8da1030e39a2274c7fb208e3c0c8488e3721ae437c21d8538899b)) (q (ReplayFast.packedGroup 6 0xd20e5c8c7010a190c44a84830da506f65248a4b1466284c5db8a2a8363190c0d891bf23e21aec4f841b395c6115c56941b190de1cac0cf81afa346505c34d89dc833f067c50841ad958e2b4c4438a9c833f28a4317887310de20443958663255e0cc20c8c87310de1f7c395935f13822b8c8e58a64831304ec0d141878a4a30fa0a8c57f0a15053e2898b2e802304ec008414586da2d62077c49101dd050e34a8422826b470c50a920c82670e643e74129827e04a2096c401094d046e1b289e081df0f044af40e581f625aa06ec02100be046a060cae10127039454f408182f24eec8c3406986b60d9c56040078756001a023c75d00d100669bc89ee800f001c002837901dd001e002809305ba0de400380050d520062003c3a907320304002809305d20b74170800706d60de402386a90e3e1c4c38783eb0d22037404080e1052604cc9ab812c82670a4c2ba848b025b09041f290a713ae09dc5a440dd800a03cc16280dc820b1a543f340ef8dc61c7a06ecbd3281a2ca462f813d08c63e346f38f9504720042060c093000a0dac16e86a902f224ac2a780dc813f225458e409387520e64002836b020a3c8c04f804701c2024c040800706f2159c05480a70ae609ac0138025004604d41d387130526030448e80ef1112038c5534105808e027c97080e10e210396559809b15c9037e5038ffe8183077406081e500ee205a04fc00506f2027c2b3800506f20dac003809f07323c8c38f83a707521c4c38780df059e1b8c35485450a8e18a42b5825f020a134a06fcf23059e1cf414985670dc63c8c5a686a90a8a1a4415d80e481830f4450592b4813f00141b583790d5203b40bc892b073249441d480c10e3e1c4c38780d502ea02245b5833f04ee0f9412f84d08033006404f8690800f188c312861d008e556c00340dd8d221c3c0494007875200141b5812d028604cc049862501e60b741708379008e1aa4162870f07d61a4400c940d17a607dc06e80070116254c06f80af063a1e9462f8b290086118c5538aab11621ccc28c8fd0800f18940798143000a1aa4348801917a6001c12680af112d001e31280050d521a4400c81430c4e188c30e804d0366001c24c822d092615d2003c1b30c4a00143548691231212fc1f7807700e61d6491b800707e5050e31186250c3a23ba0a0c1831c2504b61d4800506d6011c049812d1e4604cc5a68703058a0b3c1d3873d0286254c127827305fa097c0a081bd029e1e820a1c00506d60de4049812d1e461c3c31286a90286504409a89610acd050e002836b008e0de4049812d1e4604cc1d3873d0e1e0b3c31286a9028608a4116824d009a097c5dd8151091a134c34883d71181050e5a6889701ca06cc05741338e2a024a097cd11141608ca096c6230c3a001435480ed0e1e09fa06ec14701b9037e05f80b8812700141bc871e808f0ddc00240198a8a2e0a002c0050206024c0238019000a1c7c1c880de81ff0d8454b4093803200141b68beb008e001438f83911ac20064049836d27620e9c1d48713237203842b380a9014e15cc038806f00da009c0e581dd02660fcc3ac84ad123a079c444889708e903be8158fc903023c42058c07500e61802049c093008e006400280df072202c206fd149221102c6002804701260064a5d89370af1024e1d4800500324ec438f83910e2646e41b680e1074e0eac0238d610152029c037806d004607740978093022209aa02ac6890d19011e00c9561008e040c00240478032001438f839125c20db41d6401980aa00140969149008e47f498280b124122f141a6861d06961a146b081cb003102c61d5804780aa001409691490dce011c90485d306961a1434482c125124a4c4ef404780aa0014373836f0e3e1c3c1d380ff0286512c3429289008e503411e891d1f59011e0a1800506de1c7c1d4812d0e2646e437380ff0e1e0154a2586852512523c115828f026e01d4a8c914929060ac41368353020e09ec381832b01be02c40a284c7047a011c5eb845b153e2a241898ae0808f011c49081f7030e06240c8838b05fe1eec3db87410b4e03ba0c8c0471242064420d8c29252906462c08e3d03063ef20c4c18907160bfc3dd8f6b00b23dba0c4d0171f7e060c71f418794a22a0c55682d7284e08e443287df1022172c54e85f308c21c9a0a2c3a906562f4c0fb83cd165212ec62f828305860e2c17f840b0f7a22c4399414380aa0014096914906a60dbc07f871f074e1c3c373827b075235840a18a03000a0dbc38f83a701fe523c02a812d1ac21b9c387914906a60ea413d8107028650340a2807303ba2e0444b862d04ae054425b84c90d220ac44238a4f053629a20a1d48f0286051403981dd015e29ac5558aad112e191c36d85f30d9e2de45c440af815e0bfc17e8dc71e4a060c79940af815e0c047078fe303063e5a0a8c6f30ae615920a2c12109924a220a1cbd31652317c17f889681ff00141b7871f0e260e9c1d48055025a3584076873d059e2d3412f80e50456512c92e91b901fe1a14347810509a615aa072c0e5049e0bf448d40e583ca4ad40ee8759021e01bc8b780e482632ce49ee412d800a0e445e240198b8e180489c8018820b16ec20c80e5021d03fe49d856681c72aac2878aa281bf2a9c58683131521037609e814b1e7902c645a88ad0626236a057cf391b9e) (q (ReplayFast.packedGroup 6 0x3ec62c9490821f4ec49de824d00de4b7a034c069021e15649d882a50c424d220cac0b10ad24c6c0c88163034a06b45568a9716322bc45698a65062604341b0809d032a0a5a0d6c6430e06021498d81ac83cf2a5457781b526a902c6381808501621c0c042856900f6124401c81e7155a2a5c58c8a7f11ea0c4c159838923ea1cfc43886c72875079e38180850363190c0d6d2d1024501ee381807b04da06bc44a8a1b035a4ca40ae836727122174890926d195e2a7c04d8ae0816b02a49fc806f016906b63398643035906be3398643263606b60cf8704834b0e3c98d836d075a051203dc6730e0601ec058c1e7112a094c1f28695073606b43d38a9a80f715a40c8807b00730dac15c88c322fe081c1cf803925aa520430e853080f719cc0cf91c11d7a24a411d814300f64b8405891a310ca218c3c387cb04960e245b88a5080f719cc8e0838100f64d3a0cfc87110de1f2c395823f0247120c8d1410f8e4601a203fc07f18721d4433083af006d01a62e98473021e0ea403440b194ca2c6457e8a9715e22fd4569408f8c861c2409191be80d3198416740298ad2023c2c7806900521c6c2f9858f0ad206f44f58643035e067c0584069a97e124428084ff0d8e105c300884b00e64f0a014c71b011e163c2b48029033e00a42f98069047905861af84e480d317cc3ba86730c861c14437872b10e6204412481610cc601a43b381b3255e29620cfc6a90dca0dac0c882b90f86095c2a5854d0d221b242de85d91d0100a62f98121023e52c4a4f807500e601b401480230c02214c052861b24be08f43218191033e06941da8299058506963398381074208a48df934b0bae09120cfc62706a60e641d482450da208320c8c955073225720b0c6430e0a21bc0c881610e564db4568416183222b4a091c6b9154502ee50789f926c102c613480b12842072a058c1bd04d227e431681cb10ca2044a7783bc811f1c6c05d889f033e15a42b680bb024612440b080b10a9a17cc1388381073e023c1a2838f0cb63a042dc85bd09ae06c44f28a130eda287a0b0c955113d048e0cf80bb07320e9c1d4889f0ad215b4248836d06d625742a6834101622d6c20b81230bb6135c2dc82c8824717cc2568601279608244d48b2b135606c45cf829b13a102c627e84ff0d8e02c48d840bb8e3615a40cf856d09221b94127808f0176048c13881a5046601d419381610c020bac8bf80fb0b7a460c2ed95c8846746c428084ff0bbe12b449641a58d5212444a385d30ab2135c11940bb811e17cc1a9836b06ee0e9c1d480bb077e06948c183e716b60224126824904be280464f8459284e471ca77425f912a509c42e912106050836129808523810696354820d05e2135c2de8601275a01d495940bb8d52124437289470ab208341788d8109ae186c31386210bc212b4147955b01760b3c25281a4811f0e7c1d0839917ca45fc5a78123072e0af48c1817516b6105c04780890c02176c148424f8ad2067c2b6824f04ce097c4638271892225548a5817129021534166425f849e231c2b4819f0ada0e84133824f092217cc4aa8171071e15341388037124a1e245118d07174230e424f8db50876092412f8cfa84f72a6458d8313155d099e1279395033e17cc1cc83a704ce280431691a310ca204464f94ef08b1099e2b4856d0be60db44ae824925c2097c6aa91af18962e4464a8cfb013a0c4c6d9425fa72a468c43288630fbe20443cc825f04ce09eca778c6d120a30ba13dcc61120a3092133ccf9171e345a127c569033e15b413385f304f60b4c241862d049e468a169cac1152e2bc41ab896c84f715a42488955229605c42a6827b29020b3601783c5082e253494d915d076909ee042827a84cf15a40cf8267112a0d4c2f9862d049e1bc2133c56d074e0e641a985f306da2574970826701bf2a5c5568b1903660c4c06f426784921f5c127c86510c620443cc87f105a606dc1278457150e258c54e41b795a2115c570419f8be606dc38d81bd13d6067a12bc9550a96153416a419f8c861c14437819f0e56072e8d1869b0d2a289a0d7c64313d61c14438886f0fe21cac0d78a471452448c51841b78ad2163c38d81cb04ae0b3409181b704ce25a216ad14b02e20c64a40802f0d92177c1e242678eea4b820dbcb4f0ba625741d781b70eea02d413342cd83960d4c1b583770be608f433988950d821f5a05ad3b1014e02a412680250169095e2b486e5073e0e645f28b4f072e153416b41cb8396095c16681cb04ae15a42a686e505aa0e5c16bc969277a4b84256865717d10b561c785690a9615344b4827184e24b82166c3ad12d10b0e44a8483239109fe55f8385155509ee2f98381238221cc43888110f3206b431782d308ae093e12781b284e3452c88b91790796196c1e2425f99b6340c8e58b6c84af0d4c2f98085047a0914906424f953e2a2456b890515c1092e5348a75103629ca122c87110de1f2c3959427047f2a5c57e8b1910362bc211ecb1b15aa2c7457f8bb715e5072e2f985690396174c3b189552762231c04286430366120c8d191c910ba0a6489091bf0702094c1da826f18e108ce2568b62845b2b5422b8ae4845308a454c8b1d150235a4561422983ce050c35791c110de1cac8d18ac114fe1ce454b41cb873215a44ae83530395079e55f8b1915de19dc53e41dda93a) (ReplayFast.packedGroup 6 0x24ea8f8107297e091427f8207020e0582047c0170ab6023c049409f82ce091a049c09f02360d7c55f8ac301262ae208dc3c7284e219442e87df2242069404291c104fe024c0c34109956e026c551408f802e12d4263855b0b1e023c084815d02be046c1b28a9515322a0c4948a1882bb04240af81dd023729fc58e8b07152e057458c8aad02361cfc47a41dd810a0f1ca13886510ba1f7c890920d034b2b54584822d0739057e1b681a52411042615c92db06e20e7c8bf408f802e12d4263855b0936163c1e381dd011e03fe04380ff14c9023e2bf8229011e04245838ad314ca2a5c58c8aad0492252408d873f02be1f72084c4d90c5a1f5c43288630fbe20443f8864303ea2a944678acb160a2334547896306260acc5b089db0bf617e4423810902f507d63eb88650fbe102452b89491589023e114815d0c5a1f5c432885d0fbe4484125823302c6023c1c780b50aa9023e0478ebd22c207d2125caf51592252452d42338fae2174598823283bb005c263858f03b908a656a8b1d161208a45338633049507760ee836b25c225a2125c09d239a4d8a122c11f27b604820eec36b03ba174a11fc36b17c908f6a8f836b05724c6c18c86c905e645fc2e183d1073e4cb42f64229a6da4d7c67c420996322bbc3da806883eb2a941c48a76817702ec50940299942343200bc029002e27042ad89b90e361d544e191e7136506ce243860a82631a548d188630fe21b6432085f503ea07a2044c6b10411005e014855b0b1e1c6c0448b0724b205742448b19163a2b4c08d8895002e2ab208dcad30856190c36384fd15c606cc1ee943d2279005e195862f0c86237c4718b19093606fc58a8bc90b6629fc626838f152e06544b1884d269e2154243848514ca1f7c00b861281131c6c014855b023604c45828b09030e156c38d8b09160a1a548d1885d22424d841c088650fbe2b2c2c780890452472c0ca934f14b904c638d855b160a2bd458486950d66468c431885d0f321fc489091c1070204c40c3cab901362a92098c69504522a3c1b28aa50566091208dc0290ab61c6c098823d0d2a468c42e92012242046c8a18ac50d2a468c42e91212402450c38d808901271a548d1885d240244848a1809281131abc34a91a310ba44848e083810b1e156c1148195047e08ac94883510752061c0bb8089049a1b440e681e915bd061e07a80fb030d08fe34a8a710f4e2a7a0cac6850d12179c929411b8262496456a819502c62d5408d823f0452452433d82b114ce1e241a8891504562a0211fc6952346218c3f8879910ca208c125822915320d9454c8aaf04f608fc4b1424b873e0e641c78a81155e574458b85c915ca2a6413d845706ca42ba11ec71b15a22c6c8f48ae0832b1a548d1885d2402469a00bc42b013a1fdc10b8213002e1112098d259047a1a548d1886510c621743c387990fe2480489081310ce645848e08ac90702092c4bd819502c608a48a48a8d14b61d1c5b88a7504560d4455182b10489092e8b086952346218c3f887990cfa092c55b83851545092e1c0869504522a341b28aa3048b258c189823f8be61cdc1684131a40208f434a8aff15aa12045d4897b1586058c08d822922922a64533809d16e22a0490480b5155e09ec1d38d5711d9046e0b1862d073e0e841cc838f15022abc0988a9904f60d94159811b1ff504c6a4e81dd14ce0a6c098423d95a22c6c89a8afa82bb2c74321815c84672c144158b08845317741b58081178d073e0e785d4832b2b2455b864915e905765838afd19ba2b4a014c029032a1c6c4e14029805252fc0ca87550ad2163c11484910a021b1c4e089bf137a072c34a91f302ba218a114c107138226fc4db89b517ba072a104c6412b9906560ca80290b1e52fc2b482090922319c48185010d8e02c64638aaf162e02c498d81d5150108260ca8209041b1c6c58e4209832a00a4083871b040f2b5458d8aff15e62f7495741958052163ca5f8569032a1244633850109fe1ab436383dd040e2c645568b15037e026c5e48c4c840f081c34a91a310ca218c42e882322421f248e08acf155201ec3d38cf4840f2bbc55581e7110e4c6c13f41958052163c083819516322bc457e80b3037b1fb4890926d15c506560838569037a52c40b0c1952636079c34a91a310ba05848908cf283cf2bbc5558ebd110d06f63398107032200e4431885d0f9644848e0827f143602cc0d6cab501362a820cac03910ba44840348a1b02c3217489088630f9602cc9368ad680d32bec9368ae08073509c0b091a2805306b4034871b0052065401c84f0835b01a42b4871b0afe163c0ca8a491496284c51589e50396219443187df0fe206b424889f709e20c4c5b08963032229140b886c70a02287c94f84571156127c77841ad9496072c43187f10db228ac44c889d149206f451985fb0d6611e4286831b058e364c2068d66832b01a44df89c117ee072a0aec9ad18f226f2091c1cb10ba4484517406980d200a438d810f0072231a087ca9915e62abc58e827b06ca0434159862d108d02c658d8b1d03d22c5a03fd1ab163501a6014858f00d101ee4098c79157901a603d87030c8602140588195112a01a4994850502b901a644a8703010a15a4248812310ba219c890876923820e040348163021e0d541bf92e100fe079a087c3fd054a043c132808902ea))))) (q (q (q (ReplayFast.packedGroup 6 0x17c02e804f0042007c024806100c6091c89c88ff0b6e0cbc0be88dd11ae234445c85f502ce1c34462432f80be01740308063048e16dc47f9139065e1364179831b009a008400f8049009600ec46e88d702ee22a445b85f503aa41dc7f48f4d1cfe3e7422d93a6848f017c02e804f009a0184031871f11ba23a444188b9116e091c1c0838f26c222a443988231022574446b85930be627fc12288a0848f091c38f88dd00be018402e806311d2220c45c88b71102013c010833111ae17d45e488a925564a44002891886631f9431191870205091e44080070222091a197c05f00ba06a2194c8e50c5a017c02e806100c615c42b688e911a2479c462431b80ba018c237420782ce081a051c05f00ba018403180a30d420dd2186c04f00963004883430991425274457421f916e235c46588c51152087c46843058c86199a17ed1510e090bde7be910309be4442179c39525ca252c8e842f18d2a468c433872d05e2261c082897085e3143c6018bb512e907d6a1886af03e9014602890fc85d7013c02491051d36112488742dd8c8a0cba16bc1010e5e05d216ac6af28ba4d82097cbe5025d0b4e14d90a8835f06bc3ba42cf964a1bba166c35f164a507a164d41d25462d82163d0f720fa09cc85542c38c8a109c22b844e833f16440cf42b1901621cc49a853c83f707dc0fd8664852b1c7414a41af87ae06ba14ac71905290a5e35185c50206131c11f42958af2157ca2d87610ae60a4626e836f0ec21374003889e80d7202c439914280772a9c01d89bb161a0904002806b1622026ca188abb10e61b9c15c931b104629e4ae88b0b28ea15ea035c9bb007600141208b0d154e23540358abb07224b9c98d894114be29e436187d3161501ae0358a790cb20a443e089bb154e2c34316869506be1bb4432886318f22c2c56e86c308fe2b32148c06b14f20e4c01d89bb000e1c64587835f08d62474865406b954e0adc4dd8b0d07061f04316869506be12aa01dc9bb05222c3c01d8abb06be01ac53c8869154d01ae4dd8291161e00ec55d835f00d6297c14a8b110c8648b4553429585222c3c97883930f222c3455386c5161604c457b406b82ca26ec1488b0f00762aec1af8a910d3a0a541c9806a852b2a441488b0f0d3a26ec01d8abb06be2a9c03589070f222c340e68c3b161500ee01d836d052a051453c429585222c3c14b8b1100762a9c4dd91f510de1cac98c8294852f00ec553836d05222c3c1c892050f2229e458689f5161500ee1488b0f1376297c1b3829716220e443c88b0d161619045cc81e905320a6c0e6803b14f10a5e8f78291961a090438c829106de145c566824514be0a5c98d8102852f2a9c5808b110d5e29e41c4912e85232c3438c829116210a564b38a9083cf1a8c2af81e70ec10a462da8aba80d72a9c0358753162109ee20593fe84e303ec9794269a46654d20d2c1a5218d099e4138e6284cb1604863425f84220a6c4f142579fa616647e542538c8e17d42a195d0849f059c3f989890cea19f440686030c2a183419a424d9556075453e424b9626016c5764249953e07fe0828aa8839707fc0e5401980321f3200bc5910b16005a123c04b24ad09164b38102847b18bca774233885a18d4607885d122508a61af88068447030c068844e841b19045cc4209839a0a6401d4145871e05149d8826e8247048c2d8420786be458c10a87af0672203469841f5a71e46a20f3c8d909a1077634784b722fd072e1e88992837b0ad434e835926e602620d8c35f166d06be1138222801f031c224800e834b137c85f419f8b16048a0c8c107047d057635d865102b9061e2f994ee82d3016c54141618d6a1efa0afc647052905761c489d282471c7400b411b983e436a087cac116322bc402d8aac81bf1224ab540178b4a005a069c1671581024e3f8862d0d361904a4481e9176a546c2fa934d03d6011428a866305f2024a05dcb051a6a2ba2058cab315c22b5c02d8a9e8127034c4be408fa3ce2b8201cc35f0a7d005e38d8039002e0f1c047809309e209a40e5886510ba1f7c89080bb11560ef2049c017011e547c2b48039012602c42b694650d5a270436081ca816300e44e08039011e048c049c017011e547c2b48039078e28ac5258a131492024c519856d28ca13fc36389f7297e4abc0c88863148a05c43f88963253e08fc4f2409394921a5c52595a11215023e00b855b00720f1c04780931472291c3aa8a11085650c443987df078610f2049c3c7011e26c409a89b8811f292c5098a490d2a468c0b48a1e80f701b405c40398e3600e41068895011e163c00b951f00720f1c2b4820d15e201ec57e84ff297e32fc08584d7155a2c541958191037e05c48d88bc9253e01b462693bd01bd01ee58c81bd121500e60498017011e547c2b4858f078e02c465f94652306135c35688c700722194431885d0fbe44848e0827f0d2a0e1c03d88ab153d02c60498017011e0f1c087811b0d2a468c431885d0f96448489e80b082372afc1af8208821f2b5458d8af315fe11449574093811e15a42c780930a960642058cad712162b62049c10f0b1e005c047951f0ad213fc04980b1010a06440b8929f047e06c2087c0170b1e023c2b480930162021411e84832346190c0cf81af10c646fc670892903ce1f2c3cc881b120a2a8a058c10f01621aa415c84d70479) (ReplayFast.packedGroup 6 0x91401b830310e61e341c0804914c629f4a988aaa80930dbc15c81c70e3200d431c8245006e0e042bf931b07422c142ae81630d5215e40be848f14c629f437982d2806f15fc3218bc7006e058c382887110de47849a38b050fe21aa466f842928aa00fe1878190806f1ab412f8672806b0dbc35181c70dc20704081922b006a00fc03e86ad03ba00dc0b18049101a21d490640378dc20dbc35181c1020601f401b931b0572091431c9323069e0e7c3138231052e04bc2e185df022e087a0eec7190d9101f615c8691048e0e7c0ee403f806a071c01f810326360ae412286e90dc24d5c2e486ad0c861c14439878d104620440fd823b00fa2b3c0f78b57105e31720f7c5f52ba227fc59e403f8e3a00ea01ac71d006a00ea01bd573098e00fa01ac26102064c6c12286390d46071c3218631006a2fbc0f78ce7146e08441778461013a20d43ed8783087e4d64121403584c218c412281032636071c357943104ca21cc4cc8bc110220b74130824506de040c01a81c10c721a8c14d82670be60a5c2e383b1075e0b8c01b89b884cf098414d8631038e15841c48c6484cb11843189431165e0c14439850f053620445f194350b9217d45f6426182064c6c12281c704ca2c8c1c4826084cb1c741228b7b020609145bf8b51165e18bc230850f0c9e2dbc2fa85c916f909861228b4282eb05cc0ba4233950a026c541421786ae4a32109d48f13f507263549329039246741058260809b013480241fb885611845fd41bda87e21920b7c0fb005d04065da8abc80fb2b4c88f8a6e802b005403e89c0802b040400a889e8203040c08089a7002a091444f41018e3a04020afc58f028f16942d485a1024504063548015138600ec4df86430c621abc4d6889f263626a459591f50536084443985610f0e1e3440885f305020b7417786390b8e1d14ade407d802a270c41589be802b1c644e089bf0c5a1a548d080150e322704431879f028e01f44d7835d037a269a03ec1470cb200541a9871913821b8ca3c931b2592481408089ab00fa0d8c5f489a6828f26a4323815f10ce1cb443187f110ca20444118719138218b438d803b137e21ec43f89ad0d6a57444de816f136a10a48d48cdf0b0616140a381fb0bf2119c90b416f8d8626b41c889bf002a1c644e0824713560d8c4b189a702db17cc0b7829482bf21944088719138218b438d8015135e0d641ae89ab134e0724375829504f2198a00ac15f002a1c541c08719138209944d3863507224bc44df89af135226b434a82b70955057e38d803b04ca269c38c89c10d8a1b0c4df89b7137a1a5494088630fe217d469040158e32270413289a70c6a1b6443d887f1366099c4de815f002a26e4a1b842d0de219bc242848710ca217411995012402085c109816d0a8100562b989b713661c6c01d8719138200544df415f93661c6c01d8719138209944d387170cb226a422d815e84cf19544d98719138209944d389bf0d2a4a04432847f1361099613292e704ce26aa14ac5f312fd099e38c89c10d3a1c6c4df89ad262e1ad4159831310c61e643f882d112c610a40dc85f312fe26d2132c719138226bc4df862d0d2a1bb4431885d0f3e45540de89a90bde26b20dec71b007626fc38c89c1120e07344d681bd02ca26aa0dec05b0d6a0adc3168313059206f4185850f068d007e00f82d6835f007c0d7419f803e067a12fc01f0eb5048e00f8122802f007c00b4247803e250210fc01f0fa9074600f83b88387007c4ae41a9803e070a0c3c01f12a905f600f895082ef007c1f34175803e0f2a06ec01f128502b600f92188147007c2494079803e0aa2031c01f127d018600f893680bf007c499402f803e00ba02ec01f00f1014e06a808080a3014442d805280a3100c79c404f8f8e428a026c2652185012e87a858121dd0126a50854108562b22010c63104bd007e0bb88cb118a007c38e817700be018c01d85370041007e024804f0636007c0bb805f00ba0184031804b0076013446588c511ca23a49368e99233e21bc468872b0ab6468c34d88c8809b05dc46288cb2272007c18d804f11ae0f8c87e8457117d012e0bb80a303a1008600f831b009e0124025845b00a2099a00fc04d0e32013402f888100ba00840d481770636007c22a85770dfa15242af80dd014a174a026c8e5015a013444081770042232c02f805d00c2018c474857712de15241af836506ce0c2445c40ad82ee008401d80a391ca44e417888dc809b05dc010803b11960c6c22a8009061a116c46240218b2a013402f805d00c2018c8ca856f11d2008447281771196572c437872b0ba22372010c04d232a1524010801f02ea167418d88c51102017c01080a3117e115c0f88b6906e60462026c1771102017c02e806100c6013443c88cb11d244e42b788d711a2231405688b905e6087a026c8c502ee232c381857d11ba50c4439882310221ddc46b817d009e01348a08621117e17b4317818682fb220406e817711960c6c02e801f014a22fc22b830d0b2211ca0bbc05f00ba013c010801f00960184031817d048e23a446282eb09fe15b4194817711a20a544649137101a21d4a1888dc85d723140be831b009e012417591950ada453a175c17d1102149406e85950b4216b44a2424782fa0c6c02f805d00c2018c89c85710b6e235c46e88c50bea0baa0bec31b1102)) (q (ReplayFast.packedGroup 6 0x35c47d941298c6229f419d8ae0824b00540948a09024a2a5438e8b0d0e322b440968a630c862aac04291c110e621bc408913b05de4b1414d8c2a825b02148e088731022539ca1a4129824a2a54504827f26363af2092c71d058a0014092803502b605e47e986fd1f720d5c55f4125858a040c38c812502c62afc58d8357015e2aaa092c71d058a0014586871905222afc5778ad116360d5c2308a2d15f6462c2358c0682431d3c673411d820a2eb208ac50f165d0176193832500b903e613e8e7d04e63a1a07bc627046208bc10f40dd88561184ab382b081b71e64482801481b3001400a40d7800e0052064c15f0e3d03161258abc80930864024404b8096406a05fc0dd063102f614e829f242902e6839909b04ea3a3a05bc497078902be1c281a08143004412d4095a646083a046c6992179022e02f817480f71afc0e7407381860622001c13b000501661af86068093011400a85cf14d5011643e8072803f4b8c8a49321003d010e3428958806300446b280311262357c37286250c3e1b9c1cc83a91b220a4c6bd827714da059c53b40318dce357c312861f07460ecc1d58d911af60a4c6c58277065a29b2008d3b10021008e2928a3c802300441d18045012a00440218f9b00923ea40f58de70196035c96080f31e5e00c402c80270046022ca02849b26f60a3c03d8fcb0b363f4a03dc57f08a6243c3f58fc50b5a04b47e84059aa6a0042024c3b30021010e06b804901ae4b046f392f901e63cbc06b8155258216bc7e5857f027e243c101841d082e3f0c7e2843b076e137c191849b04d10046022809501e63cbc6f38f8d022a016416282e905c23e547d7804300f62f4c11c80111f820a2426d407b850a455a024c285016e009410e4043808a025408a805905c23ebc1748f95058a379c6b280f31f3601ec7e887a303563cbc18081f31f1a032409d8043011a3f2c02483ff080a3f147e184ef2575023620f85ab079901ee7978f9b060207cc6f38f8d019204ec021803100f63f2c06d924b04da02843bc87a10e520c7c1fd85150172492c013808d011602fa03dc1ab03e6102c024c049095209b48ab8fa880b301146f38f8d0192045404a803100b2009c011808d01164a4c08c811f1f5e01d40ac849b1fa201ec05780f31e5e04ec02180bd017e3f2c2c08b9d025a13641f98fc4817f010c6b283cd0afe04b47e2955507ea136412a85db02f618a420385bb1f8502be04a8045022a016401192931f5e01ec08c81591fa201d404680251bce3e346b280f31e5e04ec10e8bd3017a09b414580c51f2a08e4236857f0b020f347e5407b83da07cc0fb8f9b1f2a09447d44059812a016403d811880b3011406c8fc300b252947e58f8d017e3f442c0809501ee00ac6f380c91aca03cc797803101720474038806d0242126c265812d015e3f1206cc0bf012a03e41e380d8823b0454022922117a60e9c076c1f71f5d036605c806d24f2048205fc059022a165400340599fa601160228059184d02be8b883f280b30e8c022c09501e601641d581dd01e212e402281db027e0e9ca0680bf101e37ec3ab876b00aa068c1d484ba80ab15fc0038e4c808b011402c83ab012a0e9ca0680af008a01641d580950ffa077425c83a909762f4c02a815901e2503440784630ebe1d74162879302320364136828b050e0a8c11a8a5529061bec38e81ef0c5200ec9eb823924c2119472440d980463464a3640bf80b20ea40228059075602540ee8043281a04f407884b9101e02bc0c1875704f60a0c01882ff097604a48c29026815f07cc0fb81ef04a22f4a02cc095022a035c0aa805901b203cc057811901da4b0438e80230b3a0ecc05b80bf16a628ec87440d99ab6062c6c540af858a016402280bf050a072a02cc3b10229011602c83b1012a011402c80f3015e0b141d980bf98c6064c0eb818b16ca433a039c07320e102be1d5805880e721f47b483012175016604a8045022a0b84a0682e903de07cc16280f303ba02bc08e820a808b0254a478211022a05040ee804501e2016403a8073026e05640ab81db281a02bc0f6891f0ebe1d743ab87a507521dac458940d17a612ec2d392150642165c14185190a2200ec0d18aa30b3240dc6c4821280b30254a47821103ba03c40a08045022a048408c81a7017e036c06c828317a607ac1d3940d027a02bc09288b10eba1d5c02c85a703b6130c0fd4211812a035c0aa80ed258204642ce83ab0e3a0ecc01180b7133a4d2c2eb90e88417025472080f31ed2062c86782e1217604f4174904d03e60b14078831d29561e820a0c1411fcd07ee81081831c8907be7ee81831c0d07766ea81831e7d064e0c98dd4823b03c417f813d023a203a0c9c18b1ebd034e0698b0681db035c0aa8bc70232008c1609365016d025607680950756306c258818b1b7d025675b8de7020e02540c98c1b075603b20ebcdd51c3e379c72084631c59003e1ff800e801741ec74b8f792152002c86340ad841602b20a2c36d0289064662287b108e1051e4188586825f1c6c01d4117828e462a03ec1630fa101260eb877f0d2500de2308304806b00d401b81c70206091403e8aa10712012203ed31b14e50126574864314b218c43078ad6806f00dc38e9198806f040c98d86a9038e15fc31c8037073e08fc083830310e201243578cdf28a9012698d81c70c72) (q (ReplayFast.packedGroup 6 0x1f2c43288110fbe0d9c31682c5111e2bbc56881b5016a118417789a1088610fc7268e39053217cc21283c710920dfc1a182590b4501a63718015024a2c6431680690cb20e4c152886b044209649d880cd17d101a65558a7d059a2afc973839106da4b8c54a879123760d94589824d20d5015e1b3835f17e1013e027871d1631013e38d8b1b0c5a013c0478b04809f013c34e8a950cda005438d8b1b0c862b4457081b7003201a443987df0fd2204447991cb10ee298c0b28a7c809f013c38d8b1b1556015c98d8ebd2bcd015e38d8085002a18b458d86431be62a52027c0150e362c6c55f835f086e2aaa00cc0190c36057c8c74019803201bc2b6849102be16b43c78c5909fe28f49d6401980de15b40af923b012e16ac00c815f0e3608b488540198e36057c037856d2476025c00a918f004616ac0388a170a5a14ac28484d90136013c00c80a901810066048862102be017c00c8a9f08ae015a00cc15f00321a5c38e805708ae2b8c44387a7176a0e04538807915bd015e0f8902d1e264b840c7836d21bd00660af8ad708ae07c47b88f1325c2029400c81a903fa0c4c860404f8136057c037856d2476025c00a85ab00e2008c50b918f0c42058c02b804f013e3404054c4572215027e0db81f11e264b8408681a91529015e63a8c6908ae3c4c0f8810d27622a540778e98809f057c0278cab070a02bc04f835f1a4d013e35d815f0e3a09fc8e0888710e619c44cf8cc10fbe204422b91cb115608f42c480571ee240b478983c903f2033c027409f8d764704437913b015e085c1a993d91529026e568856d00de057c0118ac72476025c00a918f141a01c450b85090d2e026c628809f00be45341f885f329fa4b8204fc71b082101e603c940e813715b4037815f00461c6c91d809700e2285c284918f0122026c04f83130152302435481770e3a135c08084cc81530c3c11f8a86813f2b1c34b86af0daa213c395871d23462b4a04bc56d09221e3c27f828d024501c62b6811680df057c2b6945b04e24f7c04b91b080d71aa4ad1406781f202e202ac1a51eb5013e0198139252900f6014871e806b013c7fb4029805200d4092838700a900a600a8125006a00a402a806f013600ec01e800500ce04540358ab880df00ec00a8029000a049402a803d006a019c08a8aa500d7042428b811103cd00f60928055006a245c38181ad129e030201ac1030053049402a802906f24c6c321806b006a08ec563936119be1a5c4388c7305aa1f2c18785f317ca041c01e83c724f500d60148035007601ac35482b900aa049408a86af029e48344398811286a17d457684d715cd01ae1bc8a05006900a602a8379024a00540388029013600ec035809f167a01bc5028120813f049402a809b06f2005431e884518ae059c1278191070249ac5d2406b824a015404d801506f2019c5028aa480cf224ca18402980aa027c0148c9b196610ac0338ca300d601543218bfa813f0de45028070805301541bc8071002a00a424d81250d5e190ca18887310de21d444987e923c21cb4033846b013e325c32e85870a36525c111844b032e058c0c281c10ec6044c09b84c727f22d1486a908d05422382014c12500aa3264230802910e650c2014c0550c861c0c0928bfb084e00a2038c12500aa090400a86af035a337c038809f80ce2872038c12500aa026c0d68cdf0482049402a86a9058a190c0a781f52862506c49c893d0bf617e4438819b033218e4a6c86d680df0d6c3ec943080ab005438e803b025a08d4459809d08c20154038806f0afe11aa037ce4920a24dfc05492e100de01b42c6897705d20702038cd710dfa1bd437c88b308c204b402a82350afe1c640e386e101c205042b1813d26fe02a497080a72ab601c40378763004a131c04f903f027617cc298409f8c7e08d414d8155013e05445f941558376054632b9384827b22cc230812d013a1c640e3813c82831bf44598461025a027411a8719038e157c0a8813d9c660d6c56140e18dfa1be44598461025a027411a857f0e32071c092829907660ebc9fc8839022638a4719950306b6391c66f86cf195a517c09d405591661184096809d046a15fc38c81c7024a04f402a80e10dfa157c0a88d711c66386c1ad83b3195a20e40898cdf142e391a070c0e108d63922070c0e127f2428202ac13d11661184096809d046a08dc0a0815500aa4dfc97080e117d6163202ac0551c6d05562bf8005046a1bf42af8bcb02a34dfc97080e112e61d8a0a0c8b3025a027438c81c706f22724a2f88c6827b06e44598461025a027431b82350e32071c3708983027608dc31c9573078e10fc3f0883d0cc618fcaad8b5502f2377c6f3413b88c2027431b8669106a1f6c3c19537088632dc30a8cec825b04b409d813d06f204dc1be413d916604b41bc813b0c7a228c230862f0e32071c092813d028231dc47b935102ca188c113802b17c2255c1298d2482831bfc47b935102ca188c113802b12ae324209ec8b3025a04ec31e86a908c218bc38c81c7024a054409e814100b632c419b932902ca20dc2f9898d14d905063548c812652059419b85f3176620dc4c6413da65205942f98be10c8e25e209dc71914cd04b638c8a670e32071c463863d06f61c6445981c728be128c5aa81791586118454c8357025904de5df883f057a0ebc0d78b26825b) (ReplayFast.packedGroup 6 0x47e40ce802d0116154ca40861b08d60eac4d183a7103e1e54022402d8bd200b4a428a2121ed00b602281e100ee13041fb82f680570e44387800b0d12010436186c528960d2c6b081e507520eac1d3802b008a015c0799309189240ca015c2c71351002e38783910016070c018400b80560dac1c8809f00821b0c362834307560e9c005865907520a4c291802d04d649d2016c04d009e04c41898a92801700ac36291f907560dac1c880410d860ea4016805100ae00d4004800a806b015ca5c92a500da09ac8bb8f1b002a015c0c68a24805b47e40f181e52ba601dc260802d07ee01549f0804b006a0bfc02b8f7b0cc23dba015c3910d1201cc04f80410d861b14964834906964c541f7802b00ba0ec412e80ff0029017600a8057010e097417681fd22e64b5c5d040578a1e013a015c6890722015c235802a80af0d241a581d1006100ae34492c9251e0e441a482310d8a01cc04f80410d8600ac053807100ba03dc02b801480bb0f4c2638be511360ec4074805c80af20ec1fc91fd0192015c1b3850f176a298204fc68900e60e44361809f0cb208acabb931b07520a3c0e680a501de028404d952d2552258a04fc6c3014a028401987d3018901ce1c8934e808304bc02086c30d8a1a241c8934f00e629445ba8b730d2a18b42fa89f5164255dc98d83531666221437640738d861b1457c8073008200549c5886510221b1404f85f5020a27fc5e6409f80e6010434483910cb208acabb83a9051e07340f440738d8a2bea020c6c50d1203041c8934f00820434039869902061b0c362809f01ba030435685f50c8218c4a45932b22be0824066410d8d8a1a241c8934f00821b0c04f80dd01824c6c3e980cc82130b3400a408182f2020407a823e8193223401d40298052032207fc02901fd034e01480d2820f00a4087410380522022080c02906a903e6014889481e300a45c040ef805206fa076c029189903ae01488e281c300a446f40dd805231fa068c02915f903360148be6818f00a457140c5805229fa061c029155903060148d3c817b00a42b240b980522c1a059c02915e102be0148b1c815700a45d840a980522b02050c0291629027e0148d38813700a454b4073805230f2038c0290ad5011e0148ad2808300a45bb403380522992018c0290acd005e45388250769004e0148017152a050c00982410062337c0148c11102a302a00bc029152a00c40098cdf0482050c02d8c05102a2ffa009ca95002e1c6c009403180e2303200bc703152a004c1198a9480272cec6094011818a2aa2007c02928c1000e2b68571000605e400780110052003c2b6800302f2058c2b8842d0136150405286bd16390046582809f1611003e014856d000605e40b18adb01362b8a001c029000616642ce85950ae2005c2b6857f002239d481690331f1a102c0078f3f09f2409c2248adb01522b8a007c0290006167400b8599205a1654819840b002239d406380411f1a00c426c857f027e003c078924702d6409c290875d093613dc27a87492996004c4ad8ecb00660ea405e8ff480270b9c80186cf27ae40dc7ee93c7054e047a001c0290b3216742ca801709b215fc01880ab06a60614050895b1f963f4406380f308160524797800f1f8a13dc27a8073186a1dac3b780030eae1ffc093812b0a3a03ac18a849b05b63eba007c00f0026011a055c029002e00442cc859d0b2a15c42b684d90afe02cc05784f901e602ac6238735189202e47368eb70892128424e8adb15c62b943359130817300a40c08e5b08922b6c571877b08d102be01484d9002e16542ce8599016603442bf8b41018202e40578fd0818300447978e611ebe068c1d483990ed63d4c7b48743121102e62058b4101a200442bf80b91cda3edc03983a9074e000c0768fa8817303442bf80ae816700442bf8257220e3a442c68149018603cc7b880afa45e491a055c01109b213e40798c470b1a0ffc05781811e3202ac72d40af87fe3f4473680ab829214740078800806324ac01840a9889211a409a8ae4814b00a458c409f80522c1c270836706ca29744b38a8e813715c41f48ae5085a1504406886726324e2c54c896714cd025e8d1886510221fa4316845b248221dc33c886c80531c740144091900a2a22047c1d5157901f644991f680f318bc06e4071952a05a4545406f8fe21e644b193d1011900fe02786e900d22c2456a803f0e3e1a5431691a110ca20443ef8ae5115608f41e385f324fa1a9c30d806f0b2a2402037c55b15ca2e5c961403f809e2abc57988c7002a1a5431691a110c61fc43cc87cb10ca208c4828a990d520ae498d8a812ba22c5c26b8aff016600fc9ea40699056013e0388a63024a2c64027801500d200140378057284e21943ef8ae123962b42038c1251632013c00a8069000a01bc02b942710ca1fa40038715155618b496d8abf059a29f413780ab15a20b0c570406f809e049438f4069824a2c6400a862d00d22c6c555808523ee1c84437869d0e562a54a0f938b157e259c5314069824a2c6400a804f161a01a4531938b10ca20440948aab024a2c6400a806914c64e2c42e915510ca0d9c97886ad0d861b145898afb0b6619040378a9526362afc15b8215040e1ea4302881d160a109403e8aee80df4bc43618b130c821b1457d8393024a2c6400a804f161a01a4531938b10c6)))) (q (q (ReplayFast.packedGroup 6 0x18b422d8252805b009c14d871b04da1c0c0168037009e00ec04c803125161a540e19149012e297201bc7130e3609b49458091002900b601680a100cd00b6136802d0f220792016c71b04da0054002800705720802013c00f0e3600ec316804f0d2a46840de8030804b18bc01b401d81f2026200dc431016d005e392803080271b1438b86230c321e4438d86e3002e004c00d80df003a0bd4012803b230e0d240ca89a2804b021c37186c50e2e1864311801b09120394280401b8912013429483b504c60b6444540138e36021c00b801308fa4ef2009c087002e1b1400d80830e2e188c28080fb12d652048c3802d00260ed200dc68f092a12449719008802f005c34792e3092205e404340178f221b1438b86b70036005c013802500c6028c20a85070e3652fc03885ff0151028e38d82410d8a01c4053406385561b143718489009a55ac17a83f5082e1e2c354935705be266a026c5290a4e018a00bc71b0f22021c36287170d6e006c31086190e0607240e280a30026005c02681530a52117c2e2868525c60264018804f00220414120404d81460aac156806301fa493c0b785068027028c15683af0d8a1c5c30c80870f221c6c280956b01f645bc17a802f07da457403189f324fa0534342824125c622340268013059619fa043c7030132002c32c80af010e0c3c0188791009e1c0c04c871b007618b44328811139e218c3f8869511a617d457c8a7b0c9a025c58140af8e060264316871b00760ed414c803105ba20d43958087810e1c0c8d1809880cb013c00a809906ca0d7c25980650bea2a4c4b38abc813f1c0c14c804f0132027c004811a81531c6c13c8996814f0ecc4d184fd01ce45ba030c061033e061a050c7130015027e1068af88133003c057402186ba1352007c00f1046017406280c30132027c38d803b001e204402e80c50c8e1b0c32a879107020e4401081070066011c317846102da198a04fc715008a030c007882300ba031404cc0a12ba20292007c12f0f36003a048c02b0e2e2f1c002400f8afe01740628091015200ac04c809f09160c6404d8015072200c4023846b0bee00cc1b69149008a2fe494580a1001e16cc8368e791ade077a04fc0b90dba024405488191016161c023842b243e469c33c816300ba031400a8183030a0e448a48781006502662bf88190166160c66f80a48123024419587ad00ba031400a80d30f8a030a048c05d018a086c36f857f1032160c28480a5166a03442b98d8f07ba011c018846b1b2e20a2001c6a702be000a011c091008d000e29292fd002a000c07980228123013c057913d10e620443f48525091210e411e83dd01de1b1c27e80030029022e0458ad5002a08b4018862d0c8a024443287df1022290c188866306d2299a048d319284e4e2c54c835f14ce259c561408b8116126c018926d10de4784365809100da2b2a048d26d10de1cac43988110fd21f7c3168457105a10e42c4823d24e60f7c1f081f906221a541e7859f0bf9022e31680310c8a2bfc564801501162a34048942727160d7c52d8967156d024622b842710ca21743ef87e9102244841888443058610e42c491fb244609dc401874b062d022e00a862d0d3a0d943259472810f1a54027406d8a7600fa018c08700da031c8d18865104600c41c88a9f00ba01145388adf2ba22b82043c06d018e468c42e912115ca47dc54f406d810e031a018cab3018e2a7c0188ae5088e0052018c05d14e22a7c063803100da021e34a8ae080db2acc16780c680632acc01880c680bb0e4c32c800a80b300540638a9f00b2111c6574059818e2a7c1c48a1915c1012e5508ad70d7653dc437872b0812012c00a836527162a2c4b38a5880972b5c55086bb29ee2ad41148014808b1954005403580562f7a006c02b2689002e00a800d0e3600ec00586c528d61c5c05e804f000e0014022825f02f2041c05d880503622ad2005c00d0e36005401d804f00160014379870f0aea02fc0588f45020d002e006871b0e2e1e44362800b0069011602780c7153e02c456b8adb04be4a64048400d8e360034361879100960034361804f0e36011434a91a310ca219c39680590d2a468c433872d10ca1f7c316803b123a11042c185870a32146c02e8ab315b600e601c801480bb2044316869513fa11fc16e85fb156222f456580cf0072485a02cc00d0d86013c38d803b28d6247459a8ad908fe2b2202acac9153a2e4c5434045801a1b0c027871b0076031c022946b01a2011c23f88191805011606386c3002a02e40548995101611fc023400d809e1c6c01d80450d8a51ac38b804b002a001402a80a901de030c05080c70172034c42f8641132a10b4062800d02ca00ca02ac69523462174900805500b22c0c0828ada80ab2af40828ab280a317d4028805d00aa0414544405580aa258a02ec105153d015642a884f10221cac4fe8099156501462fa86410b6602a406180c70172026c21683130d32258ca45932b10aa03140e687a9120e00ca025c24701b1011638d803b009e011407780d10142031c4108046808b010457c810515b1010628787710a1e1a543928851159d00d63798011143602c40838a41009d00c61af8014805b4a843d5929e80571c6c005c03b0056002c3618aab01862ed4554402b80161b14071400b8722010436186c50d0e1a04005870f0056) (ReplayFast.packedGroup 5 0xfc0428013009e174434a862d0d8e006c47c8477063200e4561401b801a00fc02785d110ba480433e8019a3d600c2009c04f007600342e888630fe21fe434a800f15fe015c240877311a60bec271400f80d2003600e80470132030c35d864300260034382800f10e601843ef836d006200548e58032801f005401d84610132030c8fb88730fbe003c1b68033148600c2007c03b0132030c23080150d7618bc182800d002648240c380f1293a0012006c62f0132190c06186bb01d6038405c842b001a00ec23082b100f200948fb82fd11261f7c4088875080e54dca1a872d0196051a006c0b90132190c0068013001e4c6c1c79209229202d41a980150066027400d400f8172030c0078099018a00c4011815d0165004e00a809902c6004c05c80c300324c6c1c7814501fe02d4019809d003601f401d401b8136030c0af8e37014a0e9c1898e2c8033026405c842b01861aec06283891a95004e00981450032259c04d4019818a026406183890d764dd443887f10f3e21cc3f4800f014a00f40b08b610032034426f84390061004e00a8033013a4b8400981710656026406186bb001e0294014801b01da0e249ba8873102235e402c401b802a030c04d80ff062638949498c6a802700541b6836b00664b8404e809b0186003c0528313007a057c1d38e2c801b337406840098d2a1a7454a4007801a0e4438d80091352001c5e380910caa004a003c02b07221c6c00680091352001c38b8791006a004e009803b14fa1c0c04c86952346218c3f8801b172a2f440ec401b820a29ea009cbab01562e9c08e8bae800f1b9c00380050d5202fc029400d801a1c6c98d80d88013009c1d483af072252041d9871b04da00ac3738009058254ac039834b0a3e13cc07a80fb114a02f40244009804e0ea41d7802d07660e4438d826d005e01d4157811900e6006c01b801308d6002400f83d90085007e12080bd1345006e03986850c760e448a4822500ee01d4a4086e702e6017c00f817f00ce0f5432a953f13da006a017c02707520e441d7802d00c6520438d804d02e6017c017806500e645e434286550e2627cc0ce83d700e101961c880270752520402f83af04da00b43738b67040a01941a4868500ce020630c800a80cf18a42e685c70caa12b405640658c46002a031d48122920d2c1a68095040a1a14620404d8722009c1d4948104da0ebc016829900561c0c8ec93bb06921a1401b87170f220fd430c915d0216171c98a809f00ca081201bc71b01b100b61c8802b006a2f1c05f8080804f0e4438d802d2902035c01682bf0f22009c14d871b04da1c0c039804f00760264018889714c2)) (q (ReplayFast.packedGroup 4 0x2942002c03d000e000401d800d001200542758005009e1744431801300ba00443c88381089a2a6c6b48a6a8023013c00685d110c61fc43cc8249009e001c0468963037217cc2fa94030d4e0042009c00d0ba22194411800715062a141678a690726241c3c881cd2a5a2a4a000c03b001a013c00980190002010455140018026013c00c8aeb0002003401d801d00ae1744003800d009e218c3f885350bea017400d401d809e003457c89f500ba29d200cc0130002001c027803b001a18b40228393006200542e888670e5a300c55b8aa3059a29d2009c001000e013c01d800d0c5a004c00c865500160e4c018845b0c8a007455c8a77002a0b34552401d8d8a001c371862d0d52258403580d50ba2219440886630be6539409980f3276a240a00cc007009e0034018805d0032041400d401983fe0032009c00d009e1a548d1885d2402004c00c401b801a18b453d81091579004e00086c5001a013c34a86a9007611dc49182bb00261954005839328fe00c41ee87e280270004027803b001f003434a803100ba041404b8a7a800300340278695007618b400786d9155e23ac473803f010a17444328863104620443f8801309b2006c58b807f05ca07a4082951b176a022403d866303a6052c17c851908ce00049a681b30e61006e0078aaf001a) (q (ReplayFast.packedGroup 3 0x308c57f817d02c64d1a000c04f007a001c00080050202003434a800915062a14527928110ba45542f7805d14d1002600686950076001401e8007000200240088a9b14a20ad489f802110c6058c3f8800b1546005c02a400b800e002c3268655001e01446424011800200f4002800d0012001c0808013002229b400589f51a750046008800d00b60e0c5398a4d227e218c353808100dd004e02e803c80230174159800d0d2a0044355833280230c4c15986b5000e00345368a53227e218c3cf844d011e0c1a004c00702020e4c1c0800d0d2a001c377886310ba1fc48aa800912c60acc22685f506662af2004ca9b2116) (ReplayFast.packedGroup 2 0x438d800d000e00140018000800f022c002c005001a013c0038af315322abc2e880db10c5001e006803f000e013a002c00d009e001401f8007801a00c44c2804a800b0034036800d058a2bcc584847b009e1744432881111ce1b644318093162e217490087f10f961aa446382b906d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33282 : (runProg 6 (evenMask 217) (s33282,get4 s33282 0) p33282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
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
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6547 := (m.poolC false [29, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h47 h56 h64 h78 h79 h91 h96 h102 h103 h114 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33282 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,Z7439,(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),(R Z4825 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z5319 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6794,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z3976 u15 15) u78 78) u79 79),Z7634,(R u65 Z202 65)⟩,⟨Z1153,(R (R Z4936 u15 15) u79 79),Z1153,Z1153⟩,⟨(R u57 Z2095 57),(R Z5480 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z6972,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4161,(R Z7824 u47 47),(R u65 Z430 65)⟩,⟨Z1349,(R (R Z5029 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2238,(R (R Z5714 u103 103) u124 124),Z2238,Z2238⟩,⟨Z3209,Z7132,Z3209,Z3209⟩⟩,⟨⟨Z653,Z4586,Z653,Z653⟩,⟨Z1553,Z5170,Z1553,Z1553⟩,⟨Z2472,(R Z6519 u46 46),Z2472,Z2472⟩,⟨Z3527,Z7295,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R Z7464 u46 46),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z4859 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),(R (R Z5360 u102 102) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),(R Z6826 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z250,(R (R Z4052 u15 15) u79 79),(R Z7674 u46 46),Z250⟩,⟨(R u56 Z1195 56),(R (R (R Z4956 u15 15) u79 79) u91 91),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2152,(R Z5534 u103 103),Z2152,Z2152⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7043,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4234,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1419 u32 32),Z5064,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,Z5769,Z2267,Z2267⟩,⟨Z3317,(R Z7170 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4726 u124 124),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5206,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2492 128),Z6721,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3581,Z7333,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R Z7509 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R Z4888 u78 78),Z1098,Z1098⟩,⟨Z1947,Z5390,Z1947,Z1947⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6852 u46 46),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4077 u15 15) u79 79) u103 103),(R Z7719 u46 46),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R (R Z4977 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2176,(R Z5584 u124 124),Z2176,Z2176⟩,⟨(R u57 Z3015 57),Z7071,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4330 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,(R Z5093 u91 91),Z1479,Z1479⟩,⟨(R (R Z2319 u46 46) u47 47),Z5816,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3376,Z7200,Z3376,Z3376⟩⟩,⟨⟨(R Z888 u50 50),(R (R (R Z4749 u15 15) u78 78) u79 79),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1698 65),(R Z5250 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2601 114),(R Z6745 u47 47),(R u114 Z2601 114),(R u114 Z2601 114)⟩,⟨Z3620,(R Z7366 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,Z7582,(R u68 Z162 68)⟩,⟨Z1123,(R (R Z4916 u15 15) u79 79),Z1123,Z1123⟩,⟨(R u56 Z2044 56),(R (R Z5453 u91 91) u102 102),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2878 56),(R Z6913 u46 46),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4114 u15 15) u79 79),(R Z7756 u47 47),(R u68 Z373 68)⟩,⟨Z1326,(R (R (R (R Z5009 u15 15) u79 79) u103 103) u124 124),Z1326,Z1326⟩,⟨(R Z2210 u47 47),(R Z5679 u102 102),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7105,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z595,(R Z4482 u102 102),Z595,Z595⟩,⟨Z1517,(R Z5146 u103 103),Z1517,Z1517⟩,⟨Z2386,(R Z6153 u46 46),Z2386,Z2386⟩,⟨Z3430,(R Z7254 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4796 u78 78) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1776,Z5276,Z1776,Z1776⟩,⟨Z2648,Z6770,Z2648,Z2648⟩,⟨Z3677,Z7412,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,Z7445,(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R (R Z4841 u78 78) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5328 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R Z6803 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4003 u78 78) u102 102),Z7644,(R u65 Z212 65)⟩,⟨Z1172,(R (R (R Z4941 u15 15) u79 79) u103 103),Z1172,Z1172⟩,⟨(R u121 Z2112 121),(R Z5487 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2938 121),Z6986,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z452,Z4182,(R Z7834 u47 47),Z452⟩,⟨Z1364,(R (R Z5035 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2242,(R Z5725 u103 103),Z2242,Z2242⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7141 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z658,(R Z4610 u124 124),Z658,Z658⟩,⟨Z1571,Z5177,Z1571,Z1571⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6553 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3533,Z7301,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z7472,(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R Z4866 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1877 53),(R Z5365 u103 103),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6833,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4056 u15 15) u79 79),(R Z7679 u47 47),(R (R Z280 u78 78) u102 102)⟩,⟨(R u96 Z1216 96),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2160,Z5544,Z2160,Z2160⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7056,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z517,Z4252,Z517,Z517⟩,⟨(R (R Z1444 u91 91) u124 124),Z5072,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2272,(R Z5787 u124 124),Z2272,Z2272⟩,⟨Z3327,Z7179,Z3327,Z3327⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4734 u15 15) u78 78) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5213 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u128 Z2496 128),Z6732,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3591,(R Z7339 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3841,(R Z7528 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,(R (R Z4902 u78 78) u124 124),Z1103,Z1103⟩,⟨Z1984,(R Z5416 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2817 53),(R Z6870 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4084 u15 15) u79 79),(R (R Z7727 u46 46) u47 47),(R u4 Z345 4)⟩,⟨Z1299,(R (R (R Z4993 u15 15) u79 79) u102 102),Z1299,Z1299⟩,⟨Z2181,(R (R Z5656 u102 102) u103 103),Z2181,Z2181⟩,⟨(R (R Z3050 u91 91) u124 124),Z7077,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4366 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1495,Z5114,Z1495,Z1495⟩,⟨Z2325,(R Z5829 u124 124),Z2325,Z2325⟩,⟨Z3386,Z7221,Z3386,Z3386⟩⟩,⟨⟨(R u114 Z908 114),(R Z4758 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1723,(R Z5257 u102 102),Z1723,Z1723⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6752,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3637,Z7383,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3879,Z7591,(R u68 Z166 68)⟩,⟨Z1127,(R (R Z4921 u15 15) u79 79),Z1127,Z1127⟩,⟨Z2052,(R (R (R Z5461 u91 91) u103 103) u124 124),Z2052,Z2052⟩,⟨(R (R u56 Z2885 56) u64 64),Z6922,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨Z384,(R (R Z4118 u15 15) u79 79),(R (R Z7763 u46 46) u47 47),Z384⟩,⟨Z1331,(R (R Z5013 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2220,(R Z5685 u102 102),Z2220,Z2220⟩,⟨Z3158,Z7112,Z3158,Z3158⟩⟩,⟨⟨Z618,(R Z4506 u102 102),Z618,Z618⟩,⟨(R Z1526 u32 32),(R Z5154 u124 124),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6333 u46 46),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3456,(R Z7261 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z5284,Z1789,Z1789⟩,⟨(R Z2660 u113 113),(R Z6776 u47 47),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3684,Z7421,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R Z7450 u47 47),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R (R Z4847 u78 78) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z5338,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6813,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4041 u78 78),(R Z7648 u46 46),(R u65 Z219 65)⟩,⟨Z1178,(R (R Z4945 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u121 Z2121 121),(R Z5502 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7023 u46 46),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z462,(R Z4194 u91 91),(R (R Z7843 u46 46) u47 47),Z462⟩,⟨Z1396,(R (R Z5041 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2250,(R Z5736 u103 103),Z2250,Z2250⟩,⟨(R u128 Z3244 128),Z7158,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z666,Z4624,Z666,Z666⟩,⟨(R u96 Z1583 96),Z5192,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2484,(R Z6588 u46 46),Z2484,Z2484⟩,⟨Z3548,Z7305,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,Z7477,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4874 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z5374,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6840,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z304,(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z7693 u46 46),Z304⟩,⟨Z1235,(R (R (R Z4967 u15 15) u79 79) u102 102),Z1235,Z1235⟩,⟨Z2164,Z5558,Z2164,Z2164⟩,⟨(R u57 Z3001 57),Z7061,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4287,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1461,Z5078,Z1461,Z1461⟩,⟨Z2290,Z5794,Z2290,Z2290⟩,⟨Z3351,Z7186,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4739 u15 15) u78 78) u79 79) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5220 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2502,Z6736,Z2502,Z2502⟩,⟨Z3596,Z7353,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3860,(R Z7553 u46 46),(R u4 Z150 4)⟩,⟨Z1113,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1113,Z1113⟩,⟨(R Z2003 u47 47),(R (R (R Z5443 u91 91) u102 102) u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2821 53),Z6886,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4092 u15 15) u79 79),(R Z7738 u47 47),(R u4 Z352 4)⟩,⟨Z1310,(R (R (R (R Z4999 u15 15) u79 79) u102 102) u124 124),Z1310,Z1310⟩,⟨Z2185,(R Z5663 u102 102),Z2185,Z2185⟩,⟨(R Z3073 u64 64),Z7083,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4382,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,(R Z5130 u102 102),Z1499,Z1499⟩,⟨Z2336,Z5845,Z2336,Z2336⟩,⟨Z3417,Z7232,Z3417,Z3417⟩⟩,⟨⟨Z928,(R Z4767 u78 78),Z928,Z928⟩,⟨(R Z1738 u50 50),(R Z5261 u103 103),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2623,Z6758,Z2623,Z2623⟩,⟨Z3645,(R Z7388 u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3883,(R Z7601 u46 46),(R u68 Z170 68)⟩,⟨Z1132,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1132,Z1132⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z5465 u91 91),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z2918 57),Z6935,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4126,Z7785,(R u1 Z398 1)⟩,⟨Z1338,(R (R Z5019 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2224,(R (R Z5699 u102 102) u124 124),Z2224,Z2224⟩,⟨(R (R Z3182 u46 46) u64 64),Z7122,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z644,(R Z4520 u103 103),Z644,Z644⟩,⟨Z1531,Z5158,Z1531,Z1531⟩,⟨Z2433,Z6453,Z2433,Z2433⟩,⟨Z3472,(R Z7279 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4808 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,Z5290,Z1805,Z1805⟩,⟨(R Z2665 u113 113),Z6782,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3710,Z7428,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R Z7457 u46 46),(R u65 Z20 65)⟩,⟨(R u53 Z1036 53),(R (R Z4854 u78 78) u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1857 68),(R Z5354 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z6820,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z242,(R Z4045 u78 78),(R Z7656 u46 46),Z242⟩,⟨Z1182,(R (R Z4951 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5524 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2950 57),(R (R Z7031 u46 46) u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4214,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1409,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1409,Z1409⟩,⟨Z2259,(R Z5752 u103 103),Z2259,Z2259⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7163 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z771,Z4672,Z771,Z771⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5200,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2488 128),(R Z6673 u46 46),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3566,Z7327,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,Z7501,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R Z4881 u78 78),Z1088,Z1088⟩,⟨Z1931,Z5381,Z1931,Z1931⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z6845 u47 47),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4068 u15 15) u79 79),Z7700,(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1268 121),(R (R Z4971 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z5567,Z2171,Z2171⟩,⟨(R u57 Z3011 57),(R Z7065 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4321 u91 91) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,Z5086,Z1472,Z1472⟩,⟨(R Z2294 u124 124),Z5809,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3357,Z7193,Z3357,Z3357⟩⟩,⟨⟨Z864,(R (R (R Z4743 u15 15) u78 78) u79 79),Z864,Z864⟩,⟨Z1680,Z5233,Z1680,Z1680⟩,⟨(R u114 Z2597 114),Z6740,(R u114 Z2597 114),(R u114 Z2597 114)⟩,⟨Z3609,(R Z7359 u47 47),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3866,(R Z7574 u46 46),(R u4 Z157 4)⟩,⟨Z1119,(R (R Z4911 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u56 Z2036 56),(R (R Z5447 u91 91) u102 102),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2847 117),Z6892,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R Z7745 u47 47),(R u68 Z366 68)⟩,⟨Z1316,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1316,Z1316⟩,⟨Z2189,(R (R Z5669 u102 102) u124 124),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7095,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4418,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1507,(R Z5136 u102 102),Z1507,Z1507⟩,⟨Z2347,Z5993,Z2347,Z2347⟩,⟨Z3424,(R Z7244 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z940,(R (R Z4787 u78 78) u102 102),Z940,Z940⟩,⟨(R u114 Z1752 114),Z5269,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2644,Z6766,Z2644,Z2644⟩,⟨Z3671,Z7402,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z3898 u15 15) u79 79),(R Z7623 u46 46),(R u68 Z174 68)⟩,⟨Z1140,(R (R Z4930 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u57 Z2086 57),(R Z5474 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2926 57),Z6965,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4146 u103 103),(R Z7792 u46 46),(R u65 Z422 65)⟩,⟨Z1343,(R (R Z5024 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2233,(R (R Z5706 u102 102) u124 124),Z2233,Z2233⟩,⟨(R u128 Z3198 128),Z7126,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4546 u103 103),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1539 96),Z5164,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6473,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3498,(R Z7284 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4814 u78 78) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1816 u103 103),Z5297,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u56 Z2683 56),Z6788,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3719,Z7432,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R Z7440 u46 46),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z4838 u78 78) u102 102) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R Z5320 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z6796,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3978 u78 78),Z7637,(R u65 Z206 65)⟩,⟨Z1158,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1158,Z1158⟩,⟨(R u57 Z2097 57),(R Z5481 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2933 121),Z6976,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4162,(R (R Z7827 u46 46) u47 47),(R u65 Z431 65)⟩,⟨Z1355,(R (R Z5031 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2239,(R Z5716 u103 103),Z2239,Z2239⟩,⟨Z3211,(R Z7133 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z654,Z4593,Z654,Z654⟩,⟨Z1564,Z5171,Z1564,Z1564⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6545,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3528,Z7296,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7466,(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R Z4861 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),(R Z5361 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z6827,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4053 u15 15) u79 79),(R Z7675 u47 47),(R Z275 u78 78)⟩,⟨(R Z1203 u32 32),(R (R (R Z4957 u15 15) u79 79) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2157 u46 46),(R Z5535 u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2978 121),Z7051,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z493,(R Z4242 u124 124),Z493,Z493⟩,⟨(R Z1420 u32 32),Z5065,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2268,Z5773,Z2268,Z2268⟩,⟨Z3319,Z7173,Z3319,Z3319⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4728 u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5207,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2493,Z6722,Z2493,Z2493⟩,⟨Z3582,Z7334,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,Z7516,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,(R Z4896 u78 78),Z1099,Z1099⟩,⟨(R Z1948 u46 46),Z5395,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z6853 u47 47),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4078 u15 15) u79 79) u103 103),(R Z7720 u47 47),(R u4 Z339 4)⟩,⟨(R Z1282 u91 91),(R (R Z4978 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2177,Z5586,Z2177,Z2177⟩,⟨(R u121 Z3036 121),Z7072,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4338 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1481,(R Z5094 u91 91),Z1481,Z1481⟩,⟨(R Z2320 u46 46),Z5818,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3382,Z7209,Z3382,Z3382⟩⟩,⟨⟨Z895,(R (R (R Z4750 u15 15) u78 78) u79 79),Z895,Z895⟩,⟨(R u65 Z1700 65),(R Z5251 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2602 114),Z6746,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3625,(R Z7373 u46 46),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,(R Z7584 u46 46),(R u68 Z163 68)⟩,⟨Z1124,(R (R (R Z4918 u15 15) u79 79) u124 124),Z1124,Z1124⟩,⟨(R u56 Z2046 56),(R (R Z5454 u91 91) u103 103),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z6914 u47 47),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4115 u15 15) u79 79),Z7757,(R u68 Z377 68)⟩,⟨Z1328,(R (R (R Z5010 u15 15) u79 79) u103 103),Z1328,Z1328⟩,⟨(R Z2212 u47 47),(R Z5680 u102 102),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7107,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z599,(R Z4484 u102 102),Z599,Z599⟩,⟨Z1518,Z5148,Z1518,Z1518⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6277 u46 46),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3441,Z7255,Z3441,Z3441⟩⟩,⟨⟨(R Z968 u91 91),(R Z4797 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1782,Z5277,Z1782,Z1782⟩,⟨Z2649,Z6773,Z2649,Z2649⟩,⟨Z3680,Z7414,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,Z7447,(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R (R Z4842 u78 78) u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z5329 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z6807,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4010 u78 78),Z7645,(R u65 Z213 65)⟩,⟨Z1174,(R (R Z4942 u15 15) u79 79),Z1174,Z1174⟩,⟨(R u121 Z2115 121),(R Z5489 u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2940 121),(R Z6997 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z453,Z4186,(R (R Z7837 u46 46) u47 47),Z453⟩,⟨Z1365,(R (R Z5037 u15 15) u79 79),Z1365,Z1365⟩,⟨Z2243,(R Z5730 u103 103),Z2243,Z2243⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7142 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z660,Z4614,Z660,Z660⟩,⟨(R (R Z1577 u15 15) u32 32),Z5185,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2481,(R Z6556 u46 46),Z2481,Z2481⟩,⟨Z3534,Z7302,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,Z7474,(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R Z4867 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),(R Z5366 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,Z6834,Z2753,Z2753⟩⟩,⟨⟨Z281,(R (R Z4058 u15 15) u79 79),(R (R Z7682 u46 46) u47 47),Z281⟩,⟨(R u96 Z1219 96),(R (R (R (R Z4963 u15 15) u79 79) u91 91) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2161 u46 46),(R Z5548 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2982 121),Z7057,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4266 u102 102),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1447,Z5074,Z1447,Z1447⟩,⟨Z2273,Z5788,Z2273,Z2273⟩,⟨Z3331,Z7182,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5215 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 Z2497 128),Z6733,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3593,Z7343,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,Z7529,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R Z4903 u78 78),Z1107,Z1107⟩,⟨(R Z1998 u47 47),Z5417,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2818 53),(R Z6874 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4088 u15 15) u79 79),Z7735,(R u4 Z346 4)⟩,⟨Z1300,(R (R (R Z4994 u15 15) u79 79) u102 102),Z1300,Z1300⟩,⟨Z2182,(R (R Z5658 u102 102) u103 103),Z2182,Z2182⟩,⟨Z3062,(R Z7078 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R u4 Z566 4),(R Z4368 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1496,(R (R Z5127 u102 102) u103 103),Z1496,Z1496⟩,⟨Z2328,Z5830,Z2328,Z2328⟩,⟨Z3390,(R Z7223 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z911,(R Z4761 u78 78),Z911,Z911⟩,⟨Z1734,(R Z5258 u103 103),Z1734,Z1734⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6753,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3641,(R Z7384 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3880,(R Z7594 u47 47),(R u68 Z167 68)⟩,⟨Z1128,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1128,Z1128⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z5462 u91 91) u103 103),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z2914 57),Z6923,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R (R Z4119 u15 15) u79 79),(R Z7764 u46 46),Z387⟩,⟨Z1335,(R (R Z5014 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2221,(R Z5688 u102 102),Z2221,Z2221⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7114 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z619,(R Z4510 u102 102),Z619,Z619⟩,⟨(R u96 Z1527 96),Z5155,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6336 u46 46),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3469,Z7267,Z3469,Z3469⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4804 u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,Z5285,Z1790,Z1790⟩,⟨(R Z2661 u113 113),Z6777,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3689,Z7423,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z7451,(R u1 Z16 1)⟩,⟨(R u53 Z1030 53),(R (R Z4848 u78 78) u102 102),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1851 68),Z5339,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),(R Z6814 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,(R Z4042 u78 78),(R Z7649 u47 47),Z225⟩,⟨Z1179,(R (R Z4947 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R (R Z5507 u91 91) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,Z7025,Z2946,Z2946⟩⟩,⟨⟨Z464,Z4198,(R (R Z7849 u46 46) u47 47),Z464⟩,⟨Z1398,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1398,Z1398⟩,⟨Z2254,(R Z5737 u103 103),Z2254,Z2254⟩,⟨(R u128 Z3245 128),(R Z7159 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z669,(R Z4638 u124 124),Z669,Z669⟩,⟨(R u96 Z1588 96),Z5194,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2485,Z6653,Z2485,Z2485⟩,⟨Z3550,Z7310,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R Z7479 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,(R Z4875 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1917 117),Z5375,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6842,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z7694 u47 47),(R Z306 u15 15)⟩,⟨(R u57 Z1239 57),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,Z5559,Z2166,Z2166⟩,⟨(R u57 Z3002 57),Z7062,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4306,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1469,Z5079,Z1469,Z1469⟩,⟨(R Z2291 u124 124),Z5795,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3352,Z7189,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4740 u15 15) u78 78) u79 79) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5221 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6737,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3602,Z7356,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R Z7554 u47 47),(R u4 Z153 4)⟩,⟨Z1114,(R (R Z4907 u15 15) u79 79),Z1114,Z1114⟩,⟨Z2030,(R (R Z5444 u91 91) u102 102),Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z6888,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4094 u15 15) u79 79),Z7739,(R u4 Z353 4)⟩,⟨Z1311,(R (R (R Z5000 u15 15) u79 79) u102 102),Z1311,Z1311⟩,⟨Z2186,(R Z5664 u102 102),Z2186,Z2186⟩,⟨(R Z3074 u64 64),Z7084,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4390,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R Z5131 u102 102),Z1500,Z1500⟩,⟨Z2342,(R Z5851 u124 124),Z2342,Z2342⟩,⟨Z3418,(R Z7234 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z932,(R Z4777 u78 78),Z932,Z932⟩,⟨Z1740,(R Z5263 u103 103),Z1740,Z1740⟩,⟨Z2634,Z6759,Z2634,Z2634⟩,⟨Z3647,(R (R Z7392 u46 46) u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3884,(R Z7602 u47 47),(R u68 Z171 68)⟩,⟨Z1134,(R (R Z4927 u15 15) u79 79),Z1134,Z1134⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5466 u91 91),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2920 57),Z6940,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4130 u91 91),(R Z7787 u46 46),(R u65 Z415 65)⟩,⟨Z1339,(R (R Z5020 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2225,(R Z5700 u102 102),Z2225,Z2225⟩,⟨(R Z3183 u46 46),Z7123,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z645,(R Z4526 u103 103),Z645,Z645⟩,⟨Z1533,Z5160,Z1533,Z1533⟩,⟨Z2439,Z6456,Z2439,Z2439⟩,⟨Z3489,(R Z7280 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1813 u103 103),Z5291,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2666,Z6783,Z2666,Z2666⟩,⟨Z3712,Z7429,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7458 u47 47),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R Z5355 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),Z6823,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z243,(R Z4046 u78 78),(R Z7657 u47 47),Z243⟩,⟨(R u56 Z1186 56),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2136,(R Z5525 u102 102),Z2136,Z2136⟩,⟨(R u57 Z2952 57),(R Z7034 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4218,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1410,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1410,Z1410⟩,⟨Z2261,Z5756,Z2261,Z2261⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7164 u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z773,Z4704,Z773,Z773⟩,⟨(R u96 Z1637 96),Z5201,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2489,Z6716,Z2489,Z2489⟩,⟨Z3569,(R Z7328 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,Z7502,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R Z4882 u78 78),Z1090,Z1090⟩,⟨Z1937,Z5383,Z1937,Z1937⟩,⟨(R u117 (R u114 Z2786 114) 117),Z6846,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z4073 u15 15) u79 79) u102 102),(R Z7701 u46 46),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1270 121),(R (R Z4972 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,Z5570,Z2173,Z2173⟩,⟨(R u57 Z3012 57),Z7066,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4322 u91 91) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,Z5087,Z1473,Z1473⟩,⟨Z2295,Z5810,Z2295,Z2295⟩,⟨Z3359,Z7196,Z3359,Z3359⟩⟩,⟨⟨Z869,(R (R (R Z4744 u15 15) u78 78) u79 79),Z869,Z869⟩,⟨(R u65 Z1689 65),Z5234,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2598 114),Z6742,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3610,Z7360,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3868,(R Z7575 u47 47),(R u4 Z158 4)⟩,⟨Z1120,(R (R Z4912 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u56 Z2038 56),(R (R Z5449 u91 91) u102 102),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6897 u46 46),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4111 u15 15) u79 79) u124 124),(R Z7751 u47 47),(R u68 Z367 68)⟩,⟨Z1317,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1317,Z1317⟩,⟨Z2191,(R Z5671 u102 102),Z2191,Z2191⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7097,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4470 u102 102) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1508,(R Z5137 u102 102),Z1508,Z1508⟩,⟨Z2375,(R Z6016 u46 46),Z2375,Z2375⟩,⟨Z3425,(R Z7245 u47 47),Z3425,Z3425⟩⟩,⟨⟨Z956,(R (R Z4788 u78 78) u103 103),Z956,Z956⟩,⟨(R Z1760 u102 102),Z5270,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2645,Z6767,Z2645,Z2645⟩,⟨Z3672,Z7405,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z3973 u15 15) u78 78) u79 79),(R Z7624 u47 47),(R u1 Z176 1)⟩,⟨Z1143,(R (R Z4932 u15 15) u79 79),Z1143,Z1143⟩,⟨(R u57 Z2089 57),(R Z5476 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),(R Z6967 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4150,(R Z7819 u46 46),(R u65 Z424 65)⟩,⟨Z1344,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1344,Z1344⟩,⟨Z2234,(R Z5707 u102 102),Z2234,Z2234⟩,⟨(R u128 Z3199 128),Z7128,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4550 u103 103),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1541 96),Z5165,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6480 u46 46),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3501,Z7285,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4815 u78 78) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R Z5311 u124 124),Z1818,Z1818⟩,⟨(R u56 Z2684 56),(R Z6789 u46 46),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3725,Z7434,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R Z7441 u47 47),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R (R Z4839 u78 78) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z5325 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z6798,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3990 u78 78) u91 91),Z7641,(R u65 Z207 65)⟩,⟨Z1161,(R (R Z4938 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u57 Z2100 57),(R Z5483 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),(R Z6978 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z436,Z4163,(R Z7830 u47 47),Z436⟩,⟨Z1358,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1358,Z1358⟩,⟨Z2240,(R Z5718 u103 103),Z2240,Z2240⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7134 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z655,Z4595,Z655,Z655⟩,⟨Z1566,Z5173,Z1566,Z1566⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6547,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3530,Z7297,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,Z7468,(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R Z4863 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R Z5362 u102 102),Z1871,Z1871⟩,⟨(R u117 Z2750 117),Z6829,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4054 u15 15) u79 79),Z7676,(R (R Z276 u78 78) u102 102)⟩,⟨(R u96 Z1210 96),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2158 u46 46),(R Z5540 u103 103),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2979 121),Z7053,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4246,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1431 96),Z5066,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2269,Z5782,Z2269,Z2269⟩,⟨Z3323,Z7175,Z3323,Z3323⟩⟩,⟨⟨(R Z784 u32 32),Z4730,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1644 96),(R (R Z5210 u91 91) u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2494 128),Z6725,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3586,Z7337,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,Z7525,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R Z4897 u78 78),Z1100,Z1100⟩,⟨(R Z1949 u46 46),Z5398,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6859 u46 46),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4080 u15 15) u79 79) u103 103),(R Z7723 u46 46),(R u4 Z340 4)⟩,⟨Z1288,(R (R (R (R Z4991 u15 15) u79 79) u102 102) u103 103),Z1288,Z1288⟩,⟨Z2178,(R (R Z5653 u102 102) u103 103),Z2178,Z2178⟩,⟨(R u121 Z3037 121),Z7073,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4358 u91 91) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,(R Z5103 u102 102),Z1485,Z1485⟩,⟨Z2322,Z5821,Z2322,Z2322⟩,⟨Z3384,Z7215,Z3384,Z3384⟩⟩,⟨⟨(R u114 Z897 114),(R Z4752 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1706 u113 113),(R (R Z5255 u102 102) u124 124),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6749,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3632,(R Z7379 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3877,Z7586,(R u68 Z164 68)⟩,⟨Z1125,(R (R Z4919 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u56 Z2047 56),(R (R Z5456 u91 91) u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2881 56) u64 64),Z6917,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4116 u15 15) u79 79),(R Z7759 u46 46),(R u68 Z378 68)⟩,⟨Z1329,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1329,Z1329⟩,⟨(R Z2215 u47 47),(R Z5682 u102 102),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7108,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z607,(R Z4486 u102 102),Z607,Z607⟩,⟨Z1519,Z5149,Z1519,Z1519⟩,⟨(R Z2397 u78 78),(R Z6280 u46 46),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3445,Z7259,Z3445,Z3445⟩⟩,⟨⟨(R Z969 u91 91),(R Z4798 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1787,Z5278,Z1787,Z1787⟩,⟨Z2658,Z6774,Z2658,Z2658⟩,⟨Z3682,Z7417,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,Z7448,(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R (R Z4844 u78 78) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z5330,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z6808,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4011 u78 78),Z7646,(R u65 Z214 65)⟩,⟨Z1176,(R (R Z4943 u15 15) u79 79),Z1176,Z1176⟩,⟨(R u121 Z2117 121),(R Z5492 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2941 121),(R Z7005 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z459,Z4188,(R Z7838 u46 46),Z459⟩,⟨Z1367,(R (R (R Z5039 u15 15) u79 79) u124 124),Z1367,Z1367⟩,⟨Z2245,(R Z5731 u103 103),Z2245,Z2245⟩,⟨(R u128 Z3242 128),Z7143,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z663,Z4616,Z663,Z663⟩,⟨(R (R Z1578 u15 15) u32 32),Z5186,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2482,Z6581,Z2482,Z2482⟩,⟨Z3540,(R Z7303 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7475 u46 46),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R Z4869 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),(R Z5371 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6835 u46 46),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4059 u15 15) u79 79),Z7688,(R Z302 u15 15)⟩,⟨(R u96 Z1222 96),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2162 u46 46),Z5550,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2999,Z7058,Z2999,Z2999⟩⟩,⟨⟨Z523,Z4282,Z523,Z523⟩,⟨Z1450,(R Z5076 u102 102),Z1450,Z1450⟩,⟨Z2275,Z5789,Z2275,Z2275⟩,⟨Z3337,Z7183,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1649 96),(R Z5217 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2499 128),Z6734,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3594,Z7347,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3858,(R Z7535 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,(R (R Z4904 u15 15) u79 79),Z1108,Z1108⟩,⟨Z2000,(R Z5424 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2819 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4089 u15 15) u79 79),Z7736,(R u4 Z347 4)⟩,⟨Z1302,(R (R (R Z4995 u15 15) u79 79) u102 102),Z1302,Z1302⟩,⟨Z2183,(R (R (R Z5660 u102 102) u103 103) u124 124),Z2183,Z2183⟩,⟨Z3066,(R Z7079 u47 47),Z3066,Z3066⟩⟩,⟨⟨(R u68 Z574 68),(R Z4374 u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,(R Z5128 u102 102),Z1497,Z1497⟩,⟨Z2330,(R Z5836 u124 124),Z2330,Z2330⟩,⟨Z3412,Z7225,Z3412,Z3412⟩⟩,⟨⟨Z917,(R Z4763 u78 78),Z917,Z917⟩,⟨(R Z1735 u50 50),(R Z5259 u103 103),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6754,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3642,(R Z7385 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3881,Z7599,(R u68 Z168 68)⟩,⟨Z1129,(R (R Z4923 u15 15) u79 79),Z1129,Z1129⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z5463 u91 91) u103 103),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u57 Z2916 57),(R Z6928 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4120 u15 15) u79 79),(R Z7783 u46 46),(R u1 Z389 1)⟩,⟨Z1336,(R (R Z5016 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2222,(R Z5691 u102 102),Z2222,Z2222⟩,⟨(R Z3180 u64 64),(R Z7115 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4512 u102 102),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1528 96),Z5156,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2428,Z6425,Z2428,Z2428⟩,⟨Z3470,(R Z7275 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4805 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1793,Z5287,Z1793,Z1793⟩,⟨(R Z2662 u113 113),Z6780,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3707,Z7424,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,Z7455,(R u1 Z17 1)⟩,⟨(R u53 Z1032 53),(R (R Z4851 u78 78) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R (R Z5352 u102 102) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z6818,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,(R Z4043 u78 78),Z7650,Z228⟩,⟨Z1180,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1180,Z1180⟩,⟨(R u121 Z2125 121),(R Z5508 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),(R Z7027 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z466,(R Z4206 u102 102),Z466,Z466⟩,⟨Z1403,(R (R Z5049 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2256,(R (R Z5750 u103 103) u124 124),Z2256,Z2256⟩,⟨(R u128 Z3247 128),(R Z7160 u47 47),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R Z677 u46 46),Z4641,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1594,(R Z5197 u103 103),Z1594,Z1594⟩,⟨(R u128 Z2486 128),(R Z6657 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3563,(R Z7316 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,(R (R Z7483 u46 46) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R Z4876 u78 78),Z1076,Z1076⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5379 u124 124),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2762 53),Z6843,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z310,(R (R (R Z4063 u15 15) u79 79) u91 91),Z7695,Z310⟩,⟨(R u57 Z1242 57),(R (R Z4969 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2167,Z5564,Z2167,Z2167⟩,⟨(R u57 Z3003 57),Z7063,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4310,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1470,Z5080,Z1470,Z1470⟩,⟨(R Z2292 u124 124),Z5797,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3353,Z7190,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4741 u15 15) u78 78) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1653 96),Z5228,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6738,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3603,Z7357,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3862,Z7567,(R u4 Z155 4)⟩,⟨Z1115,(R (R (R Z4909 u15 15) u79 79) u102 102),Z1115,Z1115⟩,⟨Z2032,(R (R Z5445 u91 91) u102 102),Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z6889,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4096 u15 15) u79 79),Z7742,(R u68 Z361 68)⟩,⟨Z1312,(R (R (R Z5001 u15 15) u79 79) u102 102),Z1312,Z1312⟩,⟨Z2187,(R Z5665 u102 102),Z2187,Z2187⟩,⟨(R Z3075 u64 64),Z7085,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4410 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1505,(R Z5133 u102 102),Z1505,Z1505⟩,⟨Z2344,(R Z5872 u124 124),Z2344,Z2344⟩,⟨Z3420,Z7238,Z3420,Z3420⟩⟩,⟨⟨Z935,(R Z4779 u78 78),Z935,Z935⟩,⟨(R u114 Z1741 114),(R Z5266 u103 103),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2635,(R Z6760 u46 46),Z2635,Z2635⟩,⟨Z3649,(R Z7393 u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3885,(R Z7619 u46 46),(R u68 Z172 68)⟩,⟨Z1135,(R (R Z4928 u15 15) u79 79),Z1135,Z1135⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5470 u91 91) u124 124),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u57 Z2921 57),(R Z6942 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4134,(R Z7788 u47 47),(R u65 Z418 65)⟩,⟨Z1340,(R (R Z5021 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2226,(R Z5701 u102 102),Z2226,Z2226⟩,⟨(R u128 Z3196 128),(R Z7124 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4536 u103 103),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1535,(R Z5162 u124 124),Z1535,Z1535⟩,⟨(R (R Z2449 u79 79) u103 103),Z6457,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3493,Z7281,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4811 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1814 u103 103),Z5293,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2671 56),Z6784,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3713,(R Z7430 u46 46),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7462,(R u65 Z22 65)⟩,⟨(R u53 Z1039 53),(R (R Z4857 u78 78) u103 103),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1860 68),(R Z5356 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),Z6824,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z248,(R Z4047 u78 78),Z7661,Z248⟩,⟨(R u56 Z1189 56),(R (R (R (R Z4954 u15 15) u79 79) u91 91) u102 102),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2140,(R Z5530 u102 102),Z2140,Z2140⟩,⟨(R u57 Z2953 57),Z7038,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z490,Z4222,Z490,Z490⟩,⟨(R Z1415 u32 32),(R (R Z5056 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,Z5760,Z2264,Z2264⟩,⟨(R u128 (R u96 Z3306 96) 128),(R (R Z7167 u46 46) u47 47),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4722 u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1638 96),Z5203,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2490 128),Z6718,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3570,Z7330,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3831,Z7503,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z4884 u78 78),Z1093,Z1093⟩,⟨(R Z1945 u46 46),Z5388,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2788 117),Z6850,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R (R Z4075 u15 15) u79 79) u102 102),(R Z7708 u46 46),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1271 121),(R (R Z4974 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2174,Z5571,Z2174,Z2174⟩,⟨(R u57 Z3013 57),Z7069,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4323 u91 91) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,(R (R Z5090 u91 91) u102 102),Z1476,Z1476⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5814 u124 124),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3373,Z7197,Z3373,Z3373⟩⟩,⟨⟨Z885,(R (R (R Z4746 u15 15) u78 78) u79 79),Z885,Z885⟩,⟨(R u65 Z1692 65),(R (R Z5247 u102 102) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2599 114),Z6743,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3611,Z7364,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3873,Z7576,(R u68 Z160 68)⟩,⟨Z1121,(R (R Z4913 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u56 Z2040 56),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u56 Z2871 56),Z6902,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4112 u15 15) u79 79) u124 124),Z7754,(R u68 Z371 68)⟩,⟨Z1320,(R (R (R Z5005 u15 15) u79 79) u103 103),Z1320,Z1320⟩,⟨Z2193,(R Z5673 u102 102),Z2193,Z2193⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7098,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4474 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,(R Z5140 u103 103),Z1509,Z1509⟩,⟨Z2377,Z6077,Z2377,Z2377⟩,⟨Z3427,Z7248,Z3427,Z3427⟩⟩,⟨⟨(R Z964 u91 91),(R Z4789 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,(R Z5274 u124 124),Z1765,Z1765⟩,⟨Z2646,Z6768,Z2646,Z2646⟩,⟨Z3674,(R Z7407 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z3974 u15 15) u78 78) u79 79),(R (R Z7627 u46 46) u47 47),(R u1 Z180 1)⟩,⟨Z1146,(R (R (R Z4934 u15 15) u79 79) u124 124),Z1146,Z1146⟩,⟨(R u57 Z2091 57),(R (R Z5478 u91 91) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2928 57),(R Z6968 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4154,(R Z7820 u47 47),(R u65 Z427 65)⟩,⟨Z1346,(R (R Z5027 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2236,(R Z5710 u103 103),Z2236,Z2236⟩,⟨(R u128 Z3200 128),Z7129,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4578 u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1544,Z5167,Z1544,Z1544⟩,⟨(R (R Z2453 u79 79) u103 103),Z6509,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3503,(R (R Z7287 u46 46) u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z999 68),(R Z4819 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z5312,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2690 u50 50),(R Z6790 u47 47),(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3726,Z7435,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,Z7442,(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R (R Z4840 u78 78) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5326 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R Z6802 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4002 u78 78) u102 102),Z7643,(R u65 Z208 65)⟩,⟨Z1167,(R (R (R Z4940 u15 15) u79 79) u102 102),Z1167,Z1167⟩,⟨(R u57 Z2102 57),(R (R Z5485 u91 91) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),(R Z6979 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,(R Z4178 u124 124),(R Z7833 u46 46),Z440⟩,⟨Z1363,(R (R Z5034 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2241,(R Z5724 u103 103),Z2241,Z2241⟩,⟨(R Z3233 u64 64),Z7135,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z657,Z4604,Z657,Z657⟩,⟨Z1568,Z5176,Z1568,Z1568⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6549,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3531,Z7298,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R Z7470 u46 46),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R (R Z4865 u78 78) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),(R Z5363 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z6830,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4055 u15 15) u79 79),(R Z7678 u46 46),(R (R Z279 u78 78) u102 102)⟩,⟨(R u96 Z1213 96),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2159 u46 46),(R Z5541 u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7055,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4250,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1432 96),(R Z5070 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2270,(R Z5786 u124 124),Z2270,Z2270⟩,⟨Z3325,Z7178,Z3325,Z3325⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5211 u91 91) u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2495,(R Z6727 u46 46),Z2495,Z2495⟩,⟨Z3589,Z7338,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,(R Z7527 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R Z4901 u78 78) u124 124),Z1101,Z1101⟩,⟨(R Z1950 u46 46),Z5401,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6869,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4082 u15 15) u79 79),(R Z7724 u47 47),(R u4 Z341 4)⟩,⟨Z1291,(R (R (R Z4992 u15 15) u79 79) u102 102),Z1291,Z1291⟩,⟨Z2180,(R (R Z5655 u102 102) u103 103),Z2180,Z2180⟩,⟨(R u121 Z3039 121),Z7076,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4362 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,Z5113,Z1487,Z1487⟩,⟨Z2323,Z5822,Z2323,Z2323⟩,⟨Z3385,Z7217,Z3385,Z3385⟩⟩,⟨⟨(R u114 Z905 114),(R (R Z4753 u78 78) u91 91),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1712,(R Z5256 u102 102),Z1712,Z1712⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6751,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3633,Z7381,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3878,Z7588,(R u68 Z165 68)⟩,⟨Z1126,(R (R Z4920 u15 15) u79 79),Z1126,Z1126⟩,⟨(R u56 Z2050 56),(R (R Z5457 u91 91) u103 103),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u56 Z2883 56) u64 64),Z6919,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4117 u15 15) u79 79),(R Z7760 u47 47),(R u68 Z379 68)⟩,⟨Z1330,(R (R Z5012 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2216,(R (R Z5684 u102 102) u124 124),Z2216,Z2216⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7109,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z609,(R (R Z4502 u102 102) u124 124),Z609,Z609⟩,⟨Z1520,Z5152,Z1520,Z1520⟩,⟨(R (R Z2398 u78 78) u102 102),Z6329,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3446,Z7260,Z3446,Z3446⟩⟩,⟨⟨Z970,(R (R (R Z4801 u78 78) u91 91) u102 102),Z970,Z970⟩,⟨Z1788,Z5283,Z1788,Z1788⟩,⟨Z2659,(R Z6775 u46 46),Z2659,Z2659⟩,⟨Z3683,(R Z7419 u46 46),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R Z7449 u46 46),(R u1 Z14 1)⟩,⟨Z1023,(R (R (R Z4846 u78 78) u102 102) u124 124),Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z5333,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6809,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4038 u78 78) u124 124),Z7647,(R u65 Z218 65)⟩,⟨Z1177,(R (R Z4944 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u121 Z2119 121),(R Z5493 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2944 121),(R Z7006 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z461,Z4190,(R Z7840 u47 47),Z461⟩,⟨Z1394,(R (R Z5040 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2248,(R Z5733 u103 103),Z2248,Z2248⟩,⟨(R u128 Z3243 128),(R Z7154 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z664,Z4622,Z664,Z664⟩,⟨(R u96 Z1581 96),(R Z5191 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2483 128),(R Z6585 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3545,(R Z7304 u47 47),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R Z7476 u47 47),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z4873 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1887 53),(R Z5372 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6839,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4060 u15 15) u79 79),Z7691,(R Z303 u15 15)⟩,⟨(R Z1231 u120 120),(R (R (R Z4965 u15 15) u79 79) u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2163,Z5552,Z2163,Z2163⟩,⟨(R u57 Z3000 57),Z7059,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4285,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1455,(R Z5077 u103 103),Z1455,Z1455⟩,⟨(R Z2289 u124 124),(R Z5793 u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3341,(R Z7184 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5219 u91 91) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2500 128),Z6735,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3595,(R Z7349 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3859,(R Z7536 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,(R (R Z4905 u15 15) u79 79),Z1110,Z1110⟩,⟨(R Z2001 u47 47),(R Z5429 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),(R Z6879 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4091 u15 15) u79 79),(R Z7737 u46 46),(R u4 Z351 4)⟩,⟨Z1305,(R (R (R Z4997 u15 15) u79 79) u102 102),Z1305,Z1305⟩,⟨Z2184,(R (R Z5662 u102 102) u103 103),Z2184,Z2184⟩,⟨Z3072,Z7080,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z577 68),(R Z4378 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,(R Z5129 u102 102),Z1498,Z1498⟩,⟨Z2334,Z5837,Z2334,Z2334⟩,⟨Z3413,Z7228,Z3413,Z3413⟩⟩,⟨⟨Z926,(R Z4766 u78 78),Z926,Z926⟩,⟨(R Z1736 u50 50),(R Z5260 u103 103),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2613,Z6755,Z2613,Z2613⟩,⟨Z3644,Z7386,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3882,Z7600,(R u68 Z169 68)⟩,⟨Z1130,(R (R (R Z4925 u15 15) u79 79) u102 102),Z1130,Z1130⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5464 u91 91),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z2917 57),Z6930,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4122,(R Z7784 u47 47),(R u1 Z392 1)⟩,⟨Z1337,(R (R (R Z5018 u15 15) u79 79) u124 124),Z1337,Z1337⟩,⟨Z2223,(R Z5692 u102 102),Z2223,Z2223⟩,⟨(R (R Z3181 u46 46) u64 64),Z7118,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4518 u103 103),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1530 96),Z5157,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2430,Z6427,Z2430,Z2430⟩,⟨Z3471,Z7278,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4806 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,(R Z5289 u124 124),Z1799,Z1799⟩,⟨(R Z2663 u113 113),Z6781,(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3708,Z7425,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7456,(R u1 Z18 1)⟩,⟨(R u53 Z1033 53),(R (R Z4852 u78 78) u103 103),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1854 68),(R Z5353 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z6819,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z237,(R Z4044 u78 78),Z7654,Z237⟩,⟨Z1181,(R (R Z4950 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u121 Z2126 121),(R (R Z5521 u102 102) u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2949 57),(R Z7028 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z476,(R Z4210 u103 103),Z476,Z476⟩,⟨Z1404,(R (R Z5050 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2258,(R (R Z5751 u103 103) u124 124),Z2258,Z2258⟩,⟨Z3263,Z7161,Z3263,Z3263⟩⟩,⟨⟨Z758,Z4643,Z758,Z758⟩,⟨(R (R Z1605 u79 79) u91 91),Z5199,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2487,(R Z6661 u47 47),Z2487,Z2487⟩,⟨Z3564,Z7323,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R Z7484 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R Z4880 u78 78) u124 124),Z1087,Z1087⟩,⟨Z1928,Z5380,Z1928,Z1928⟩,⟨(R u53 Z2763 53),(R Z6844 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4064 u15 15) u79 79) u91 91),Z7699,(R Z328 u79 79)⟩,⟨(R u57 Z1248 57),(R (R Z4970 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2169,Z5565,Z2169,Z2169⟩,⟨(R u57 Z3010 57),(R Z7064 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z546,(R Z4314 u91 91),Z546,Z546⟩,⟨Z1471,Z5081,Z1471,Z1471⟩,⟨(R Z2293 u124 124),Z5800,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3355,Z7191,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5232 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6739,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3606,(R Z7358 u46 46),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3864,Z7568,(R u4 Z156 4)⟩,⟨Z1118,(R (R (R Z4910 u15 15) u79 79) u103 103),Z1118,Z1118⟩,⟨(R u56 Z2033 56),(R (R Z5446 u91 91) u102 102),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2845 117),Z6891,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4104 u15 15) u79 79),(R Z7744 u46 46),(R u68 Z365 68)⟩,⟨Z1313,(R (R (R Z5002 u15 15) u79 79) u103 103),Z1313,Z1313⟩,⟨Z2188,(R Z5667 u102 102),Z2188,Z2188⟩,⟨(R Z3078 u64 64),Z7089,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4414,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1506,(R (R Z5135 u102 102) u124 124),Z1506,Z1506⟩,⟨Z2346,Z5985,Z2346,Z2346⟩,⟨Z3422,Z7242,Z3422,Z3422⟩⟩,⟨⟨Z938,(R Z4782 u78 78),Z938,Z938⟩,⟨(R u114 Z1746 114),Z5268,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2639,Z6764,Z2639,Z2639⟩,⟨Z3651,Z7399,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3886,Z7621,(R u68 Z173 68)⟩,⟨Z1137,(R (R Z4929 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2083,(R Z5472 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z6944,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4142 u102 102),(R (R Z7791 u46 46) u47 47),(R u65 Z421 65)⟩,⟨Z1342,(R (R Z5022 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2232,(R (R Z5705 u102 102) u124 124),Z2232,Z2232⟩,⟨(R u128 Z3197 128),(R Z7125 u47 47),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4542 u103 103) u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1537 96),Z5163,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2450 u79 79),Z6469,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3495,(R Z7283 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4812 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,Z5296,Z1815,Z1815⟩,⟨(R u56 Z2673 56),Z6787,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3718,(R Z7431 u47 47),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,Z7463,(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R (R Z4858 u78 78) u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1862 68),(R Z5358 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),(R Z6825 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z249,(R Z4048 u78 78),Z7673,Z249⟩,⟨(R u56 Z1192 56),(R (R (R (R Z4955 u15 15) u79 79) u91 91) u103 103),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2151,(R Z5531 u102 102),Z2151,Z2151⟩,⟨(R u57 Z2956 57),Z7042,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4226,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1418,Z5057,Z1418,Z1418⟩,⟨Z2266,Z5763,Z2266,Z2266⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7168 u46 46),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4723 u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5205 u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2491,Z6719,Z2491,Z2491⟩,⟨Z3575,Z7332,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3832,Z7506,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1095,(R Z4887 u78 78),Z1095,Z1095⟩,⟨(R Z1946 u46 46),Z5389,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2806,Z6851,Z2806,Z2806⟩⟩,⟨⟨Z334,(R (R (R Z4076 u15 15) u79 79) u102 102),(R Z7715 u47 47),Z334⟩,⟨(R u121 Z1279 121),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,Z5580,Z2175,Z2175⟩,⟨(R u57 Z3014 57),Z7070,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4326 u91 91) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1478,(R Z5092 u91 91),Z1478,Z1478⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5815 u124 124),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3375,(R Z7198 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R Z887 u50 50),(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1694 65),(R Z5248 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2600 114),(R Z6744 u46 46),(R u114 Z2600 114),(R u114 Z2600 114)⟩,⟨Z3613,Z7365,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3874,Z7578,(R u68 Z161 68)⟩,⟨Z1122,(R (R Z4914 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u56 Z2042 56),(R (R Z5452 u91 91) u102 102),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2875 56),Z6904,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4113 u15 15) u79 79),(R Z7755 u46 46),(R u68 Z372 68)⟩,⟨Z1322,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1322,Z1322⟩,⟨Z2198,(R Z5678 u102 102),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7103 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4478 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1510,(R Z5141 u103 103),Z1510,Z1510⟩,⟨Z2380,(R Z6088 u46 46),Z2380,Z2380⟩,⟨Z3428,(R Z7253 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z966,(R Z4792 u78 78),Z966,Z966⟩,⟨Z1770,Z5275,Z1770,Z1770⟩,⟨Z2647,Z6769,Z2647,Z2647⟩,⟨Z3675,Z7411,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z3975 u15 15) u78 78) u79 79),Z7633,(R u1 Z186 1)⟩,⟨Z1151,(R (R Z4935 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u57 Z2093 57),(R Z5479 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2929 57),Z6969,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4158,(R Z7823 u46 46),(R u65 Z428 65)⟩,⟨Z1347,(R (R Z5028 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2237,(R Z5712 u103 103),Z2237,Z2237⟩,⟨Z3204,Z7131,Z3204,Z3204⟩⟩,⟨⟨(R Z651 u79 79),Z4582,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1551 u78 78),(R Z5169 u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2454,(R Z6517 u46 46),Z2454,Z2454⟩,⟨Z3505,Z7294,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4824 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R (R Z5316 u91 91) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2695 114),Z6791,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3727,Z7438,Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33282 ok33282)
