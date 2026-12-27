import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s27709 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135001673158066220) (lf 90117) (lf 90117)) (node (lf 15637815465) (lf 810742497369554988) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784527) (lf 113257751412814) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859763) (lf 17181671523) (lf 1859763) (lf 1859763))) (node (node (lf 13624254603) (lf 113258624122958) (lf 13624254603) (lf 13624254603)) (node (lf 97318457376912) (lf 837765194645454894) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038939215151126) (lf 9371972927815693402198) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061709118554302) (lf 7674638249566820237332) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 99516071190675) (lf 837764092583575580) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389091373) (lf 9371864822732938641460) (lf 8389091373) (lf 8389091373)) (node (lf 1585320401457315872) (lf 1022435872064864268) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260741) (lf 7674701308757696561188) (lf 3260741) (lf 3260741))) (node (node (lf 12819112079) (lf 981897974504865820) (lf 12819112079) (lf 12819112079)) (node (lf 127008023044291) (lf 8486466146488078221370) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 1044959918857977888) (lf 1859787) (lf 1859787)) (node (lf 3482023) (lf 972891875030270032) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 918833288956182580) (lf 1335443) (lf 1335443)) (node (lf 3288703013) (lf 7896125292435443646508) (lf 3288703013) (lf 3288703013)) (node (lf 1071971074416623758) (lf 9298185947122674466894) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443547829) (lf 1153002877862707212) (lf 16443547829) (lf 16443547829))) (node (node (lf 918828891648401540) (lf 139646903238740) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 963865983540953134) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 9298185953719744233562) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260681) (lf 1153018271696814102) (lf 3260681) (lf 3260681))) (node (node (lf 1761431) (lf 927837185984806940) (lf 1761431) (lf 1761431)) (node (lf 1564859) (lf 981883681256456244) (lf 1564859) (lf 1564859)) (node (lf 9003074085041039229092) (lf 1022431474152505358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260753) (lf 1153030368069730352) (lf 3260753) (lf 3260753))) (node (node (lf 10805772432) (lf 981902372551442460) (lf 10805772432) (lf 10805772432)) (node (lf 7047094345) (lf 1135009369001033786) (lf 7047094345) (lf 7047094345)) (node (lf 16980484325) (lf 1022431475763118118) (lf 16980484325) (lf 16980484325)) (lf 3391869))) (node (node (node (lf 1171591) (lf 963872583764852794) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 1135001672419541036) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858316945) (lf 119853210615892) (lf 114912858316945) (lf 114912858316945)) (node (lf 13872496543863466164280) (lf 7969876222341210996748) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3288473613) (lf 1135024762902249558) (lf 3288473613) (lf 3288473613)) (node (lf 16577454265) (lf 9298140893534214635566) (lf 16577454265) (lf 16577454265)) (node (lf 12765696389844703002650) (lf 138546787582048) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227927) (lf 140752253567002) (lf 3227927) (lf 3227927))) (node (node (lf 10805780629) (lf 981883680853491740) (lf 10805780629) (lf 10805780629)) (node (lf 466977) (lf 98964100481076) (lf 466977) (lf 466977)) (node (lf 57731273498665) (lf 140752723279892) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391835) (lf 7969930289725995352120) (lf 3391835) (lf 3391835))) (node (node (lf 8412490009117514285188) (lf 126450683084828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107553867) (lf 927853679062138956) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 1022435875017654328) (lf 17114718439) (lf 17114718439)) (lf 98964972404764))) (node (node (node (lf 1384581) (lf 112159112429644) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 1144008871808598060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 139646433362004) (lf 14698569923) (lf 14698569923)) (node (lf 1153060609606975724) (lf 1153025967741452302) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1543675923) (lf 126452763656294) (lf 1543675923) (lf 1543675923)) (node (lf 4228341787) (lf 7600896326860307644468) (lf 4228341787) (lf 4228341787)) (node (lf 53332690034775) (lf 138546787582064) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 1153025968949411872) (lf 3260711) (lf 3260711))) (node (node (lf 981886983751221386) (lf 102262098051100) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907571876035) (lf 8412643141396086767674) (lf 125907571876035) (lf 125907571876035)) (node (lf 893003) (lf 1022425977399590938) (lf 893003) (lf 893003)) (node (lf 3457381) (lf 140750239809598) (lf 3457381) (lf 3457381))) (node (node (lf 3288670247) (lf 139646433361948) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 9371909871923351961676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974899) (lf 1022435875957178438) (lf 974899) (lf 974899)) (lf 8926461980)))) (node (node (node (node (lf 548875) (lf 927837189676056622) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 837764094328520748) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 8486466157483194499150) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389599349) (lf 17181728862) (lf 8389599349) (lf 8389599349))) (node (node (lf 7453250302387237781643) (lf 1144027563976278094) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187619) (lf 9297996778346138517550) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 117655798153302) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249059068) (lf 7969876226739257507860) (lf 17249059068) (lf 17249059068))) (node (node (lf 98966248267908) (lf 963864884028997660) (lf 98966248267908) (lf 98966248267908)) (node (lf 1024053) (lf 963869282075836468) (lf 1024053) (lf 1024053)) (node (lf 827491) (lf 140752723214348) (lf 827491) (lf 827491)) (node (lf 3211591) (lf 1153025969352065062) (lf 3211591) (lf 3211591))) (node (node (lf 12819030159) (lf 113257214492700) (lf 12819030159) (lf 12819030159)) (node (lf 8486466154191170060422) (lf 9371909862027747311674) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 1022418281489170468) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424627) (lf 1044949469739335760) (lf 3424627) (lf 3424627)))) (node (node (node (lf 106501) (lf 981883683739484212) (lf 106501) (lf 106501)) (node (lf 90673421184014633310388236) (lf 927836086876094508) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62127843434573) (lf 9371981930616901648462) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 9961593105863934074886) (lf 117656670437462) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 31339638464533) (lf 1135002771931168814) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 119854821408858) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 6493974574551758274586) (lf 3244301) (lf 3244301))) (node (node (lf 3825410071) (lf 95663954444316) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 9371927873127721943092) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 140752723230734) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 8560226095687728234544) (lf 3424597) (lf 3424597))) (node (node (lf 11476983971) (lf 117655261069340) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 1026922977675739194) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 855780692867924016) (lf 16980484269) (lf 16980484269)) (lf 3506557))) (node (node (node (lf 204817) (lf 1035930177802911802) (lf 204817) (lf 204817)) (node (lf 34637770711055) (lf 963864885774172204) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912791199888) (lf 8053850196) (lf 114912791199888) (lf 114912791199888)) (node (lf 1040507) (lf 140752253452300) (lf 1040507) (lf 1040507))) (node (node (lf 5436219409) (lf 1144034161046044762) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270038) (lf 1144009971320225838) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 121510733439131) (lf 9298194966416557129828) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244315) (lf 7969786161343779700768) (lf 3244315) (lf 3244315))) (node (node (lf 14563942553) (lf 98963563118620) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 918836584202731578) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 1022425977131155478) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539291) (lf 990910677626060856) (lf 3539291) (lf 3539291))) (node (node (lf 10846892702916925472774) (lf 139646433230876) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980291) (lf 9298086866831360507980) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 1022431477373730878) (lf 17114718383) (lf 17114718383)) (lf 102263641554972))) (node (node (node (lf 1646737) (lf 1144026464464650316) (lf 1646737) (lf 1646737)) (node (lf 3288719405) (lf 1135001672419770412) (lf 3288719405) (lf 3288719405)) (node (lf 48933972254741) (lf 981902372954128470) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 1153030365788028942) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 1144040758115811430) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 837768493180338228) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 1022398488668962828) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408175) (lf 936836689732173856) (lf 3408175) (lf 3408175))) (node (node (lf 15944730714125) (lf 927853678659469340) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 9298086856935755857978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 124804905287706) (lf 909355) (lf 909355)) (node (lf 3424615) (lf 936856480941473860) (lf 3424615) (lf 3424615))) (node (node (lf 7046766629) (lf 7527055302971760164908) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301381) (lf 112157703012428) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395718072385586) (lf 1022435876628267088) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 139647037456412)))) (node (node (node (node (lf 1204357) (lf 95666437881902) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 8412553061706957799468) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967751) (lf 981897974907617358) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566565) (lf 639588119208902668) (lf 8389566565) (lf 8389566565))) (node (node (lf 80999653353768227677749252) (lf 119855693643860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550840499) (lf 9298077843139431333934) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068054) (lf 1144031961552978006) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195139) (lf 1153035863748902932) (lf 3195139) (lf 3195139))) (node (node (lf 1252047977019793414) (lf 1035922479140667420) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 8389042221) (lf 98964100251700) (lf 8389042221) (lf 8389042221)) (node (lf 1859779) (lf 1022405085873045518) (lf 1859779) (lf 1859779)) (node (lf 3375437) (lf 1153022671488221232) (lf 3375437) (lf 3375437))) (node (node (lf 104464343318670) (lf 117653516222492) (lf 104464343318670) (lf 104464343318670)) (node (lf 4899528773) (lf 981886980865081402) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 1022431475628900388) (lf 7584194637) (lf 7584194637)) (node (lf 3408249) (lf 140752254074968) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155205) (lf 98964972961844) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907620) (lf 927836088755142700) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418129) (lf 1135020364117508174) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114783975) (lf 7969714092754625363980) (lf 17114783975) (lf 17114783975))) (node (node (lf 13892968591) (lf 1035945570965700694) (lf 13892968591) (lf 13892968591)) (node (lf 828761849185206420) (lf 963865985285799982) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564376776) (lf 1035953265466703968) (lf 14564376776) (lf 14564376776)) (node (lf 3244303) (lf 990879889286758426) (lf 3244303) (lf 3244303))) (node (node (lf 5972893717) (lf 95665565057052) (lf 5972893717) (lf 5972893717)) (node (lf 17114325167) (lf 1135006070466150452) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 1022418280415428628) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408215) (lf 8560262124484747264048) (lf 3408215) (lf 3408215))) (node (node (lf 55528894341157) (lf 119853210615836) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 9298194943326812946490) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 124809335144496) (lf 7584211023) (lf 7584211023)) (lf 3441023))) (node (node (node (lf 598057) (lf 102263641997370) (lf 598057) (lf 598057)) (node (lf 91277957943850287122137102) (lf 981879283209945132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 125351842578516) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 720654012013346830) (lf 2089211) (lf 2089211))) (node (node (lf 14026940559) (lf 139646903238752) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 1035923579860729902) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 1135032458745413732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 7674674284960909033504) (lf 3244321) (lf 3244321))) (node (node (lf 50031738707979) (lf 918836583665713180) (lf 50031738707979) (lf 50031738707979)) (node (lf 14161600707) (lf 8486421110491804434490) (lf 14161600707) (lf 14161600707)) (node (lf 128108608659657) (lf 124804636852246) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408225) (lf 140749837156408) (lf 3408225) (lf 3408225))) (node (node (lf 11745435815) (lf 1135032458745249820) (lf 11745435815) (lf 11745435815)) (node (lf 14698537163) (lf 112157702914124) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488510992432) (lf 1022425980218163268) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 117656804573212))) (node (node (node (lf 7379454317793767374980) (lf 963883579015348302) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703087) (lf 810743596075876398) (lf 7583703087) (lf 7583703087)) (node (lf 12544308434414017740820) (lf 9371927891819419615318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902398014) (lf 5903651739295679725588) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013756563) (lf 139646903238768) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 837768494790950964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 1022407284762116108) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473723) (lf 8560262115688654241824) (lf 3473723) (lf 3473723))) (node (node (lf 2214830101) (lf 112156629106716) (lf 2214830101) (lf 2214830101)) (node (lf 56630687948871) (lf 102261024522298) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 1022413883174158368) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391851) (lf 140750642462788) (lf 3391851) (lf 3391851))) (node (node (lf 11342766245) (lf 8043564137036567134252) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 1026932872743518284) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 140752723771472) (lf 2007251) (lf 2007251)) (lf 94566926155820)))) (node (node (node (node (lf 1204359) (lf 95666438078510) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 9297996777246626889772) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656582) (lf 113257751511118) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852564533) (lf 7674512144379207122956) (lf 7852564533) (lf 7852564533))) (node (node (lf 112711552835723) (lf 9060614228) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466531) (lf 8486430111093989425198) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 1135026961187078234) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 140752253517844) (lf 3383707) (lf 3383707))) (node (node (lf 14429659287) (lf 1144008871808172060) (lf 14429659287) (lf 14429659287)) (node (lf 8523341883) (lf 963869282746941492) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 1022418280012775438) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490125) (lf 8560145030894435418160) (lf 3490125) (lf 3490125))) (node (node (lf 6509830173) (lf 7516880924) (lf 6509830173) (lf 6509830173)) (node (lf 5436416069) (lf 1026922976333529146) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 1044959919126413348) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 140753059414120) (lf 3506553) (lf 3506553)))) (node (node (node (lf 122887) (lf 927843786745823290) (lf 122887) (lf 122887)) (node (lf 1062946280693858444) (lf 981879282807242796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901283135817486237712) (lf 117655261069396) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023655) (lf 8560081960708442816524) (lf 2023655) (lf 2023655))) (node (node (lf 2214731791) (lf 117656670634070) (lf 2214731791) (lf 2214731791)) (node (lf 1098977826827436180) (lf 981880382721572910) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311374549144) (lf 1144040757645852768) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195157) (lf 990888685379911706) (lf 3195157) (lf 3195157))) (node (node (lf 10268893333) (lf 918833285130780700) (lf 10268893333) (lf 10268893333)) (node (lf 4228325425) (lf 1026919679140855860) (lf 4228325425) (lf 4228325425)) (node (lf 9076870067985174806694) (lf 1022435872601735188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227993) (lf 1044931877553291312) (lf 3227993) (lf 3227993))) (node (node (lf 99517413499043) (lf 119854821228572) (lf 99517413499043) (lf 99517413499043)) (node (lf 8560262142083443769540) (lf 1144016568390123578) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927727) (lf 140749300523056) (lf 7449927727) (lf 7449927727)) (lf 94567060045852))) (node (node (node (lf 1384583) (lf 1144016568994218042) (lf 1384583) (lf 1384583)) (node (lf 131403519221903) (lf 1026915279752134700) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 126451891093588) (lf 6107586627) (lf 6107586627)) (node (lf 1711436586065756268) (lf 8560081961807954444302) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11879587985) (lf 125353252028516) (lf 11879587985) (lf 11879587985)) (node (lf 12416622761) (lf 1144009971320356910) (lf 12416622761) (lf 12416622761)) (node (lf 14832845004) (lf 1144040757645934694) (lf 14832845004) (lf 14832845004)) (node (lf 3227941) (lf 1153022670414479392) (lf 3227941) (lf 3227941))) (node (node (lf 14698111123) (lf 981886979388424220) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 927843783457488954) (lf 55531042086981) (lf 55531042086981)) (node (lf 1049465172316979368) (lf 1022408385213284378) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3514795) (lf 8560226103384309628990) (lf 3514795) (lf 3514795))) (node (node (lf 15503581351) (lf 1135033558256893980) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 963882476886474828) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 124807723860036) (lf 974965) (lf 974965)) (lf 125353251864604))) (node (node (node (lf 1812062219) (lf 1035941172919189582) (lf 1812062219) (lf 1812062219)) (node (lf 97318524526737) (lf 7600896323561772761134) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775720983) (lf 1135024762163822678) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358887615) (lf 7674566191972782178324) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801187861) (lf 1144052852743716988) (lf 46732801187861) (lf 46732801187861)) (node (lf 1024059) (lf 918833285667848244) (lf 1024059) (lf 1024059)) (node (lf 53332690018337) (lf 1022421578413490188) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440961) (lf 140748226543648) (lf 3440961) (lf 3440961))) (node (node (lf 10805797007) (lf 112158239719452) (lf 10805797007) (lf 10805797007)) (node (lf 118211393167559) (lf 102262635135034) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941675) (lf 1022431475360464928) (lf 1941675) (lf 1941675)) (node (lf 3375473) (lf 972886377472131142) (lf 3375473) (lf 3375473))) (node (node (lf 11879653541) (lf 6862999537914772619308) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 1135019264605880396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 1044953869060997208) (lf 2023603) (lf 2023603)) (lf 1026915281966759980))))) (node (node (node (node (node (lf 90119) (lf 810743599364210734) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 8412526040109193527340) (lf 15637881001) (lf 15637881001)) (node (lf 52232104534087) (lf 1135020364117213262) (lf 52232104534087) (lf 52232104534087)) (node (lf 1728691) (lf 17181728988) (lf 1728691) (lf 1728691))) (node (node (lf 10403045515) (lf 1135020364721520718) (lf 10403045515) (lf 10403045515)) (node (lf 97318323159184) (lf 8486340039101441851438) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511405016791359471638) (lf 1035945570093285462) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1148555360443678910) (lf 990888684977258516) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 810731505810817156) (lf 918828887084204060) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389091357) (lf 8043708256622689763380) (lf 8389091357) (lf 8389091357)) (node (lf 1585320401457250336) (lf 124809334849548) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293509) (lf 7969876235535350530084) (lf 3293509) (lf 3293509))) (node (node (lf 10403111055) (lf 113256140750876) (lf 10403111055) (lf 10403111055)) (node (lf 127008023109831) (lf 963872582355566650) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 140752723378208) (lf 1859755) (lf 1859755)) (node (lf 3506545) (lf 1153040265822011472) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597587) (lf 927840488210939956) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 8043699245025388494892) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 1035941171509903438) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023543) (lf 5903651734897633214476) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 981902375437156438) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 95663954755630) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769429) (lf 1035947768579670106) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 891795195900248086) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 95663149137948) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 8412697181293080428596) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 1022435872199081998) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3342673) (lf 7969930285327948841008) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 117654187327516) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 1144016568389992506) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 124809335062566) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 1237127) (lf 963872583899070522) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 1144008871808499756) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912791199944) (lf 1135026961187029076) (lf 114912791199944) (lf 114912791199944)) (node (lf 13872496543863466033208) (lf 1153035863212032012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5435957261) (lf 1144031962022789206) (lf 5435957261) (lf 5435957261)) (node (lf 12416508055) (lf 1035923578652721198) (lf 12416508055) (lf 12416508055)) (node (lf 12765696389844702937114) (lf 139646433427552) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277079) (lf 140747823890458) (lf 3277079) (lf 3277079))) (node (node (lf 12416393365) (lf 98962489376796) (lf 12416393365) (lf 12416393365)) (node (lf 401441) (lf 1144013269855240244) (lf 401441) (lf 401441)) (node (lf 66528037642343) (lf 1022405086409916438) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440987) (lf 990906279579484216) (lf 3440987) (lf 3440987))) (node (node (lf 8412526037914533249156) (lf 7516979228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107521091) (lf 7896134317226884448332) (lf 6107521091) (lf 6107521091)) (node (lf 16040911055) (lf 124809335210040) (lf 16040911055) (lf 16040911055)) (lf 98959536390151))) (node (node (node (lf 1646725) (lf 112159112495180) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 1026915280557473836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 138546787582036) (lf 14698569875) (lf 14698569875)) (node (lf 1153060609606975708) (lf 7305793436785970806798) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1812111379) (lf 126452897874022) (lf 1812111379) (lf 1812111379)) (node (lf 3959840795) (lf 837768492375031860) (lf 3959840795) (lf 3959840795)) (node (lf 53332690034767) (lf 1144052852273938544) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 891800693458386976) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 102262634922012) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 8486430117691059191866) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 1022431474957811738) (lf 892971) (lf 892971)) (node (lf 3506533) (lf 1153049060707205182) (lf 3506533) (lf 3506533))) (node (node (lf 7046766631) (lf 138546787581980) (lf 7046766631) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 8486484170782192386124) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811091) (lf 124809335324742) (lf 811091) (lf 811091)) (lf 9060679708)))) (node (node (node (node (lf 286739) (lf 95666437783598) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 7896044227642150830124) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 963883577471844430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131109) (lf 140753059471464) (lf 8121131109) (lf 8121131109))) (node (node (lf 1155085) (lf 1144027564110495822) (lf 1155085) (lf 1155085)) (node (lf 3959840803) (lf 9371783754641110941742) (lf 3959840803) (lf 3959840803)) (node (lf 135804116066455) (lf 1135024762163953750) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249059068) (lf 882786897133862932) (lf 17249059068) (lf 17249059068))) (node (node (lf 1237015) (lf 981879282806915100) (lf 1237015) (lf 1237015)) (node (lf 368669) (lf 981883680853753908) (lf 368669) (lf 368669)) (node (lf 843875) (lf 1022398488803180558) (lf 843875) (lf 843875)) (node (lf 3227975) (lf 891803991993270310) (lf 3227975) (lf 3227975))) (node (node (lf 855771900466610318) (lf 113257751363612) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8486466157489772093574) (lf 981886979791339578) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941613) (lf 1022424878559035428) (lf 1941613) (lf 1941613)) (node (lf 3473779) (lf 140751447769168) (lf 3473779) (lf 3473779)))) (node (node (node (lf 172037) (lf 98964972765236) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 7896134299634698403884) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 113257751642190) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 1153006176397639692) (lf 8523800679) (lf 8523800679))) (node (node (lf 13892722831) (lf 117656804655190) (lf 13892722831) (lf 13892722831)) (node (lf 3557072917) (lf 8043744282121173909550) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769369) (lf 1135026961187209306) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 7010483408616565243930) (lf 3260685) (lf 3260685))) (node (node (lf 5972893719) (lf 1026916379263352860) (lf 5972893719) (lf 5972893719)) (node (lf 1564847) (lf 1026919677798645812) (lf 1564847) (lf 1564847)) (node (lf 57731273252903) (lf 1022401787740766228) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 1153035865627951152) (lf 3473749) (lf 3473749))) (node (node (lf 8338730055520019054755) (lf 117655797940252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 9298185936127558189114) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 1022424879364341808) (lf 15906480301) (lf 15906480301)) (lf 3359103))) (node (node (node (lf 335889) (lf 1035930175722176519) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169894) (lf 963864886311043116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912791167120) (lf 138546787385428) (lf 114912791167120) (lf 114912791167120)) (node (lf 1007707) (lf 140746884366348) (lf 1007707) (lf 1007707))) (node (node (lf 9731956877) (lf 1144034161180262490) (lf 9731956877) (lf 9731956877)) (node (lf 1107986675349635222) (lf 1026916380069101614) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126020867820241098) (lf 9371981942711529554020) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277083) (lf 990888685782564896) (lf 3277083) (lf 3277083))) (node (node (lf 14564139161) (lf 98964099989532) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 7896125300132025040954) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 1022431474689376278) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277151) (lf 972878680890736696) (lf 3277151) (lf 3277151))) (node (node (lf 88859811084653856798556166) (lf 1035953265466703900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 963882476215369804) (lf 14698520779) (lf 14698520779)) (node (lf 16040714415) (lf 140750239850558) (lf 16040714415) (lf 16040714415)) (lf 113258757996572))) (node (node (node (lf 1384601) (lf 113258623828046) (lf 1384601) (lf 1384601)) (node (lf 62125695688749) (lf 1144008871808729132) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623812) (lf 981902374027870294) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 69826975096895) (lf 1153035863346249742) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013707411) (lf 1144040758250029158) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078634) (lf 8412553066105004310580) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825498701903) (lf 1022399588180606988) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457327) (lf 1153035864554209312) (lf 3457327) (lf 3457327))) (node (node (lf 1946378261) (lf 112155823800348) (lf 1946378261) (lf 1946378261)) (node (lf 1026930679425286276) (lf 9371873833230728282170) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811083) (lf 1044959918455324698) (lf 811083) (lf 811083)) (node (lf 3457383) (lf 8560226106682844512324) (lf 3457383) (lf 3457383))) (node (node (lf 3825606697) (lf 7600842279266732589100) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 112158239883340) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 124809335406672) (lf 2023669) (lf 2023669)) (lf 783720902088310828)))) (node (node (node (node (lf 1335429) (lf 95666572099630) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 8486340038001930223660) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 981897975981359182) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566549) (lf 5682263784414951669772) (lf 8389566549) (lf 8389566549))) (node (node (lf 81000833945388945089052676) (lf 125353251864660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 927837186387722286) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 9372081014206750490710) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 990910675210141716) (lf 3260675) (lf 3260675))) (node (node (lf 1252047976952643590) (lf 94565516541980) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8388976669) (lf 1135006070466052148) (lf 8388976669) (lf 8388976669)) (node (lf 1859747) (lf 1022407284896333838) (lf 1859747) (lf 1859747)) (node (lf 3391821) (lf 7674701315354766327856) (lf 3391821) (lf 3391821))) (node (node (lf 104464343285902) (lf 119852807913500) (lf 104464343285902) (lf 104464343285902)) (node (lf 5436416071) (lf 981886981401952314) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 936838890701586468) (lf 7584194605) (lf 7584194605)) (node (lf 3424633) (lf 140751984640088) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1220741) (lf 1135006071070359604) (lf 1220741) (lf 1220741)) (node (lf 8707655931444491223180) (lf 927836089292013612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 981902372551442516) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114783959) (lf 720652912501719052) (lf 17114783959) (lf 17114783959))) (node (node (lf 7600842263877932630150) (lf 1035945571099918422) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098979476296319140) (lf 963865985822670894) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311374549144) (lf 125351842578528) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260687) (lf 720660609083113498) (lf 3260687) (lf 3260687))) (node (node (lf 3825475609) (lf 1135002771930857500) (lf 3825475609) (lf 3825475609)) (node (lf 516153) (lf 1144013269855109172) (lf 516153) (lf 516153)) (node (lf 9076870068535266394310) (lf 1022424877485293588) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 1153040263674527792) (lf 3424599) (lf 3424599))) (node (node (lf 88253503491431971867082756) (lf 1026940568519524380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 9371981919621785370682) (lf 14564335817) (lf 14564335817)) (node (lf 7584210991) (lf 1044959919931719728) (lf 7584210991) (lf 7584210991)) (lf 3473791))) (node (node (node (lf 79791760605869320014184452) (lf 102263507845178) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 8486484153190006341676) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 125352379449428) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 7674584203072756809742) (lf 2056411) (lf 2056411))) (node (node (lf 10805715085) (lf 1035953267547095140) (lf 10805715085) (lf 10805715085)) (node (lf 8120639541) (lf 9298194936729743179822) (lf 8120639541) (lf 8120639541)) (node (lf 1126020317460381850) (lf 1144039658134372452) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277089) (lf 7969822190140798730272) (lf 3277089) (lf 3277089))) (node (node (lf 10404224881745549475850) (lf 927843783054671900) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161633475) (lf 918836586081779770) (lf 14161633475) (lf 14161633475)) (node (lf 128108541542600) (lf 1044959918186889238) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440993) (lf 882809986878046270) (lf 3440993) (lf 3440993))) (node (node (lf 15503532199) (lf 1144039658134208540) (lf 15503532199) (lf 15503532199)) (node (lf 13893197963) (lf 112158239785036) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510795824) (lf 1022431477776384068) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 119855827861532))) (node (node (node (lf 1138699) (lf 981897977524863054) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 8043591159733843034158) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486509076) (lf 1026938369496318038) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14093884496544365527102) (lf 6493947549655459119124) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161240211) (lf 139647037456496) (lf 14161240211) (lf 14161240211)) (node (lf 483381) (lf 9297996781644673400884) (lf 483381) (lf 483381)) (node (lf 69825364418639) (lf 1022408384273760268) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506491) (lf 1153040262600785952) (lf 3506491) (lf 3506491))) (node (node (lf 2214830093) (lf 1026932871938015260) (lf 2214830093) (lf 2214830093)) (node (lf 98530627489893313900199942) (lf 1026922976333430842) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 1022418281220735008) (lf 1958125) (lf 1958125)) (node (lf 3457387) (lf 7969930297422576746566) (lf 3457387) (lf 3457387))) (node (node (lf 11879653543) (lf 783720899605282860) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629901) (lf 9298194953222417596492) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007219) (lf 124809335472216) (lf 2007219) (lf 2007219)) (lf 94563637493767)))) (node (node (node (node (lf 1204363) (lf 1135002772535476270) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 9371783753541599313964) (lf 12550758539) (lf 12550758539)) (node (lf 936862535504150670) (lf 1135020364117311566) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7852433461) (lf 7969660049559096819724) (lf 7852433461) (lf 7852433461))) (node (node (lf 774698310208405636) (lf 8926462036) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466515) (lf 927837188803641390) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 1144034160576036954) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 140747421237268) (lf 3178761) (lf 3178761))) (node (node (lf 1237139) (lf 810743593928343580) (lf 1237139) (lf 1237139)) (node (lf 8523341871) (lf 963869284357554228) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 1022424877082640398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457359) (lf 1153025970023153712) (lf 3457359) (lf 3457359))) (node (node (lf 6509830169) (lf 8053751836) (lf 6509830169) (lf 6509830169)) (node (lf 5973286981) (lf 1035930175722487866) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 1022418281623388198) (lf 8389501005) (lf 8389501005)) (node (lf 3187075) (lf 140753058463838) (lf 3187075) (lf 3187075)))) (node (node (node (lf 188423) (lf 927843786880041018) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 94564443127852) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 117655797940308) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023639) (lf 1153018271025725452) (lf 2023639) (lf 2023639))) (node (node (lf 3288473615) (lf 117656804851798) (lf 3288473615) (lf 3288473615)) (node (lf 1098979476296204436) (lf 8486484154289517969454) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564262040) (lf 8053981280) (lf 14564262040) (lf 14564262040)) (node (lf 3277077) (lf 1153018271965249562) (lf 3277077) (lf 3277077))) (node (node (lf 10805780631) (lf 927840484519739420) (lf 10805780631) (lf 10805780631)) (node (lf 4228325409) (lf 9371972909123995729972) (lf 4228325409) (lf 4228325409)) (node (lf 1908841) (lf 124809334915092) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 140749300285488) (lf 3277145) (lf 3277145))) (node (node (lf 125906229436579) (lf 1135026961187029020) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 1135009369001230394) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 1022424879901212728) (lf 8523735119) (lf 8523735119)) (lf 95666437472284))) (node (node (node (lf 1646727) (lf 927853682350473292) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 94565516967980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 1135033558256894036) (lf 14698602707) (lf 14698602707)) (node (lf 141304224719069) (lf 1153018271159943182) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14027071633) (lf 1135032459349426276) (lf 14027071633) (lf 14027071633)) (node (lf 12416622745) (lf 1135002771931463726) (lf 12416622745) (lf 12416622745)) (node (lf 16913244378) (lf 1135033558257041510) (lf 16913244378) (lf 16913244378)) (node (lf 3260709) (lf 7674701306558673305632) (lf 3260709) (lf 3260709))) (node (node (lf 12550627467) (lf 102261024309276) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 7896134307331279798330) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541313192) (lf 1022413882771505178) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375461) (lf 972881979425620030) (lf 3375461) (lf 3375461))) (node (node (lf 8486285992611741450374) (lf 1144040757645852700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 963882477960216652) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 1044959921273897028) (lf 958547) (lf 958547)) (lf 126452897726492))) (node (node (node (lf 9597722763) (lf 1035941173053407310) (lf 9597722763) (lf 9597722763)) (node (lf 797232803100295312) (lf 837765193840148526) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106488855) (lf 1144031961552781398) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118619886) (lf 7969714097152671875092) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 83417800140907063963435012) (lf 1144052852877934716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857197) (lf 8043699249423435006004) (lf 3959857197) (lf 3959857197)) (node (lf 53332689952801) (lf 1022424876948422668) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 1153049058693939232) (lf 3547567) (lf 3547567))) (node (node (lf 12819112091) (lf 1144026463994478620) (lf 12819112091) (lf 12819112091)) (node (lf 127007486189767) (lf 1135009369000935482) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958115) (lf 1022435873407041568) (lf 1958115) (lf 1958115)) (node (lf 3408241) (lf 1153040265150922822) (lf 3408241) (lf 3408241))) (node (node (lf 12416524453) (lf 810742496564248620) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 963883575726997582) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 140752723837016) (lf 2056419) (lf 2056419)) (lf 94566926385196))))) (node (node (node (node (node (lf 155655) (lf 837765197128482862) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 7527109346167288709164) (lf 1400875) (lf 1400875)) (node (lf 52232104534031) (lf 8043744299713359953998) (lf 52232104534031) (lf 52232104534031)) (node (lf 9224480056518695862450) (lf 17181925596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476885643) (lf 1135020364117164039) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 837765195719196718) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 9298194958719975735382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249059068) (lf 1153018271562596372) (lf 17249059068) (lf 17249059068))) (node (node (lf 83572884127876) (lf 927836086473162780) (lf 83572884127876) (lf 83572884127876)) (node (lf 434221) (lf 8486430114392524308532) (lf 434221) (lf 434221)) (node (lf 12986944728738332016672) (lf 124803965763596) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342661) (lf 8560081975002093977638) (lf 3342661) (lf 3342661))) (node (node (lf 12819062935) (lf 1026933971449659420) (lf 12819062935) (lf 12819062935)) (node (lf 7896134315035445444742) (lf 963872582892437562) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056395) (lf 1022408385884373028) (lf 2056395) (lf 2056395)) (node (lf 3359091) (lf 120960238469200) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 98964972666932) (lf 1597603) (lf 1597603)) (node (lf 3288702989) (lf 918828888426643500) (lf 3288702989) (lf 3288702989)) (node (lf 1712209) (lf 1035941172046774350) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 6493947545257412608012) (lf 8523817079) (lf 8523817079))) (node (node (lf 9961448974183116652550) (lf 981902375571374166) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825639461) (lf 95665028497454) (lf 3825639461) (lf 3825639461)) (node (lf 66526426865737) (lf 1035947769116541018) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 936831192174034966) (lf 3326217) (lf 3326217))) (node (node (lf 1677910037) (lf 963865983540641820) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 981883682330198068) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 124809334865934) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375445) (lf 990906279042613296) (lf 3375445) (lf 3375445))) (node (node (lf 11208532131) (lf 1026938369496236060) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 8486529196882861523002) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 1044959919260631078) (lf 15906676909) (lf 15906676909)) (lf 3441021))) (node (node (node (lf 1368199) (lf 1026922978548154426) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 8043744281021662281772) (lf 34637904994319) (lf 34637904994319)) (node (lf 941365585509941392) (lf 126450683084884) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496542763149099064) (lf 990910674673270796) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3288604689) (lf 1144031962157006934) (lf 3288604689) (lf 3288604689)) (node (lf 855785096216887446) (lf 95665028595758) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388194831515674) (lf 1144052852273938528) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326231) (lf 1153049058291286042) (lf 3326231) (lf 3326231))) (node (node (lf 14563877013) (lf 1026919677798285340) (lf 14563877013) (lf 14563877013)) (node (lf 3825606689) (lf 9372080995515052818484) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243913) (lf 1022407285433204758) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473755) (lf 936849883871707192) (lf 3473755) (lf 3473755))) (node (node (lf 8412526040113556504708) (lf 8053850140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107521035) (lf 927853680941187148) (lf 6107521035) (lf 6107521035)) (node (lf 16040911023) (lf 1044959920468590648) (lf 16040911023) (lf 16040911023)) (lf 98965106622492))) (node (node (node (lf 1253521) (lf 1135019265209892940) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 1035922479812231212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 139646433427540) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153060609606910172) (lf 7674728318260832927758) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1812127763) (lf 1135033558256893957) (lf 1812127763) (lf 1812127763)) (node (lf 3959775259) (lf 7896044232040197341236) (lf 3959775259) (lf 3959775259)) (node (lf 69825498701915) (lf 1144052852273938552) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 7969930276531855818784) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236557) (lf 1135009369000722460) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 927843785336537146) (lf 125907840344261) (lf 125907840344261)) (node (lf 909411) (lf 1022435873004388378) (lf 909411) (lf 909411)) (node (lf 3359079) (lf 7674737355146901635140) (lf 3359079) (lf 3359079))) (node (node (lf 3288670245) (lf 139646433427484) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 981896876469731404) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 124807858077766) (lf 811059) (lf 811059)) (lf 138547391594524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963865986695086126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 8043618180232095678508) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644899552838074382) (lf 963883578008715342) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131093) (lf 7010402336126691033100) (lf 8121131093) (lf 8121131093))) (node (node (lf 24740957921293) (lf 117656670355540) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959840787) (lf 918829987132964910) (lf 3959840787) (lf 3959840787)) (node (lf 1108004270019068102) (lf 1144031961552912470) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105598) (lf 7674737328758622568468) (lf 2105598) (lf 2105598))) (node (node (lf 1252013892092182534) (lf 94564442800156) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1024045) (lf 98962489638964) (lf 1024045) (lf 1024045)) (node (lf 1876195) (lf 1022399588314824718) (lf 1876195) (lf 1876195)) (node (lf 3260743) (lf 7674674293757002055728) (lf 3260743) (lf 3260743))) (node (node (lf 87971266216078) (lf 1135020364117164060) (lf 87971266216078) (lf 87971266216078)) (node (lf 8486466157489704943750) (lf 8412697184591615311930) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 1022425978070679588) (lf 7584194661) (lf 7584194661)) (node (lf 3252619) (lf 1153049061915164752) (lf 3252619) (lf 3252619)))) (node (node (node (lf 303109) (lf 1026919680013271092) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 8043708252224643252268) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 1135020364117442638) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800663) (lf 6493974566855176880140) (lf 8523800663) (lf 8523800663))) (node (node (lf 11745222795) (lf 1026938371710943318) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 963865984212058158) (lf 101716973625493) (lf 101716973625493)) (node (lf 103971162662587912732344344) (lf 1144034160576168026) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162383) (lf 7674566195271317061658) (lf 3162383) (lf 3162383))) (node (node (lf 2214797333) (lf 1035923578652311580) (lf 2214797333) (lf 2214797333)) (node (lf 17114325167) (lf 1035926877187604532) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 1022405086275698708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 990910677089189936) (lf 3490133) (lf 3490133))) (node (node (lf 1351717) (lf 1135024762163740700) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1035930176393625658) (lf 14027399365) (lf 14027399365)) (node (lf 7584211047) (lf 936845486160740400) (lf 7584211047) (lf 7584211047)) (lf 3383707))) (node (node (node (lf 598033) (lf 1035930177937129530) (lf 598033) (lf 598033)) (node (lf 91277957880799342247591950) (lf 9298122878036193493036) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912656949392) (lf 139646433230932) (lf 114912656949392) (lf 114912656949392)) (node (lf 1007675) (lf 1153049057351761932) (lf 1007675) (lf 1007675))) (node (node (lf 10805715087) (lf 8926396512) (lf 10805715087) (lf 10805715087)) (node (lf 1107989974287171734) (lf 9298185929530488422446) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126020867820241050) (lf 1135032458745348196) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3178785) (lf 792721501656055840) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 1135006070465789980) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 8043699252721969889338) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738601) (lf 1022435872735952918) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 1153040264211398712) (lf 3318163) (lf 3318163))) (node (node (lf 10847144904496058220550) (lf 125351842578460) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 112156629172300) (lf 13758980235) (lf 13758980235)) (node (lf 62129454063665) (lf 140752723623998) (lf 62129454063665) (lf 62129454063665)) (lf 8926167068))) (node (node (node (lf 1646745) (lf 113255335444487) (lf 1646745) (lf 1646745)) (node (lf 3288719401) (lf 1135001672419835948) (lf 3288719401) (lf 3288719401)) (node (lf 12544308436063486623764) (lf 981902374564741206) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544902529118) (lf 972855591146553358) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 138547391594608) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078618) (lf 8486340042399976734772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909938767) (lf 1022401787203895308) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309873) (lf 990910676015448096) (lf 3309873) (lf 3309873))) (node (node (lf 1946378253) (lf 963882476215304220) (lf 1946378253) (lf 1946378253)) (node (lf 1026932878448541828) (lf 963872580610719802) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811051) (lf 1022407286104293408) (lf 811051) (lf 811051)) (node (lf 3309929) (lf 8560262135479863541828) (lf 3309929) (lf 3309929))) (node (node (lf 7046832169) (lf 783720898799976492) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301325) (lf 1135019264605683788) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056437) (lf 124808529166416) (lf 2056437) (lf 2056437)) (lf 810742499852582956)))) (node (node (node (node (lf 1597573) (lf 1035923580733145134) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 837764096207568940) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 9298140911126400680014) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 5903624713299868942348) (lf 8389566517) (lf 8389566517))) (node (node (lf 81000834017446539126980612) (lf 126450682986503) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 7896134300734210031662) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 1026940568519573594) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3416479) (lf 972858889681436692) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879251) (lf 94566053412892) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 1144013269855010868) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1022408384407977998) (lf 1876069) (lf 1876069)) (node (lf 3440973) (lf 7969849220534656024624) (lf 3440973) (lf 3440973))) (node (node (lf 104463940632718) (lf 6443139100) (lf 104463940632718) (lf 104463940632718)) (node (lf 5973286983) (lf 9298140900131284402234) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 1022435873675477028) (lf 8389501029) (lf 8389501029)) (node (lf 3449251) (lf 1153049062452035672) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1351813) (lf 1144013270325116980) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907596) (lf 9371873825534146887724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192721) (lf 117654187327572) (lf 62128917192721) (lf 62128917192721)) (node (lf 2089207) (lf 1153009474932572172) (lf 2089207) (lf 2089207))) (node (node (lf 1187857) (lf 117656670568534) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 9298122879135705120814) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564376728) (lf 126451354222688) (lf 14564376728) (lf 14564376728)) (node (lf 3326223) (lf 1153009475872096282) (lf 3326223) (lf 3326223))) (node (node (lf 5972959257) (lf 1144009971319816220) (lf 5972959257) (lf 5972959257)) (node (lf 516145) (lf 8486529193584326639668) (lf 516145) (lf 516145)) (node (lf 9076870068535266394278) (lf 1022425976996937748) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 120958090985520) (lf 3490135) (lf 3490135))) (node (node (lf 88255274378863047984037892) (lf 1035947767908483100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 102262635364410) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 140749300326448) (lf 8523735143) (lf 8523735143)) (lf 3506559))) (node (node (node (lf 1187975) (lf 1135009369605242938) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 981879284283686956) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 1135032458745249876) (lf 5704933395) (lf 5704933395)) (node (lf 2056379) (lf 1153012773601722382) (lf 2056379) (lf 2056379))) (node (node (lf 11879456909) (lf 1035953267681312868) (lf 11879456909) (lf 11879456909)) (node (lf 8120639513) (lf 9371981913024715604014) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766861) (lf 9372081021903331885156) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178789) (lf 990893083829141536) (lf 3178789) (lf 3178789))) (node (node (lf 10404368996933625331722) (lf 102260219002908) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1613893) (lf 9298077849736501100602) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 1022405086678351898) (lf 128108541542568) (lf 128108541542568)) (node (lf 3473761) (lf 7969930293024530235454) (lf 3473761) (lf 3473761))) (node (node (lf 11745419427) (lf 126451354222620) (lf 11745419427) (lf 11745419427)) (node (lf 14698504387) (lf 1135019264605585484) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488242360368) (lf 1022435875822960708) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 8926265372))) (node (node (node (lf 1006739467) (lf 113258623926350) (lf 1006739467) (lf 1006739467)) (node (lf 91882494582086001678942224) (lf 810743596881182766) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 117655261151318) (lf 1761367) (lf 1761367)) (node (lf 115457101795695841518534718) (lf 1153006176934510612) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7748434236364146507923) (lf 138547391594616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483373) (lf 9371783757939645825076) (lf 483373) (lf 483373)) (node (lf 12913153249393756520526) (lf 1022413881831981068) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3522875) (lf 120957017243680) (lf 3522875) (lf 3522875))) (node (node (lf 1946329101) (lf 1035940071326973980) (lf 1946329101) (lf 1946329101)) (node (lf 98531217785703672605851654) (lf 1035930175722389562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 1022424878290599968) (lf 1941731) (lf 1941731)) (node (lf 3506539) (lf 936857580453101638) (lf 3506539) (lf 3506539))) (node (node (lf 12416524455) (lf 783720901215895596) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132676) (lf 1135019264605814860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 124809066037336) (lf 2023651) (lf 2023651)) (lf 981879285692973100)))) (node (node (node (node (lf 1335435) (lf 1135002771930857479) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 7600977387255553949740) (lf 1417261) (lf 1417261)) (node (lf 8781587041621250719886) (lf 1144027563506270286) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980549861) (lf 990873291277369356) (lf 16980549861) (lf 16980549861))) (node (node (lf 918813498284261508) (lf 138547391594580) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 9298086850338686091310) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 8486529214475047567450) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 1153049057888632852) (lf 3211529) (lf 3211529))) (node (node (lf 14429642899) (lf 837765192095219740) (lf 14429642899) (lf 14429642899)) (node (lf 69823216705583) (lf 9298122882434240004148) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 1022425976594284558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178833) (lf 990899681972748336) (lf 3178833) (lf 3178833))) (node (node (lf 6509830161) (lf 138546787287068) (lf 6509830161) (lf 6509830161)) (node (lf 7047028805) (lf 102262098362426) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 1022424878693253158) (lf 8389500973) (lf 8389500973)) (lf 3219847))) (node (node (node (lf 319495) (lf 102263507550266) (lf 319495) (lf 319495)) (node (lf 34637904994347) (lf 94565516869676) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553901350691461164236816) (lf 1135024762163740756) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 66527500640313) (lf 7674701295563557027852) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5435957263) (lf 1135024762768031830) (lf 5435957263) (lf 5435957263)) (node (lf 12819308711) (lf 981880383795314734) (lf 12819308711) (lf 12819308711)) (node (lf 1794139) (lf 138546787516512) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 936833391197290522) (lf 3162391) (lf 3162391))) (node (node (lf 12416393367) (lf 98961684070428) (lf 12416393367) (lf 12416393367)) (node (lf 4228259873) (lf 1035926877858742324) (lf 4228259873) (lf 4228259873)) (node (lf 62129454243941) (lf 124804502634516) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342681) (lf 1153049059767681072) (lf 3342681) (lf 3342681))) (node (node (lf 125906229502117) (lf 1144034160575987740) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 1144016568390189114) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 1022425979412856888) (lf 8523735087) (lf 8523735087)) (lf 95666571690012))) (node (node (node (lf 1187973) (lf 963882479369502796) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 94566053838892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 8053981268) (lf 14430134467) (lf 14430134467)) (node (lf 141304224653533) (lf 7231979438893234110478) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14027202705) (lf 1144039658604183652) (lf 14027202705) (lf 14027202705)) (node (lf 101716906541208) (lf 9372080992216517935150) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553297944780) (lf 1144040757646000230) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162407) (lf 7969849211738563002400) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 1026922976333217820) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 8043708259921224646714) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108407095464) (lf 1022418280818081818) (lf 128108407095464) (lf 128108407095464)) (node (lf 3391845) (lf 120959030509630) (lf 3391845) (lf 3391845))) (node (node (lf 1384489) (lf 8053981212) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 963882478497087564) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974947) (lf 140752723673156) (lf 974947) (lf 974947)) (lf 8926396444))) (node (node (node (lf 10403029131) (lf 113258624057422) (lf 10403029131) (lf 10403029131)) (node (lf 97318457409704) (lf 7896044228741662457902) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232641372183) (lf 1026938370838528086) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099734106302) (lf 720657310548230164) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 83418980732527781374738436) (lf 783720896249823260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857181) (lf 918833286473154612) (lf 3959857181) (lf 3959857181)) (node (lf 53332287299617) (lf 1022425976460066828) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178821) (lf 8560081973902582349860) (lf 3178821) (lf 3178821))) (node (node (lf 10805764239) (lf 113255335444508) (lf 10805764239) (lf 10805764239)) (node (lf 118211393151171) (lf 8043744288718243676218) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 124809335013408) (lf 1958091) (lf 1958091)) (node (lf 3441009) (lf 140750776680518) (lf 3441009) (lf 3441009))) (node (node (lf 15637749925) (lf 7896017206044386557996) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784583) (lf 113256140800078) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056403) (lf 15235514462) (lf 2056403) (lf 2056403)) (lf 94566926450732))))) (node (node (node (node (node (lf 155659) (lf 918829990421299246) (lf 155659) (lf 155659)) (node (lf 3154485291) (lf 7600896322462261133356) (lf 3154485291) (lf 3154485291)) (node (lf 52232104501263) (lf 963883576398102606) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 127558583386206) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 1135020364855738446) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 837765196256067630) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 9371981935014948159574) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249059068) (lf 7674701299961603538964) (lf 17249059068) (lf 17249059068))) (node (node (lf 98966046916740) (lf 94563637493788) (lf 98966046916740) (lf 98966046916740)) (node (lf 434205) (lf 927840486801653812) (lf 434205) (lf 434205)) (node (lf 1585320401054597152) (lf 1044959917515800588) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162439) (lf 1153018272770555942) (lf 3162439) (lf 3162439))) (node (node (lf 12819062927) (lf 1035941170838618140) (lf 12819062927) (lf 12819062927)) (node (lf 8486430125394151096454) (lf 9298122885732774887482) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 1022413883442593828) (lf 1663147) (lf 1663147)) (node (lf 3391859) (lf 140752254009424) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 963869285229969460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 918828889500385324) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412365) (lf 9298194954321929224270) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147495) (lf 7674539165976971395084) (lf 8121147495) (lf 8121147495))) (node (node (lf 9961593089371192508422) (lf 117654187327493) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3825639445) (lf 95665565368366) (lf 3825639445) (lf 3825639445)) (node (lf 66526426865689) (lf 9298194960918998990938) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 972859989193064470) (lf 3195149) (lf 3195149))) (node (node (lf 2214797335) (lf 981880382318559260) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866543) (lf 9298140896832749518900) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 1044959917650018318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391829) (lf 936845485825196080) (lf 3391829) (lf 3391829))) (node (node (lf 11476967587) (lf 1035945568885194780) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 1026922977138868282) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 1022418282294476848) (lf 16980484301) (lf 16980484301)) (lf 3473789))) (node (node (node (lf 1630343) (lf 1035930175722176517) (lf 1630343) (lf 1630343)) (node (lf 34637770743823) (lf 963864884700430380) (lf 34637770743823) (lf 34637770743823)) (node (lf 941365585509941392) (lf 7516979284) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1024123) (lf 972854491634925580) (lf 1024123) (lf 1024123))) (node (node (lf 5436088337) (lf 119855693693018) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287270054) (lf 1135002771931267118) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825607806998102042) (lf 1035953266674679908) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162395) (lf 7674638256163890004000) (lf 3162395) (lf 3162395))) (node (node (lf 12416458905) (lf 1035926877187244060) (lf 12416458905) (lf 12416458905)) (node (lf 1441185969377509408) (lf 7600977394952135344186) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66528037642341) (lf 1022424877619511318) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490139) (lf 1153035866164822072) (lf 3490139) (lf 3490139))) (node (node (lf 1368103) (lf 138546787385372) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 927853681478058060) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 1022424880303865918) (lf 17114718415) (lf 17114718415)) (lf 102258473926661))) (node (node (node (lf 1384593) (lf 1135019265344110668) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 94566053969964) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 1144052852273938516) (lf 48933972369477) (lf 48933972369477)) (node (lf 1139548161054703836) (lf 882783598598979598) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10134659219) (lf 1135033558256893959) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124557991190806554) (lf 8043618184630142189620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690001999) (lf 1022395190134030348) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359023) (lf 990906277968871456) (lf 3359023) (lf 3359023))) (node (node (lf 2214830107) (lf 1144016568389681180) (lf 2214830107) (lf 2214830107)) (node (lf 918844288368394372) (lf 927843785873408058) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909387) (lf 124809334964250) (lf 909387) (lf 909387)) (node (lf 3408231) (lf 891820484667686980) (lf 3408231) (lf 3408231))) (node (node (lf 3825541157) (lf 1144052852273938460) (lf 3825541157) (lf 3825541157)) (node (lf 121509793849485) (lf 1026932871938179148) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 1044959921408114758) (lf 679987) (lf 679987)) (lf 138547525812252)))) (node (node (node (node (lf 1138821) (lf 963865986829303854) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 837764095133827116) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300559) (lf 9371909873022863589454) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121131061) (lf 7305550241306580729868) (lf 8121131061) (lf 8121131061))) (node (node (lf 42334217805837) (lf 117653516222471) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482931) (lf 7896125293534955274286) (lf 1482931) (lf 1482931)) (node (lf 972895731106496662) (lf 1135024762164019286) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105596) (lf 990906277163565076) (lf 2105596) (lf 2105596))) (node (node (lf 10256777027746147745798) (lf 1026915279751708700) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1024029) (lf 98963563380788) (lf 1024029) (lf 1024029)) (node (lf 1892579) (lf 1022401787338113038) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 8560118009296671146032) (lf 3342663) (lf 3342663))) (node (node (lf 104464343318678) (lf 1144027563506122780) (lf 104464343318678) (lf 104464343318678)) (node (lf 1646665) (lf 8486484160886587736122) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 936838889090973732) (lf 8389533805) (lf 8389533805)) (node (lf 3375481) (lf 120960775340120) (lf 3375481) (lf 3375481)))) (node (node (node (lf 565253) (lf 98964972896308) (lf 565253) (lf 565253)) (node (lf 792728653582860428) (lf 927836087681400876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 1144027563506401358) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 7674566187574735667212) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892706443) (lf 1026938371845161046) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025301) (lf 8412679163596036030510) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048137830297584074776) (lf 1135026961187274842) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211535) (lf 7969714100451206758426) (lf 3211535) (lf 3211535))) (node (node (lf 3825410069) (lf 95665028186140) (lf 3825410069) (lf 3825410069)) (node (lf 2089151) (lf 98963563479092) (lf 2089151) (lf 2089151)) (node (lf 108203214782563847118798886) (lf 1022407285298987028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 972874282844225584) (lf 3359063) (lf 3359063))) (node (node (lf 55528357437477) (lf 1144031961552699420) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270277) (lf 1035930176930496570) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 1022431476434206768) (lf 8523751535) (lf 8523751535)) (lf 3408255))) (node (node (node (lf 335897) (lf 102263507779642) (lf 335897) (lf 335897)) (node (lf 91277957943850287122169870) (lf 9371909854331165917228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 1035953265466703956) (lf 1728595) (lf 1728595)) (node (lf 2072827) (lf 675618015739559950) (lf 2072827) (lf 2072827))) (node (node (lf 11879456911) (lf 9060614240) (lf 11879456911) (lf 11879456911)) (node (lf 1107989973884518550) (lf 1035923579323858990) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126020867820175514) (lf 1144039658134306916) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3211553) (lf 1153018272367902752) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 1144013269854748700) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 918836585008037946) (lf 13624729795) (lf 13624729795)) (node (lf 108807456308923179341512744) (lf 124809334931478) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375457) (lf 140752253812792) (lf 3375457) (lf 3375457))) (node (node (lf 11342766243) (lf 125352379449372) (lf 11342766243) (lf 11342766243)) (node (lf 13893198019) (lf 1026932871938080844) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510992464) (lf 140754334236734) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9060384796))) (node (node (node (lf 1646761) (lf 963883578881130574) (lf 1646761) (lf 1646761)) (node (lf 3288719377) (lf 1144008871808794668) (lf 3288719377) (lf 3288719377)) (node (lf 102762974708232082422267924) (lf 9298140915524447191126) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14093884496544902529086) (lf 140747018584078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 138547525812336) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 837768494254080052) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451415) (lf 1022405085738827788) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277113) (lf 972865486751203360) (lf 3277113) (lf 3277113))) (node (node (lf 18143888187405) (lf 981896874993221660) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 981886979388637242) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 1022408385615937568) (lf 614443) (lf 614443)) (node (lf 3359083) (lf 120959433162820) (lf 3359083) (lf 3359083))) (node (node (lf 7046897705) (lf 7895990184446622285868) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323533) (lf 1144026463994642508) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1044959922079203408) (lf 2007267) (lf 2007267)) (lf 837764097616855084)))) (node (node (node (node (lf 1138823) (lf 95666438012974) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 837764096744439852) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 9371927887421373104206) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852564565) (lf 6493920523659648335884) (lf 7852564565) (lf 7852564565))) (node (node (lf 81000834017453136398098436) (lf 8926396500) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1532083) (lf 8043708253324154880046) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 119854284406874) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 1153040261795479572) (lf 3514795) (lf 3514795))) (node (node (lf 14429659287) (lf 1135001672419213340) (lf 14429659287) (lf 14429659287)) (node (lf 4228341807) (lf 8043744285419708792884) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 1022413881966198798) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457357) (lf 855780692532379696) (lf 3457357) (lf 3457357))) (node (node (lf 1318945) (lf 125351037141020) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 9371927876426256826426) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 124809335046180) (lf 7315693645) (lf 7315693645)) (node (lf 3473785) (lf 17181671518) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1613957) (lf 918836587491065914) (lf 1613957) (lf 1613957)) (node (lf 1062944631225090188) (lf 963864884029325356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 1035945568885194836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 990888684440387596) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 117656804786262) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 9371909855430677545006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 126451891093600) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178773) (lf 7010555466210603302938) (lf 3178773) (lf 3178773))) (node (node (lf 5973155865) (lf 837768490630152220) (lf 5973155865) (lf 5973155865)) (node (lf 516129) (lf 1026919678603984948) (lf 516129) (lf 516129)) (node (lf 9076843046387410583718) (lf 1022431474555158548) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178841) (lf 140752253747248) (lf 3178841) (lf 3178841))) (node (node (lf 88255274414891845003001860) (lf 119854284357660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638143177) (lf 1135009369001164858) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 140752723509296) (lf 7449927759) (lf 7449927759)) (lf 3539327))) (node (node (node (lf 1253511) (lf 1144016568860000314) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 9371927868729675431980) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 126451354222676) (lf 6107619411) (lf 6107619411)) (node (lf 2072701) (lf 7674638246268285353998) (lf 2072701) (lf 2072701))) (node (node (lf 14026940557) (lf 125353251962980) (lf 14026940557) (lf 14026940557)) (node (lf 11511308765289616048152) (lf 1135002771931398190) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553297944780) (lf 1135033558256975974) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195173) (lf 828750298675085344) (lf 3195173) (lf 3195173))) (node (node (lf 12550627475) (lf 963872580610506780) (lf 12550627475) (lf 12550627475)) (node (lf 55531042021443) (lf 9371864826031473524794) (lf 55531042021443) (lf 55531042021443)) (node (lf 1049465172316979368) (lf 1022407285701640218) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490145) (lf 936853182406590526) (lf 3490145) (lf 3490145))) (node (node (lf 15503515811) (lf 126451891093532) (lf 15503515811) (lf 15503515811)) (node (lf 14698504331) (lf 1144026463994544204) (lf 14698504331) (lf 14698504331)) (node (lf 13577312604388730732592) (lf 124809335308356) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 9060483100))) (node (node (node (lf 1812045835) (lf 1026933973664432206) (lf 1812045835) (lf 1812045835)) (node (lf 97318524526761) (lf 7527109347266800336942) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775721031) (lf 117655798022230) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358953151) (lf 6493974571253223391252) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1220629) (lf 139646903238776) (lf 1220629) (lf 1220629)) (node (lf 483357) (lf 7600977391653600460852) (lf 483357) (lf 483357)) (node (lf 53332690018385) (lf 1022418279878557708) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 140752253616160) (lf 3350935) (lf 3350935))) (node (node (lf 10805797015) (lf 112157702848540) (lf 10805797015) (lf 10805797015)) (node (lf 98531217821732469624815622) (lf 102262098264122) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 1022425977802244128) (lf 1941707) (lf 1941707)) (node (lf 3285391) (lf 1153035867104346182) (lf 3285391) (lf 3285391))) (node (node (lf 15637749927) (lf 9371729710346070769708) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 1144026463994773580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 1044959922616074328) (lf 2023635) (lf 2023635)) (lf 94566926254124)))) (node (node (node (node (lf 1597579) (lf 837768495663366196) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 918828887621337132) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071971074416656526) (lf 1026933972792016974) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980549813) (lf 666609716973174796) (lf 16980549813) (lf 16980549813))) (node (node (lf 918828891447050372) (lf 138547525812308) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824083) (lf 9371873826633658515502) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 1026940569324912730) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 720658410059857942) (lf 3227913) (lf 3227913))) (node (node (lf 14429642899) (lf 918829986595848220) (lf 14429642899) (lf 14429642899)) (node (lf 12819325103) (lf 9371909858729212428340) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229124) (lf 936826794463068174) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244369) (lf 1153029268558086192) (lf 3244369) (lf 3244369))) (node (node (lf 10625756950164750401552) (lf 139646433132572) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973352521) (lf 102262635233338) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 1022425978204897318) (lf 7315497005) (lf 7315497005)) (lf 3375485))) (node (node (node (lf 581639) (lf 102263641767994) (lf 581639) (lf 581639)) (node (lf 26941189349391) (lf 94566053740588) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858317001) (lf 1144031961552699476) (lf 114912858317001) (lf 114912858317001)) (node (lf 13872496543863466164312) (lf 855760901323079692) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731789) (lf 1135024762163740679) (lf 2214731789) (lf 2214731789)) (node (lf 12819308695) (lf 981880384332185646) (lf 12819308695) (lf 12819308695)) (node (lf 12765696389844703002698) (lf 139646433362016) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211543) (lf 1153035864151556122) (lf 3211543) (lf 3211543))) (node (node (lf 14563877015) (lf 963869282075574300) (lf 14563877015) (lf 14563877015)) (node (lf 466993) (lf 1035926878395613236) (lf 466993) (lf 466993)) (node (lf 66527500755045) (lf 1044959918052671508) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 1153025970560024632) (lf 3359067) (lf 3359067))) (node (node (lf 6641602578041397330052) (lf 125351037239324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 9372080998813587701818) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 1022431476971077688) (lf 7449731119) (lf 7449731119)) (lf 98959536390149))) (node (node (node (lf 1253509) (lf 981896877879017548) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 1135001672419639340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 138546787516500) (lf 14430134419) (lf 14430134419)) (node (lf 9445872513900345131228) (lf 7674701296663068655630) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1204243) (lf 126452763590758) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 7527109350565335220276) (lf 1531963) (lf 1531963)) (node (lf 16913244364) (lf 9372081023002843512934) (lf 16913244364) (lf 16913244364)) (node (lf 3211559) (lf 855771896439357472) (lf 3211559) (lf 3211559))) (node (node (lf 14698373275) (lf 1035930175722176540) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 927843784262795322) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909421) (lf 1022424877887946778) (lf 909421) (lf 909421)) (node (lf 3424613) (lf 140752253861950) (lf 3424613) (lf 3424613))) (node (node (lf 2751782949) (lf 138546787516444) (lf 2751782949) (lf 2751782949)) (node (lf 100344827885064449117683724) (lf 9298122895628379537484) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974931) (lf 1022431477910601798) (lf 974931) (lf 974931)) (lf 9060614172))) (node (node (node (lf 11476770955) (lf 113258758275150) (lf 11476770955) (lf 11476770955)) (node (lf 97318457409680) (lf 8043618181331607306286) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215151174) (lf 9298185951520720978006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153061709118619838) (lf 1153009475469443092) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 83418980840614172431630340) (lf 810742494416699420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389091381) (lf 918833287546896436) (lf 8389091381) (lf 8389091381)) (node (lf 1585320401457315920) (lf 1022431474018287628) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195205) (lf 1153018272636338212) (lf 3195205) (lf 3195205))) (node (node (lf 12819112087) (lf 963883575726948380) (lf 12819112087) (lf 12819112087)) (node (lf 127007486173379) (lf 963872581281824826) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 124805307940896) (lf 1958059) (lf 1958059)) (node (lf 3457393) (lf 990910679236673616) (lf 3457393) (lf 3457393))) (node (node (lf 12416589993) (lf 8043591158634331406380) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 113257214541902) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859795) (lf 127558584336488) (lf 1859795) (lf 1859795)) (lf 1135001673023848492))))))
set_option maxRecDepth 524288 in
private def p27709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30760298c1d012d42f610a831f04c942ee02e806104f542e6103824a8e7f1cfc3d6874f09fd42de80583dca16b0a5c16347618f021d82859c5b50a591a7e3c6869f00a5426684c8052a1571d7c3ca87a484a7094c0ed50a58e6e1af63cd86bc98f7051c85247878f461e1c2f44c7188f621c2634c19f21561b0235cc79d0d713076854869c982f03840874c0f982e138427184e5181d305e60b8c1d09da31ea60bc4ef09e2301a608cc1109e631a2602cc7109ce305a353c4e909d63012076c0ed0d4d42c60218045059d1e263ca87890bd11ce63c68738a15f1b34356c79b0d5942b60cf873921571e3436850a98f3a1a9a853c1210595429606c8070a147010c02282caa1430c0417f87eca13f036c038509d86aa11aa84dc053036a1b5c34e50998d3e1e3438f50978082099236cc78d0db142560688070a127052c0385091825204dc240508f9f56184c2b08658a0b719442e4905aa11b194431885c10cf9422e2818fd79fae1cfa339c64b09ca19ca399c7950e65422637d86f48ed71e043b54673863219ca12ec5d104ce0972843c45709c212fa842c0dd089a420e0378282a03f164c80f50818e261e8c3a8507f8c5616d433647ab86e214b22edc5db0f5541f629e85d09f43167c0478fa0a0f7155483cc1ff05b9413e047835907c51b1e3cd86c68d431a8402947738b5e19b22b8c7730ae11e8632a8603053a0a7c82784d28d2b1a543d050778852174a83ac2972031410610a9040a0e7053425a50258c960efc2cd9024a0e302c420f503b8f5a1cfa3d5c64b098613042b3903a8eaf1924339474187063e7a34cc5bb0ce5176e32387ab0f5e1a6434a879f0e82176a34bc6970ead3ef632a8fbc8bb7130c26085610bb61962837c21b02b641b61909036a0d7066428145e38936120225ac655052e0c8417644b18636178a13fc4b100da12d213ec27f00ce09f2834c65506463e72833c65506461a0a832c65502be3ed2831c63b02420b3a24ac121091f12542fb848ea0c30f4c1e78026a0bf192432c90030cdf192431585b50cdd14c62858530a0bb143c2e183830c6e14e2813c3c7204d416e193867ca0b30cb433e50578a1e144c0ed476f8d321dbc2b847478d2e1d1a820c297029a195482050558b36176627886490bb219643cf86990e7e1eac7e445d989e20f042dd86490bb2176c3368449097d414e3d18740a0a30f5c827c3d5004d413610785638caa0a5c2b1504b879a0f24013444988921d02824c08706a603cc01350478b5208c2822c2530501410e13985d0a0830c94178503f8a7a14ba81ec7690f6140ee2ef866ca07314442898026a06f195414b82f0a06b18b4279866ca0671e9c38bc7810e2d40c62e8902f8f421e8c3bd502d9f521de2815c59320261744814c6e70f5a1de2813c5ab1fe140963d786950e821eac34c879f0cb2176c25f50238b5e4086324866ea03f09cc2e9501d816208541928260a0371094051841ca03318ec09082c8a007400c3d550178c06125a3b4c7950ed14056104824aa027081c135824a8ee31dc42b85011884a174a807c5710e8a1e043b9456386420baa11fc5630ade174c11f840aa01b116c31d8121092d19b6324866ca0171cfc3d68710a013052c16e5007841209c412550058e7e400e3d6879e8dd71e0437550018dd61e043d946a18eee1a827ffc34b070d0aee01a81f1034a070a158c2b10be60aea7fec0d9034103b63ce86ce81d703b407586049ff70a441754ff9851e0b227cfc6391f3d3fde019814300e13fd60d281c0869f011c1a783c707093fce0f981f104613fc632a820f0b113fbe2e183c70b113fb602281f500e1040e07481029fd7082c2d583cb0b113fa602383ab00e13bee77d85cd1dd53f9e04d809d0b5608c204dc03101351b5e3ce86d680030024001800100a60dcc34d87078f361c1a7f2c64f0b4218743304fe3876a01c27f0c0e7020d3f063298fc09fbf019425947758e3215c434b87749f4b114424d847e959f27547d28ace9fbb172c2114fa586423e927edc15902ba009a7eccfa309fd3f5e3d6874e88931a543d74443888601a42244fa7824206527d0c427077a0f82651cfa109a52b3e4ea8acf19463e9c7d24fd586fa009a7e9c4270a053e9e0af8fd2959f2754567814d029e3e9c5d64fd38caa0c2c14b8a65041e0bc27d3c655052e0c2c532820f05dd2b3e4ea8acf1f4b0bdc5d64acf99b20a5c27286491f4a2b3c3d786950e823e9a7e8c12109213f3e14882b89f9b126c27f451f8a1a147a7e5c653079613427e4c6490b760f0433685df097d3f1e32785a70796199c2f884d09f473ea43a74acf8c923e8c5674fc586c6009a7e1c65308b63f061e884ca9f6f194c7db4fbf8caa0a5c1754fbd852e08541754acf863e2b3a7ddc42709fd3ee61d8855a9f67192439f87410d321a543cf87af0cb2157c336471d8d5a1e6c38e45e38c9219c43d786950e820efc2cf8fb30bc612fa7d2c6551f4a0baa7dbc3d11f6b116c2694fb38c9216f4103866f1f6315c43d787718f461dc27d7c49f0c523eb630782d30c853eae3258453097d3ea63d687aa9f4b1954176814d0c963e947d3c4c108a6315a7d2c215159e15fc32a87410d2a1ebc7d18f9d19b13e8e2de831b0ce53e862308463004d3e7e28785c503b214e27cec6350d051556032806b0505154e2a9806f0aa9) (ReplayFast.packedGroup 6 0x114c260451d86b214728c3c1bd0571461614890db1ff5460e0fc8280a1ff188487f51818cb2400c338517fa1b60bba8a1c5c3228545f6310851ea2f715ac25f517980f6009a8bbc49d090145d60de85209f9316fc7e45037843640da8b9c53b0a6945c634f86b0a2df01bc03584ba8bc711442f1516d8c1243b28b5c587046945a622b84531871459e06983f6a2cb15fc175516380d20da28b0c0650899447e228911ea2bf06f42d28526a2bb019425d45618ac219628adc5cb0b11456624c82d10c85455e228846aa2ab18b424d86711f4614028a9c20f05d542661d081ef0873426421c51518e8e1ed4338514f8c4a182489e514d8f5e1a5432c514b8b2a184432c5149841e3fea8a3c07f013545162299134a2870e0c20c5141a272140289fc6310b8219ea89ecfb3097e15842b38659200619b289dc61b0f1144d630987ad1f6612fc3d791348e171c2c38f51398ea21d3c34a8fa90cb2157c33651379f5212fc89ac5670cd944ce29d836f0a6544c63a384c0a25f14ec37fc4990c7d153e34e86ff0a9d44b639687a8a2570d2c1c2472b8b2e126c30b845106b211ac1ee87170e5544a63058457093a4402893c5390a6607dc2ae512588d23a6a891d053097d448630990ec8def0d6c37b8052a23f127423f511d8f3618fc88dc7590f1d0d962d183650a3d44663c387aea1ef168487b510186b2440288bc6950f2144560a584baa227080c2ab51118c1614fc320510f8e9a1d0a886c69d0dc60722885c457093a3eac884c47f0e661d0a883c1e30d3d441610a82eaa20714fc843c597210d44068628c16a1ff06f415950fd8f5e414c60b4ca399463e6a3d6d0530d2a1eb287dc3590936114430b846aa1f3043c35e8692a1ef187428f50f5877e1db2879cfd70a0143c628c90ef88d61d8e3968762a1db166c32c50eb8b4e135432f50e38c12166c87190050cb143a62d38660a1cf127c7c950e5894613fa871c45721c30efc25f50d7878212fa862c46b0e521d0a859c60d094618fa847c45b0995421e1ac8518a0b30824173502b8402156a809c5c70cf53f9e399847e9f93081c2b8441b8afa106a651cf510c7a3e4a63dc34b0711307624e863e982f0efc7d547b78052307211fc5bf047d1eb6323908e8f5709ac81547a38ca6328a3cec0311fcd1e6e31787aa8f2b13c47e447938a16435a3c6c63b1fa11e2e32890588f0b00ec60b47818a1642ca129c04504a51dfe0ff8c7a8eef1924862476d8c96421a3b2c5b320251466284851881f700ac07d452d8a1614b20dac02d036906de01681b6836700b40d9435d805e0d721adc02f06b50d7e017835e812b00a404a409180520242049c0290125025e0148096821f00ec08741138076044a088c03b0221043601d810c81ff00ac07f40a580720292053c039014d02a601c80a8839700f40e541cd807a07320e4c03d039103f601580fc86eb00fc1ba4377807e0dda1b9c03f06e519c632486708a5f142c29747138f461c4a393c7a30e4d1d763d1875c8d471eb435147598f5a1d92397c7ad0e5d00363bb800c8e031ddc38046e18eee1b8236dc7770db51aae3bb86aa8d671ddc35947218eee1c82386c7770e191b063c686c08e171e3438547358eb21cd2396c7590e591c663ac87188ae31e042b8475f8f021dfa3a6c7950f251ca63ca87288e0b1e543af46f78dee1c1239ec6f70e791c8e37b87228e1f1bdc38746ff8e9a1db2376c74d0dd91b8e3a686e28d231e7434846dd8f3a1bfa352c79b0db917a63c585e88d471e142f440538d4a014a34ec6a300a51a6e34e80528d271a6c029400d8d260032348c69100191bee1ac85970c2e0f8c0458237035a147237ac6f50df61edc33a503f8b5a142c81f46998c921a62173c64d05cd196632386588ceb192433a44c38c96130a263c64b098d12fe32584be8983192c26044c58c96131228dc5090a351476284851c9fff011c7ff5047841e411a80ec5cb203940d62dd90349f6b194c7da4ffb8caa3fea7fac1f11fe9040e019810283b701140ed4389808e0e221c6c04707190e1e0238386870b011c1c2438b808e0e2a33fc6510cfd19f6328867c8d031944340467b8ca219ea341c6510d053e763288f9c838300d40e044cf8ca6133a266c65309990bc632a82f089a7194c26944cb8ca6132a268c65309a13f1e26a8fc68cc7193c331409f8062027a04ec031013906ae28981aa820f00cc083410580660412059c041016514e628785389fc300cc7f040a180620282084c0330211148628685208a4b143429245378a1e14da29ac50f0a6914ce2878532837f00d40df41c3806a070a0e2c03503890da601b836886cf00dc1b3436d806e0db21b5c03706d50bae32a82ea85db195417642ef8caa0bba291c50d0a45149e28685268ccf193c33346658c9e1992330c64f0cc1197e327865ea0af011482b50df95b609c467050dd871214441a88604a1b7160c10d82190c0a436622e845f004d435e2da852ea1a70a5c19090629e13011c2474e619cc2090c78450d1a1a6434286ac5bd0b6a2b4a869c4eb09ca3052868cc1b09e23262044c3d3015e0222867c149034143361e3841ea1973ea43ad46e58f021b92864c3c11f55431e73f8e3502d23ad2862c45709de130238dc7810e35430e18d831910094306277866ca17309a485c46e78f5a1b9a85fc1df1b49)) (q (ReplayFast.packedGroup 6 0x1f481c52e580ce0682971c3c109854b8606e844aa5bf187433352dd8b5e189481051758c4245d296dc4ef09ca2dfa96ccb7d09d22e2a96bc5730af2098296ac5a50a3d4b4e1a5836aa5a304fc24383a9096d4b3e244848b0c094b3606a809aa3f7115c8fd52cb852e18e416452c9853a086417552c78a4e07f428f52c58b460d8c29352c38b5608da081c1450205497e305925ea2cf036c8b35253894618949298500a583010c0208194a57f057c3d092baa57b1e8c17752bb82be1e8c17847a18c061e823d1c5870432086c3d152b981b2433a833c63320cd442e885892ea56f04fc25d52b58d661b2a953c78f0c8544f631684572279459626387470f6a40d2892c33b0c851e6e285879aa217449449a83232216459449385f70c06449449a86830afe057c1785165a2ca4a9c89289350b8e24842718928a563083c1918ffaa54f4a9c49852ada0a6435a802c659200a435a955c73f21ad4a9e494910b089e449449a892322ca171c490842d21ae4a8e7eb90e4a2cb442c2fb92aca217449449a92ab256224c48b28925254e249c8928935256a4a8c31484ed06e2442c49152b5a24a18d449a52b1a24a24d431a92b0a567196488b863ea563449449a92a7124e0f049515165a24a24d4319829706464594341454583d21512957d2890b9d4ab6892906712694aae496929b8c624a6a88ec5b10a16150c88e52a98b8e3e72953c29702be134c2c382eea54b1e9c3af85cea5472484950c5c720cd1e8626983d70f4144968928928a53f1184231815f05e2086410d8026a53b0e0c31b848ca18318b4860526ba0ca057c2c382f0a4af151c31f5125a24a18944985125926216bc892866d0f5e1a5492b89330f621d34334868d1fca24ac2a38625125249cc935512589d24494492529b86461a9294cc42d07821022892c4e509d6249c490845b24c13fbe2878fee9ee33dc48928f92a52f1ec43a6863ea4c3057c7ea41b18b320b4c0d89260a52b497428d526ba4d618fa949c6430682141a948c15f09694a3e92e863ea51b0a5407582b8a5171904944c74d0ef94a1e0798464a50b18dc29950438b26410a941c33f0ba14a0631e846a8bd315c42f4527fa3b6408293ec6510c6a485a93dc7190f0549e61978682a4ef16bc2c8842f0b9d49ce9398930a4eb14ec13385d0a4e7183449152718c721812937c5c124db0cbc7ce526b8946248a927c5af0c4a151c9279020a4b349643d9526985223f3c15981430209499e2fc82eea4cb06f42d28230a4c71d743bd5201a4021ec2930c51b24ba190292fc5470a3149763ae8790a33f1d848cf525b847208d40dc8211004d49663af85d0a4af163c9269255861e248a929cfa30cd94946816866ca2eb16948ba51858caa4612927d02d0b9d49363098658a4972b3c65a41158042006c08a91e2a4930f1c2e5922ca48f1c3c35a43f3a4821a4a1f3c3f307ce1622922c1410209072e29581caa487031c368819ea4831af4086523f876a113291ec0e302c603f2376c6210a4d108638786c48837106c21046a58b821a0a13ac69d0dda09d22a4c4fd1f25151601e802d034615140e586a50daa1a4c2a481b4a4770374226523987da113291bc0d7089548d6037806b096546d603591b4a467051c0d052238c6a488a866c5c7219948c603481a0a45f48bc251849f146d48be51f849b149548b62d5918aa137052425c4545805a151429e909aa45701bc033844aa4530a040fc8236a44f039c082522581b20a0403581a0a4470cbc33f522181a6433a818c58f2061487e1cb869ea02f18ec090901720c5487631c85c503b214d21f7c5a907cb187c33342cd87ca0fbc2c442c5859a17e416245e18406178290dc13101c211ec087521990d613c444840f181e2181290bc28f0c09485607d80070121484e0748104a42318ec248474b8d661d2a907c07d0139483603a80a701261abe85486aea38303ec8e0810ea4170a6c01351f3a3e61ac2904c6010bea0b2a7eac3d109a5047686c91e3091a04747ea520783f2070a818d0310cb148160fd81c0a407116c24852018e9a19028a7c4ef229d47fe5c282f7135547f6507830d174147ee314849f09c211fa8fccb8905ee26ba351c6a30f1d47ae32791eaa3ef039408651f580f2029a8f9c6c1021947c631c8538a3df0e7c6f751ed834607328f5c6510d1147a64e282f7173d479e033806505b9479617c8a8aa3c74364248503d8c5619bc81e8780a3c317e48efc60309214776104824e98f70e9463d51db8e9a1ec28ecc1a30365475e11581c0a3ab34fc1558d98a3a70bcc1828307120147463ab91cf9f46140a242c36f090947360a28108a3970ef47e451c9852e46ca8e3c33f1db14716228846ca387034c05051c18d721afa8dfc61f052219842bc82eea37b109c5ed51bb852e0c8c17651b9893614028dbc2f7061628528dac065050146ce18f821505e146c63128670a35f053417751ada35630e42518c88a357127c24d8c5ca353076416751a796ca109c5a951a58c6a0c8c33e51a38b5219828d0c29101ee0b4415a519f835a146a8cec5c30c6e0e0c29945e1876e15722b4c6710ad21784173513588a6189489a519b8b7a1d5a8ccc61f0cc1465e16882c8a32b18d43c5c5c90f15464e14c81daa323082c11a518f841609828c6c6210c09462e10585888b3b16542ce8a62a313) (ReplayFast.packedGroup 6 0x2529c6c0bd27194e1e1ce9386a31b14348c6535f83be4d7a906c0b72419072e0f181caa223189c888535981aa4fda8ecc1df23b1497e2c6925e8f3705949ac45b78b6e1e6a8ebc1f923ad16762c7859c8f2718ac3c94785824a1e123c0c62b0f01094e0f98252923b442c48e538580f64e12969c14124250e961d292d2a663032c99852a9865e4aa2352c6310d49457e310915ea2570e948954fff874a3ffa7fac0351fe950162e580b104c9500e1918fbea7b70a549ed5401837a457c1f892c2a7ff311c2c98a3b27fe41345b853ff85ee26529fec14f09854fee2248674a7f30edc25d509383fe424a9fbc1f904560a0a157c143055d4fd606b80a0855f0abc9ca53f380de01a4140517d807604ac34f41bf837e45f40e053f180de01a414153ef83c6145c0d181b4a7db15dc20f53eb89ee100421b53e983de04dc34f53e781aa4a7a9f2c57f0b0e108a9f1c0db03414f8606b83ed241d4f7e06d90ce9fc708047f14087810e02142c453dd81b611329edc293004d03460688444a13f04ec84f53d985260a5483053d7877a0f72817d02f0ba54f5613885d0a7a7144428785ff0bea12349e8c3a7070d098e8fa80e523e5096e131857f04b54f3e2d9824ea79b0f2c2d384cb0be2199a96fc5a125bd4f2e7fd861f279315e4333539d81a64a7e03e809aa23b18bc24e911c9ef3180c94f4e6d9cda3e041ff8f7887330e641a483fd27394f1e350873b095d03c607980f0a78b01d49e252e580d64b929e2c0b701254e961a493a4a78700bc1cc86a0a7830ea4038538b80f24e2a9dec029018e049c9de40ed81da024a9dfc6cf033d4ef601d83f2a697035c9a553bb82c6067a9d7d3af01f508e60a484ba845f08bc2bc8238a43711d4087470188420dda1afc4690692486c380835ea77305249c152718042076c14d9270a76f052c9cd53b582d24ea29d9c3b106d54ec61d58388813b0fc404e53afa4821ada9d6c0d301354636147918c86970d2c1d28366a7570ebc25953a980ee024a9d3c63327014e961c9837298d3049c634810ea74701d49d0c0b7014d4e7e03d80cb01394e7623e8372a737080c16e539980fa1e729bac0e926e9487e01f921e8023004400c8070a72f003c00b8070a72b03ac082539387260ff421b5215a15248529c8c06500d212ea9c7c3b301b6111291ec555041646d2040c12d247901fe03f80810b114e3620080a6a7170ffc0535389848602929c3c3490a560dd29c2c0cb01354e0e01880d300e11b761d9844c86b70e441a4837306b61b7438453818b8e1a0a9bfc62908a21834321878f0e5e120a9bec34d06d9105e20a84170b114dee07182a901f502561118094839b1b8c0e65379824e0394634810ca6ef0e2c1c68069003e02ca9bac14502093f7e0348fdea6e7077c0d181b69fc703747f15371805e0e6c350536f80f20292157c2af25e9384e0b881671c254db623d8d528ebb1d743b34ff39fe6094c164536b9bee13e47035369810640e2955c45325550a961528d89055634c29a6c0b91a414cfe99f934d05694d9e7d48670a6cb17346bc53638272350a627c543189d4d86153812f01f54d1609280e102192ce62fa8601030205f41674b378ebe1d1259ac50d0a1e2cd459c8543166d42fe9a28ddb073237ba6c2cd85217e36629afc2ab23b14d7609a812d1a714d6e01a8031046d4d6605f935780ee02429aac50d0a1e154a903c50d0a26481a9a9c14509754d4608282b4a46301b49185227856a0b2409cc139244d4d369a681411ffa08d29a7c0d91a5f05040d04b4186621a0a59fcb41167d0a9615382a51a5d4d360a080d303414d2e1f6809ca6931434288933a9b0b07a40f18d84a68f00bc0168d8aa68b0e841ce8dd29a5705c40b38d2aa687050c9095341817e031c67f52158d7248524b9c9750a7e25ca99fc147034203640698234a67b006c082533b87e20db2996c17126594ce60b880faa66f4be46b55335855a32ca999cdef09fa37da998c07b01654cbe1958264a65b05cc674532b8b5249e62f792790cc109d62e68274a4f317d42bd92789aff37d46bd8d7f09ee35e26facdf51bd213e46f64df589fa13ec6fa53299a7213f469b5279a4f21a32993c14b075212ea992c6a10da6067a991c6c3021d4c866ba81631abd4c7e97c8e0aa63b090c693531b80da4c6a927c58d249d4be6286850f25f14c6e03782dca63305ec0bb82c8a62f05040844c5398a614f462c5309821e429425652f9a5f24c2498ac5430a8e272a5a0c53d16814ba6074810681db03b40cf4cb5875a1f02659c50d0a264ba2658ccb31962151c65a4cb38a7e150c659531380360272988c5171ae94c3e093810e8e031c04361530d807e00ec6a4530b8bea17fc24853098a1a143c983c9d50a7e2732982c0ab083d4c0e6f584fd1be5070e286851303fa070a878c59706b243c2980c4e108ae13023e0c50d0a220daa13ac24304e91ef63e087c500e11eee3dd87bd00e14bfe1f483ad06d1428e2fa860121454b9e01992e6a5fb0684035813b0bea1804287851305920b2c19581daa5f7017402f81a0a5f3143428792f7939e277429e89d6a5eb050c08452f3875a035c1f5844ca5e337141a28db2a5df143428883af06d548e606b9238a5db035c22252eb82ba056481c52e983f6070a608c669181e30426a8cde51bea11ec6a852e781d2))) (q (q (ReplayFast.packedGroup 6 0xb441598763056953be3cb87910ec21c9c28d846d035a03dc15c47758eea4f5a583d2a9160d53b63198b40a9d71d7c3aa54e9885e16444f89293077a4aa45165293a9be4a24949511d8b5a150c313911ca9bf09c4a6f54e789461834a35854721de1d842ef87970c7d4a4e326820904e216cc2e9877b0f061dc434b85dd2525539621384e329c1538e2e985d70b5a16cc29d8b8f243a29fa5b0d2a916c1538639f8c16a9bf16cc2e954dd806e00d4293476381ee06b423687630a35536e1939412a9b30ca49d3515d8c661232877c60d06b243bca3546dd8dba0ecc8ae54d789c64322a6ac60d173a2ba416994d50e9a521c9378b9aa9ab16443be8f9d150209c483b92a916bd534e9548b64a89b2e745cc8f9d289a2a025a0c5c91681427630687290e9a1914321853b0bbe427428f510188a64402a68c32f0242064aa67c27f2032445698d9114a2ef11448bb54cd87960fe2a65c20f295d047e08f845f01e94a0684383592501532624e8c1d298f52b423554c58c76429aa32c1bd0dda51948c344a78bde14347e7409f80fe027a252c4a5094e4c9214ac2952987160430254c186424afaa5fc15f288152f6195825c852b0a4c14a54bb8b8614ca317c6130c8e114431754b98b460fdaa5bc51706b952d62f884d0a9670854a5754b18b96107aa57c15f20d952b629d83550a3d094601e803904a152ae1de8570a95316fc2b844678c7e119c92f54a78a76487229cc045008e14e2370c1c90dc21b0aa1fc5ad287d520ea419454a94b0c3c4b054a385a6509255eca5504d22af2a50c3bf07c1527e0a684c4a93b4aa44c5549b8b1e4932a4cc1a503b5525e2d685430c4e14baa4acae122ea2d82a49c15f237552461878958a91f1694291548da15e067a076c077017e0594076548b81c603ea238c02b005e11c2a44c95312be46744ab54878a86189c320548594f229f48ce8a82a90705348dd5481861e2542a01c20f280546368c6824a8c5f142c317547f81d6041aa3ec42927ad51ee1e89070a8f30cac8d4547781ee11b275cceb91c6d51d624c878ca8e7116c3024c1d8c1a307288ed11d208551c62aa8108a8df1264a0354258c1a5092a2cc5b128b151b62e583d10b1151ae1ac925ea8cf0bd4a33546983b20b1a8e1c42528c13ae605091c3013e019400d807d020a3ae2a0cd21d28323e7aa33c2f7123151961aa80f708e1518e0a79438a8c3172c20c4c1d8c523072a2fc0c718d13a0e07881609c3b3a0c9e48e1ca8bb16342a385cea8b718341ac925f0ec611c2a2cc4290b9d515e2d885470b1a0d64214925f24c7498c2e7500f8b661bac3af8765201e410a317c62f0f1145ce375875f04961744807c1c722e517960e382d1058d15b622985b3041219342c89439201e17742f2856ca113071c168911a8e9308142b8456d8c9a1d0c3a48789211215b4173545588a60f04262500f877e403aa29c5770b0e08da1a6c34d289d514601a8031045d3e762e4832d1f3946360e38534922f0bdc17a891686cf457c8ba918d069a0d9a8bbc62922ed513e8af917506cf0ec41b351878c42461aa26c5b304e2512e1ac9436a8931df43a68644a88f0c848a4500fa01e50e2a22c59f0ae1510e0ff827aa883083c14882eea0ef16c483b543f8a8617427dfc3231f7d1e8e3d187a105dd50f6666853f19ad50ee178857f0b0e1a0c2fb84d2a873114c1df84c4a4534e7c0679228a86f16342a3925f24c617429e4c0d501413ef69e482ee8a4316cc2e841bb8b46147c0dd8520863f0c7c7de5435864a504aa19cea902da38b2a18c30512315096314849d0c853ae67658e8302c63ae24fbd42513ee29aaa17c0470702009aa16c1f503b550ae2e49068a85315f426947598eb21de2a13c1c720c55096139826915b146a631c91a89997150c6655423808601040c95421861626baa0fc34b0a3e0eac963541d81ba0a0a1a9c35308c927de13889f6a58f4b1c2ad851e9f7f3efc2bf8f9ca237189c2d685430a5e446c32047878c96114c3c34fb98a423ee4293511da51218fa7e2c60d223906ee0dd8fc4a0e3172c8385123a182115c27791230f5d506e82193518ede1de28cfc5470c16163492c92dd04ce1ecc8cf8230a4d30bd417b89069f9f0a4493480e91f9e481415a5269852249a40e0806b03f64d42a0cc20307561572828c28f03724142a0bc1d90c724874163853b05a21902a0ac53b0ba1504e10a8ffaa82309c492c540f8156106a95ec15f25794ef62a384cca0a3084c0ea81aa852b180c14a905109a513362d993bc87af1334267846307ae009a1eac46107aa132aa06d2590c4a0cfc2a3940ba4024b72a04c2030ab949662d7858d25ba151c92c51a5a34a15fca01425d8b8a48740ec853b04b9501e22d878ca803083c7df53f79f3e487483ec3ab0709287e138907c8b33165c2cc8a1e8de319242de8209063a15c4378874505ce179c262528ba51617428bfd1db25b9313e2a38c4e8c3319548bf41b18c3206c28aac4e922a9436e32a90daa1bb011c86e53eb8c4250029f4c39f27d54f561d193e8a2af184c8ab53bd8b1e4f52634c0e518d149c682b927086bf0e541af53bb81ca4ef29c4c07927114dfe24e937ea5b7049c9dd52d9a5b64b6208ac05f0229440630b91008f5716cc3d5509f8086427a9e6c4d527994dee097937aa71702f49c540958182) (ReplayFast.packedGroup 6 0x500c1828a5aa5432c8c1798b2e96472c8c911529b96fe2d7c7e28b9a96470d1c34784d516454a4e319867ea1e71a3c91150ef84fa3cda1a3c347244542061798b30a0a3187c8754fd78652057ca1d4f4386122ba4a018a009d270c2418f8ae89d072dfca518ae893d305348c4456182163a0a262c45320a61a54a1c84c50ac22fb21a3c3471d1e27a47a18e93060e0c2c4ff4e93860e128c0cc8e231f7e3a4a7a1c9e91e860c1ca0182f715cd3e860a794fe9e870c1c25181991c46500c749c2f725522b824f4c4a30c1a3d0c4f489b7121644744da85c112820bcc834895893d33a4c4a482f313d13a4e7a18e9325460c145b04e93a5463a4a7a1cf4312820bcca0189589e873d0c4a494031e930bcc4b04f43a5463a4c17994030df13a4e954893a9d1f0d1c5f183471d1e3a4c3ea4eb984e609c44f94e93868e1d8c747c94312b60c8ca008a55860a24323eac30b060e28023b1c30728062ba21a3c3470faa1d8c52a4e8385a23fe252ac9b714aa2f1617b8b9094ab26dc958830b14a91d8e3ea868f1d060bdc251860d0ec6242c88e926f13691d8e14786350c3e1944995927d178a113c3b189b29d071f5434784a30c1a3a0c747830b1f7e2832747c28f0c6a187c328932b25622f1493e8b8d089e1d8a741c9592562242c88e929b13691f563ea8e8305ee1a3ca7494d70e861d3474782f512253a3e197828f0c6a187c328932b178a489c4e682d122221a944ea4e838faa128c4f481991c463efca694e2389c643cca6b49e99f7e25823eac7d505ee128c95184530d1e27a417a8b6097cb038409293ae96c34aa448249e9851e18d430f865126562f143b189bfa55226123ead2a308a6128c34787d51f7e26fc1859500937f0a3c31a861f0ca24cac5e2876316c11f569518fbf0df34aa44a943478dba0d1c5f289e90faa0a3c31a82d10d1e187c37c47d58d1e0bdc3ea47d785660abc15c47d5851e18d4229861f0ca218343ea87d729f64cac93e8bc5137e14242a3858d0ec612744d1845f1c4624a42e490512096462a711c64d062e082413885b30a421df43bd87790e9a1dc4373948707760f048ee89c11306028c2e094f4978b461c15790fe810f021c7414347868e26c45c592b115ef0c2c5284347868e3efc5ce43478d1e187c1a382d10c6a0a3c37cc32f244d0d1e34786dd178a2bdc3068347093a3efc5bf828f0df12c1e0ba8e228df30cbc83186a5038e446c5cd434788a6187c2d386510c6a0a3c3b18fbf160e3a3c5cc86f90e860d1c9548b5f02ce51521a3c50d051e0d1c1858315141e489c15791869d1f169c328826704e609c45078a812656172410583e7046938761979018978b1a3c591c5a707c92c1e306874d213a19142a38b9895ef3efc4ad46dd8d1e136436e8bc515ee2c1c5914c9d85ee0bcc4a04b238946136459289b705a603e40cc8e8e960f128c26c8b0703322c8c75c8afa9647539c18392df16452c1e4b794e715ff4b7c4d94af789462bdc57f8c9d029e0664a7f84e305e62c1a64ec4a315ee25dca7294e895ff2bdc2518c9d12ee2d4c57f819905a603e470e82970646533c97a8e92993b2bdc25194e529d2066475c8b0695ef4a8c64e8f4305e62bda7a1c4a32546183421783bf0b224a4c7eb8f9d1dab4aa44904c9da546128c64e94f703322bdc75cc2d301f23a3e70e92f5222a3a4a70ecf492a0a3b5264ed2a308a6128c306842f077e1644a7084e1193a066428387550ea61d4438b872920a60f842368169287132762c8860d193a0b4c7ce891d29be1df43bd874d20a6521c32294390a7605348dd9488993b24dc49f94d912752f165f18bc497cb0bdc4d84be385ee0bcc4a14bc5978a2cbc18389c2978b2f144b8830715f92f1626c8be313622c8407c8bc514a209cc0478eb928e238725f1c68f09b22f145f192df28992f8e229863509b20c8c5f18be5093a32743288a01148e0b4c07c93a728b6110c5178a59085214347a182af1d1d2f96229868f21de2f9464ec273011e3ae47ce827c97cb18d45008a5905a618742d0909d0e86520c9508a2e97c724341828942978b500ca6a46dd89b21a3c1f794f90dba2f8c2518c9d1f4225dc5f2814f033253fc27192a917893e86a718a55136e06649548c13084e3e848408506a9c7539417a94e2a9d34aa44c454e3a55228c264ecb5317225394a694be3973a27a617b89c28dbb1a3c26c83ef0c1a53f425186dd13d2288c88e926f17c527a636e94e309461a3c26c860d29ce27a488e92df24de32724f4c4d90d1e0fbc7ce94e88dbb538c25184d90d1e0fbc95186dd29ee06647ce827d13d209cc7968ecb2a0b4e4486754ffa1e64622a7bd2a912d11b76251868f07de18342c8842f077e4a4c7ce827d0dba53daa71c4a30d1e1364a7c83ef29fe2d3450689590b2210bc139819929c6540ea758506a9ff1a3c26c94f909460fbc95194ff085e3e7413e95010dbb09cc79686dd1e4954069548a06a9ff4aa45a354fd89b20fbca7d84d929f20fbca31c95b0616283a7ebc199085e518c7eb8506a9f70bdc17a890ca9f30ca49e554f793e24a8c95489eaa54710b427192a329ad53d61c18422a9e7042c168937ea9e3443c60e49e984fa27a418b8271065e4aa42218a1d085a3c4aa77c5c10a65462e2d4932b23152bde9548af68a4309c429047638c1a151c2c694ef0c8a)) (q (ReplayFast.packedGroup 6 0x129e52a82971572144c2c184a705dd2bf626f8fc2958f53eca314ac588b6194c2488185052b0a547da4ab98ca6116c31d8a0094eb00d401982b89403187c90b48118c3e49f228fc6330d0514763479292887f0b441ac860d0e0a1ca428e9087035a18f415880f708e506c60d8904d087d135e26c83ee899f0c6c840443f887e2952262d0fd0ce110fe262843f0cd206ec30f8a74898b06c4262904d2875131628f84cf0376135c21f86690d12380431281b10c1a17a410791492882280418a814d21da13143d790210b7a50d456345e9938e204228fcc99061e26c2267c1bb17da0c3c4b8443f8a3e133c21f451f8a3e06ec30f85e914e9296634686628bd3147c30f8eb88a3f147c2f48c1b198917a62f481b09403114c32587a50f3e1e2481d8285235e50e22f4d4032875147e28f81b10c1a17a42678cc50b360c3432c8a610f3e510481d814d2871204652f830f121917a60d88c9b1932500c55c451f83762fbc267c1b11d1e46920d8ca01037617a45a784cf03622b1430e8b9906b22e742d78335286d06c62f481b1141e28040dd8b8b099e1d24574881105a6147c2d78b9c8a3f16a45a783bf0c4a192430690210f661ec437d874d17321904321861d0a76126428f834b09291d262d4866922991bee38b87610a12165c3a486fa836328042f484cf0c4a296418d8a81158a187c30e8ae9173206c429d853f243a2e6a562ca010376133c3348a758d1a2b1252cca01099e17a4334868d173a3f941399259173128062f493ae8de31694a3245e9899e32e457e82f3063218943068be708a60efc17a8f4f1fca2964330861f14022cac28485970bd229d4105919f165d17a632482090b7a1bc417185e894b316a452d8a5925ba432ca354f4f9e86133a64ac32b1f4d2fa6277912897cf0bcc18c8b210c3e3d0c7f28661192a16a464b8f4f14a12bf60dd82f315fa187c18c8f431fca19845f385a917d228947a7c27324b13d0e334868c9973133c0dd84d7197218340dd86250cd21a2418c8f5f1c02192417c8f43204216f41958ac69e87114c3d887af0f120b8c2624cb985f23262267ccb9099e3a3c0dd8fe51e863d3ca268b4e9e9f187c5f14f43899e3ae674781bb158b136433146dd9d72296c1348ac4899f133c5d182f91989133e267943b28b608747a18ba0899f133c0dd84d7051e1b7419791950c6a42c433e8f5f0ae615fc19a833706664d6c79b8ef71e9e4fcc3bf44cf899e47f26e6c0d32465372e5f18ae8938f0c3418589c698f3057c8d94ac989e2432255cc30d14a10d1e3c4905322f506ee1a381bb1b95204e1b78f9e9023189474192d90fef4d9c3c7434783761fda143c4ef228906ee1438dcd15920c848a490ef06360d1c30f93cb063e158c25a92c909aa204c4088aad043605340ab8fcf157206ec3bb853b29e10d1e6e690ef06362b24190828f050e09fc1a3868918f212747fb94af042a204c40892ba98f32b241909149050e31e2877cac925222b241908347158643ba8a6c68d233144d627791510eed43be3449470a1b713543334ac99592373a868c68d0cc142062de90209fef136c7c84e938656505a6e6c3471b9a27241909149061629820f8c1f103b531e663c830d148d0a1e14383cb211e13548328dcf9b9e0bdc9d74dcf92b60be44e34b3186563fe2143c2871662372e190940114ab372c1838a549b971f544a14b2d8b4e187c14b863b21a60c842b184b5008a452496490db29ba3f3a21fcb33060e2722143c287165a10fc598cac9050d2cb65f18ac9868e2b0e34685a723311fde5f1843f95d20c1c4ad42878c760d1c3068689274e10fc0908287052e434c19090b12032533c0e381f505a2479c98d911b05ba3fdc0a38b2d05021fdca4194891592123c18d838315851fde34487f71e3609c45634b2d8c1a0c8414b901905a2434c0e3911b0242136c8d48b2d138203e474c4287887e4e9c1a3828716621fdc94d8ba306362a02598d08117410a1e1a393a7087e0cac1438b3117420c646624b31a74e10fc19582871b9a0c641848ae8850f0d1c344860d1b96373c64c8ba116623314143862525ba1e1c3d74dcf85f23a4a6e6c34719732e8c17b89c88fef18342c787f718370c24599443fa74e0d1c344843f0642136c8a494351d7243ba21fc121051e4e9c1a3860d087e0c548319019038e0b4488d8c1b17462e6c18d91a91501306e18a831919724a6a21fc43f17420bdc4e3443f98364e9c1a386890c1a163c21f8ac90fef453496e443f878e0a3c31d832b0b9641c48588dcf20c640646e6922d087e11040fa82db00e20c343fb4c1b868e44d48688c1a997346a465c4c1b868e4e9c17c8c99198a306c22992dd255a1eba564c60d159209c42d990310a76150c8ce8cb8a74f4e9c65e8309165d522619094878326063c04180b2a907331418d8ac6a8e3136c7af545b85f24202868c2f921a150eea1d8b31060a297aa1dc309061a28029d3c3470d124e9c65f8b9d286a0c8426d8ac506363d7a9d7cba1061e256a89acb8b174644d42788b5ea26b2e2c5d09135174543468688cc4a74f0be465e52f589761176248848f08ba0e1a950d33103194a6e18c831715912c8e0f9827a823304649fc44cf85f20bd452f4347868e0f2c95090f309aa423c591832f2552133c352815f25352c8e5918be2a5432c8c59792a1173a) (ReplayFast.packedGroup 6 0xa6c248849709320df401380af032a064c0a68fdb032e2e3c5cd81a989ca53fc5ba4021909a212404292a9176652dc82b81db003a008414c81a903a240345c78b7506f2065c5cd8baf09ca494a1bcc121004200740b0818e83a318ec09082c9109a21240428a8325522ecc1bc81d1032602ac038814b05b62ebc2488aed0c4a17f418284cf082e284c3d985a90b4a1d7c5d88bad277a2e920e8c63b02420b240a38071019a06540b084bb280d0216090863b0b9602c41958c9503262cbca6581d503a2533c8f18495092202141bc860304c21dfc16454cf829201c41d483b30835532e195901720c650141be8217094d2cbe05885cb01b6036459754c99762531e187895ea5eb0de420d47a9865e2eb45cd87a916a21644319938116c610b4a768a83175e537c3c1869712be2dd40cc84a30a0d1ea6319938116c62e6c21687a90b1e2ec4747895f171e06642718503298e1d423d4c63327022d8c5cd842d0d0615f4a768a830f523ed4a6447a9a9da2a0c3198b9b27022d8ca658bb10f52020c0c180b300d2019497a54cb885a3a3ca64cb8f29be1deca63d0532977535c5ba47a98c664e045b1842d175e52ec3d4869716ea128c283819729a152ee9268b74a96f2eb42d785b3176653b454154ad803a00840b054ab8332257a052c0750149132630280f109920582a54c3af006e01040679092a15f02e496d90af26dd528e7998e8508d23c7a79fc33d1e7d522606a82828d9714ec291400d801a1b2c0a9515b842a456aa41c45709da435a99ed33d25994b8e0a784e325c551c617a8918a8db0efc2b84bed8a1a2fb2500c64f140151961ce94b6922f0be448b54118ca651b29f4c31b28214e2605e93e8817702ec9c4513d89ca44f208ac057022914c63158530a317193c8c550878c2e421aa31c03d07e5517629d853f0a663362a2dc0670ab95136a4380cf032551162cb93a6a87718c4a775439a0a61db2241c03f0076120aa1bc7290e9a2e8a88bd1172295507e2d094dca7af151c99f53a786b24e9a222c0650889497629f8e0124ba42ca88bc53f222d4ebe0588fdc8eeb0ef43ba53a7884e4f5a9bec58d26cf151c8d79289267d4abe2d68543255d4cfe2d8842d0b9d4c262d685cea22f445c85952ad8b421874251860d0e521d3495652bb86aa14ec87b52afa55e42ca956d4c721651a8e28486a3235d470607091c0a0ef164483b529b8b6210b4a2e515185ee0be44f346378c6e4542947cc4b09ca310a942c2f705e624f2619cc41093e30ca93ac42d0ba5499621785910ba5496e2d785ce9d0716ec7415259840a08d27f5c6530a1e17147f54fd389d63f4a21fc74d087d495e095930886eb1c3c1ba43df8b9e52b41ef524fa2ea49d493252298b3652aa913c5090b2e482e32685bd041215c28fec61f0cc510fe251843f0c8546be3059256a1b7193c86d51a58b5246628c7c5cb231d468624f84fe8b6f150c2db517b885e493a7ddc4eb1f7545461c18496a26713ac21684fea25316f4894512f82da38d2894c5bb15392e8e3068ba2a207169c26a8664a1df1364a7c50db8b96462a114c20704d608a2868c1bd22be0fc4117508f8b8a4a127fbd00322953f9e08b84ba9f4f163c32c4f5f8afe419a265c5f109950b9e37a82e69e9f08245634eb98a8e4a3c92f4e8f879613548474e83877a5112700c60d22051e860af87a124d5373e2a1852c998b048431d85f10be6119a65cc6250ee532662de84498eee11248604c1b8c3e46125f7c5af21810d1e325866d0f620d1c3d74bed8a1e154c7054be789aa0fd25f1c63929752e8e22894c89733436424944d187961354268446d8b4e436a233c46d20310a8e2a3858d0c4a18343d987b108ce1d843a6851b054619025c5c44909812dfe3c48743097d119e2a385090c4a192430687b30f621d843a684670f112cbe838858704c12cae0e3911a95d3085c1324ac78b7e0ef43b74ab9878252a24a1c0b1032520467f387b08f2715fc11a47638a7e1e4a2ced19d225e4a72298c5b50a6111fe18f92c903b511b62489327092d0d9e314849d08a21ccc3a6847f226630720ddc59d0cb106c623681bb299606c20ddc36708da06c4329894310222dfc31481bb174216a4995876317463a0c3c78fa9206a2d7c2678a81041651b20ddc1bb10222d3c4a183670c1a43b488b8e8292870d9c4088ae905a606c4306894315021d8c5d18625063616f481087b10e9a51bc321476390221d8a52ad41f20191d8e1b3846d0ec6256a4a1c36710222ba416981bb169e06c422d846d0ca618341058f9d128643b45d085a9265651b45af868d173a3f94a2b8b9892872e8c312863b0f4a1d3432184991fa120461b38be2894f0a6490543b9865e129a1b3c46d07720d9c28ec61f08c316a486843b988da06c4a658dce86cf11b40d88653037618d41b3851d21e6187c2d483ef1022118423184c926fa3e741478a7504fe18d419792a924da42c43529227088615fc1c6855305b20b6c1dc933f00e20644065922924b5147623681b108b61474408d32b10211476197851c8cff18cc30245e99572160484744a78d1e19fa236cac70362183418f85e9094e250c4f9890d148e1f54228849d0c52187c7df846d14c1250e18f860d060a0c2c4d189431252114424e86290c3e3efc4e4846d8b7a0c6c81087b10e521d3423691a12849)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec30f8ce10b2a19f42f985f10bd649343cf8fa90ce630ac34c9035062a2eac6444673997619f4334861f19c206ec2ca924d0f3e3ea483f8acf0d0a06a4654823f04fe32242ecc49b1f2508fe2e183d10c4217c42f5838322864a741d99126835319f433481bb0c4217c42f5823f0b2a19cc62e8cbb050e06a42ec8c890c5630ac3b28ace8ce719f411f81bb0b2a181c2f985f10ce6139427884ef183231dc08c914b196e1e9c315905f0ed60c54a13903e8ce708fc0dd87ad229619cc3d347ad8cfa08fc0dd85950c42181c2f885eb189244f461d914b0bb21e7c6008fa920fe1d9462c46738cfa08fc0dd85950c42181c2f885eb050e2eb48a2862b0ce6306463b8cb70ecb46741c185c3224e0edc94e46738cfa08fc2d787ad0f5e06ec3af8a6d15b619cc3b24adb884a08fc33e81bb22961e7c81d8fab077616bc3d687af0eae451431582870ce60c6c56d81d1286a2b4256dca6f22862aca536c67d047e16bc3d687af0eae1d440dd85950ba60cf4281423f8cfa19240dd85090c3e318c6708cc10b1a16bc2728bf117f229b461883c1085a535c89187450e8e323c38d875f0ae21ed4204933f047e41fc1b7853b15b6423c66d4bf18b1a0d641df8c17085e42da536c67d0c3e33840dd86690d0a12f43108a6d0aa6336c29e84db1f3129b62e1867d0c3e33042728ce10b5e06ec2c68c6308a617cc2f785ed0bd62fc49248a6d294e410c3bd905305ea46245dd814d23652fc667085af15b6437c18d87570f661ebc375875f20a6148425f853b0ade46325dec53b0a7a467466d42878c5a0a1a54dc30f133528ce33e861f0d3241fc18d8cdb14de2b6a3b2c5950bb2452c6158b670f4e1e7c2d786eb1f5243046068321286a434c8a48a9b038e28cc18d8764975f16bc3ab4bad88a640125d2c53d1ed52b2e819947c955f14f49844a6f8c420caca0c8bb28cfb2eb430f8ce505f22ef41908bad0c3e33948a4830d14dd06ee31081bb175e2ea433e8321229231420ddc1bb0c4219f41878996939b1e943a687a70ed6189c30385f30bd614bc2f28640837719f44e68ba50c4a06c40dd858f249a1e943a690b30a764874310867d174a18940d881bb0b1e49343d2874d0f3e3ea425187a90b5e408418a86070c860b4462985f3155d06ee6298ba50cfa06c44e686210c0e18940d48acb193e06ec3d2874d294e42ca0ddd12103763fac5f84c538cfa2e940d885bd0c4a314c81087af0d2a49342c7830d03520be43108a63174e52fc64f4c5386362e922cec6070be216725cdc1c717353146187830d121d2e964e6926f174904668ce929d023218da627c3cb09a52ece2f985eb28d127360d886210cfa2ecc33e860709462b34310830f13993086015802f08e52f9e1be8496975b2eb49114bb3861e272a5d2c621174a19f25d8d01922b21e32557d019155d2ebe17c867c974b0c3c4e94acd8c4e163c2a192b28cfb188430f8ba519aa334462a81b1094617ac5d6878b159a0cbc668908d0cfa33242e38ccd0aa630841388543085a3e547c68f3d07664b825d6c61f0d1d0ee62f583b8974b188430f8cd118aa06c425186070be617ac3128ba5159a133c3d987b10ed61d3485986430a760b445d684eb09d213946108c7f19424674090900d19920b2c298c36f038e14c25d6c6210c3e334462a81b1174a2b342de9253033227425d2c6210c3e17cc2f885eb06562e9463f8bab8242119a5d2c6210c3e33443128c550362128c30385f308a213a42b087b120fe3324a0b91a90f1e042c39785e28ac3181c2f587330e9a12042b08642974716ec278866c8eef13bc9fd877697370b441654b8f8c4a480465c4b8198a2317429f8c5696eb313c6294b6398be318c2a38c5496a32e545bd8bab22022d52151c2a319712bb665c842f1fb12a0e30984a30c4a4502509c27f1f1d257e1d48388909b09c483b484981b20a0a423c2d30c1e1902395c5af224507460e88b9a88570f449d741d18e562d8c0e88b81175a10ac424874e885710ac5d6842f0e562d8c0e88b8116ea126c27f84e9108d212e21384e71f991cae21583bd084e07445c084e729922dd424d872b09fe2e943a985a10c3a1ca43a68ba3175d10aea6481d117022d44215903b175e127c5ba827f10962d8c27394d7171e13547c7484b88562eb40e88b8110933ea43d48847a5522eca3d4c4e90a9f18b43b9442b88562d4224ac1990a0110ae0e88b8116ea126c228874f0e4a10ac2358355295653242d381d11702141c280842509ce13845b18b8f07a22f9a215c60d175d0de6312866c83a32e6c010c7a91766008427594b7175e189433687af20a60744a5d8b8e83a3008427594b7175e189433687b50d2e073c5d88e8f16a2257c213906a839f2ebc3d48bb3004213aca5b884b108e1894304866d0f621ebc3da874d0d2a1a5c5ba84a324a642cc32184ff2266452c06381ef026610ac2a741a989ca4512010cb63296e4aa45d98021062a2e6c0d48b5116ea073c5c784e521fa1d5a0e7c63b109a212422d8fc31f6e4bac4af84df14020c1c57641a996c64aa45d98b9b296e2dd4a638bb11d1e2e3c4af84e50332494c5d74021a5522ecc090863b10922134010901720c60df4301829b0532009c24880af032a064c0a68fdb032e2e3c5cd8499035100869548bb3024218ec424884d004207d40e790190c06) (ReplayFast.packedGroup 6 0x181c2f8853f0c7e3074a3a84c585ee26b221fc439004218940dd861f0c0e17c42cc84c503a214fc83f87b10e9a18fc60e843e898b0084312861f0e2a1e3c7d484cf286a131238ac61f00420c8456d84390c4a06ec3108763190a127460e84552879166621c80210c4a187c2cc91b10f621d3438a8321229215843b1878d949a0c2c4d647638c0e17cc2f88bb08e2b0084312859923621ec43a685db0376187c54493e9176d176e30385f31d25166621c80210c4a187c30385f3062a0c6c2cc8a89282e07647cf878f20c60dbc397911f170d16662f585f3062a42c418d84390042189430f831f103613143d887af0ac2414c55a87a1158227a425a44c599722b5a21cc0210376188430f86070be617ac5b18c5f19722e3c9f487b305a22aa43b5832b110a0b1a1f1d03b226d06a68658e00833b176c01086250c9206ec30f85f30be206740d48c7902be51047ea91290cda1ecc1f184c50872219c43294c088731894894866d0f661d84324850928d610e454e94af040a3a0a262c15f28821ffc40094c0887319241038e8318590f8e2848bd51552166452091cb180506a60ce80210bb6189430f81a917aa310c190914914820c7c2588aa8835306742ed861f064213740d4831f15220c6c7ae41a98c3e067426e8021064245242ed81bb06b206a41f1849d17d2115465543e38b2e31bc52689ad182e0efc805904e8353048431083e3074a3dba0cec5db004206ec310861f0be206740d4843916aa2e545a88be9087f12643c68b868873187c2ed81bb004206740d4831908720cac21f8a9127d22fd221fc6250ce21ecc3b0946b098a32aa21cc0210c4a19c43d8874d0bb606ec30f86070be617c456d85610872505c21f8bb117bd10fe33887b30ec2421c262853b18de2b048ce9227077a305221ccbf3098a329a0d4c19d0042176c31281bb0a12187c30385f317aa2dec6218597077e0c6433887b30f62482c3a681a8833b067421f41a995520cac56d941718b5067601083190bb606ec30f819d17aa312c8bd8c5e833b17c430f8acf0042189418c86710f6a1a5c0d88b9f0a02066401086070c4a0c6433887b10e9a190c16a81bb2166153429f854b0a7611543da86970bb6187c15084ff0a0206745fa87b10e521ecc38b87610b2e0d649d381a90872309a21fc5db004218940dd861f16aa165c5bd80210c0e17c45d08acf087e2da438a93a68bb706ec8a585db2522008417c86250c3e17c43d2879f0e9a3ea483f866d0ce2074418a8acf0c4a181c2f994170ec5176e54b8b4d004218943038fb320e6176a54bca97061e264a54bcb4d004218948a28a97061e25ba54bc0210c4a451430381bb15fa165489091810f4e1e943cf831506361d847d490870cda14ec2dd8561286a2aec555919d152d2d360dd802105f2165431286070be62d6457e914503a22d3489091810f4a0c5418d874d282e29fa5accb6f1692189482a90e3204a4604267831914f620f441f8b59010a2db25cfc4a303612bf67fb907e95b741fc55fc5e50f611d8e2dd85bd14f117963a68769004206ec2f985eb0ec6179488848bf8c0e17cca0b4561804212742288560910b071c0ec876318b511ce187896a88ab189465c91db235d10e661088850d3610e435c8359250211cc22a80fa910b22fc8ce88849573171456b4a838c4a128c8928a8295370c6c8cd4a6d8c5a26aa519c2f912c51eb62ca924c8e17126c8e2467d863a1d5a339c0d5241d17662c394ae882b161c20a82648a33082455c41a988a206a21f1c5f10bd6125a11fc4f10d3106a624d846a8043008430f8a9b18c500860d4802114660c3c4dc4021946617c41f18abf0796134c010898b02be29b2010c67d0f5a16bc0dd8a330be22afc1e5914b0f3e3ea42698021047e18b4810815f06322e7a11fc0210cfa1eb42d781bb1466176455f914b0f4e1d7c3b5876107b20f8c2ca860718ee08fc65b853d206214642e7878101924e9438593928043176433e84e9146617c455f83cb09a6057c0108b85060626aa010c5f1157e0f2c269815f0cfa1eb40dd8a3322961e9c2ca823f0ce6008418189d68ce714f433947ad8bb22afc1e58a330cfa32ec4ee84e9191241943d64abf87c6176433e861f157e13a456d8c8915fa30aa56dcabf0cfa19a430f868507c62b2c5e38443085e137c7c34acb8c3e17c45674abf87c6187c2f88acf183129b61818b668f5b0c0c5da43e38bb219f427584f318ee19f42ec84eb14660f8c4e2906506062e7a37dc32b19890f8e33e85d909d60f2c5f583bb0aee19f42dd81bb14661654324835922421eb43d3871707c6277404786fb14cd28ce2ec861f198206ec30f8ce10b1a06a4657867d0be213a42758c8f18623f5411f8bbd19b619cc3d98abf0cdd19ce2d785f10bd61dac3af87810b9e0dbc21284970306106a2ecc61f1596330433985d9186210b451987b50d2e140c0cc89e28bb3187c5658cc114da19f433486850ce62b6c647827f0bb12b6e33e86690c3e1a140dd8621047e2ef42a98f9a959f137c7e04acb8376452c33e86730b5e1e7c7d4907f0eae19b43168acb19060c6c5378ab2959719f433985af0f3e3ea43ab8abf862a3312536c67d0ce616bc0dd858d0352187c657924d0f3e3ea43ab81a90cfa41fc65281a90cfa29bc18d8abe8f5b16341ac8acb22411d968a581ba8ce7)) (q (ReplayFast.packedGroup 6 0x8416a8c8d08d61e9c3af8357156e0cac5378c870b5a27321abc5950a410b560dd824b039e0544010861f08de0b54206835685ab1e4434a82d488df04842f8802128ea092c0e781510c0e17ac23587a50e9a103432282d11ff211bc19591e488df073c0dd824b0b2a11ac3d3875f0a4111ae3b2824b867e073c0a880210376187c30385f30be217ac6718c930b1a11ac5df9475024211bc56e85b30412148418b82710efa1de43a686e70c8a2e6c125446f8c3e054467180210c0e17cc1958a6f20c640648448cde88d706ec30f815119c6163419f8c93039e11ac3be8521286a2b72235c1cf00421d34206c6070be617c42f5947502420c848cb8644867f06ec30f802102a2073c60e87910d2a0b542c687970ebe127423a86210d0a09fc9268f950aa629bc2908adc85ab452c67141cf804206ec2a3815105aa10345fb853f19b2318429d833f191a46740e78c2e887f0c3c4cf440d881a06ec16a85950c8e008429f85470a76054428485eb249631846568cbf0f5a1e9c3d2879f0e6640eca6b843f185e51748ce836f23f6323221fc5c30b8a30bc56c83c128aa14647e4814d1772510453544399e3e145c77f440d82a200840dd85470be20b541e584d302be0d5e17c8bb885ab00840a8861f0376151c671426f819e095459141cf837605440109457061e27820d4c5c3070618dc0c18422833b38043ae835682a300840ce8151035213ac0d841a9839e187c2f881a9081a11ac0e7815f0872187c137831906362a2437d8b8684df00840ce85f1173e06ec30f826f19160b5421f446b9faa134c1e58bc8881b073c30f85f108d60b7c0af84d307961032235c0210c4a06ec8a587a50f3e1d347d484cf037600840ce84390c4a0be40d890b3222e14ec26241a9887200840ce86250376181c23581a922421e9c3d2879f0ec21c5c3a68fa91c02421c267853b08de40842b384c705f21312263c1bb0b2e073c0ce85f30be2057c63c910b1faa510482789ea88df06740dd80210c0e11ac0d491210f4e1d84843853b0c4a1e7c7d484cf1c021e943a68439039e17cc18a831908de131463c926b152913160e885db290911be0e780210c4a17c47ea815f298e22fca42446b86b218942d7854724be512c3ad87611f521e5c81083390c8106a60d481cf0c3e17cc2358883110e4af45b4446b87b22b2c0e741a9833a06ec21c80210c3e17c418c81a9087f322c616811919ad09be312826e887300840ce815109d206c2206c5f1081a2d549308bc8881b10341878968881b17c47ea815f290106a60d4866e86af14fc3c042d5804206ec29f86250c0e17c42f582d4867f12741ac9121225a455a137d17f235d073e13782f9039d09be010819d02a2103430f8021039e06742f9831906ae2b04195833f194e2ecc7cf81d923520b441b7906302164dfc63741cf8c3e073c1378439172a50d45604439833a0544010840d89ca06c2137c1cf081a10e4a1a80210376452c3d2874d02a213bc30384090c4a09bc5584439804206ec8a587a50e9a054427784f10c4a181c2f8843914f229f42ce81d10a7e51d431f4439837610e48a5440d881a524221cc7a506560084312874d0bca176c0e8440d86424524186830f121510262ca8547229616bc31287a70f4a1e7c3af874d1f521744320833925b90a368559120839f00840dd85bd039e102418d828c88130d5c0a884ef0042189426787b10e9a187c137832122921e321abc0210376187c9f48caa839f06740a880210c4a06ec30f85f103624b6427584e516ba2e5408c9117039d0cfe55f866e833b067430f8c4b061e26520cec0210c4a06ec0ce8357033a054427481bb22961e9437d832b14de179461b419d82a213a4275819d0c3e19a43448021037618842f88c03187a3f5408c815f16f62d8c62f855306324fa47b1832b155106760a8861f251e054417c830f067e06742728994867f0c3c010862503760cfc4914357a2961e7c7d484cf24a90cfe7fb84ce85ab40f4337836f0f6212343a686fe851b18947fb9020833b50d45b7415182a20c34187819d05f22554a23890685171d7c941419d804205440dd85950c4a181c0ce8671036249343d2874d150509be1908762833b06ec7fb81518872008430f843f04de05440ce849d098906762f5861f0376008421c843f063246c43d886250e9a176c0a8819d0b7a1ecc37586690c0e17cc31f86430a760b4419f81c70a6e0b2c34392d11945067655a849d06ce115455c41518042189421f831923621ec43a685db0f5e414c39487b30e361bac21c819d0376142430f86070be617c42f5812128ea115431f86430a76152c2a682d105aa46741659129038e01140eb833f103a206c55c8a9d0a660dbc1c0846b1582114c3c383c105160a3420484c7081a02f40a8835688d70f2c7ed8fb4867f0c6419f901486af0d5c015802f08dd0d5e34d869106ae11aa137c599004210fc18c91b10f621d343d986eb0c4a187c30385f30be217ac1378c85024251d43b1864306560b4456990d5059608240e3833f049509be30f859911ca239c010843f063246c43d8874d0e661ecc37584390c4a19240dd85090c0e17cc2f58451183a1584a1291770f1242442a5854d06560b44085828d15a64354165810d0412071c361824b04de1a822ccc021087e0c648d887b10e9a10e431281bb0c3e) (ReplayFast.packedGroup 6 0x29c213819e84f7144c28691d71b16033c0548d9d03921b5c35c857b0b060aac9af821d259a01f46af80e302d603ec09681251aea351c23f82bf04c9033e0e486d7015236740fa86b900821b7c6c582d51aea04b4067803100f640e406f82ab2671033e0548d9d03921b5c0fa86df057a0b546ba812d0b0215d41fb80cf2656137c6eb40cf9b16077c06781ff04f608ec5e346df808207fc0e490a90a1a144c01a8cb30382475c150821d19f605d490a9357024a357c5358d4685ab02a459c41f59ba6143428980c9017a030c6d58d1b19f6475c5dc8d8b043a4d7a054c2bd1ba607d482b80a9019202f46d582551a350af61c786de815302a41618d47024a2f2401586a10d864d12054c1f520ae08ec286851317e21b0c35982bd1b56095468d80a5015233ec1fd83ff23ae37446c582d503d2376a15ec2bd066a371a0e4c6bf17e207222fdc38f0bea18042fd850f0bde37541ca930b17551b7e286850f222642fa0e4cd9d0dbe17d42bd850d0a262fac15f86831bba4d546ed81e317e607240d18d8b03f60704995868897e7371c2fa857b0d060c6c5334beb8d7e2faa4afc4750a1e144423c847d1baa257c6e84bf185862fae9a28d4697d300f40f1869a979300f401d8d9d0586351a163c1c705a20b1a5e3c03d1b164d1c0d1910c977f14fc6ed4397871e2d741cb8bbd9572374215ac6010bde0ad49034bb980f64b325daca91043a05cc0484bb180ea143c288938d2742374c1fd840727a237425d5d0dd1ba12e9e1a28d74974302e40628d16973714fc29e868496ab2d54022857b0b060c9484b8b558c022d525ccc0330a26144404180e9004d2d8e5b18d76972b2e541d183a11bd12e568f78df696f7143428892fe96d3051c7fe4b639ade14ac6c04b5d873a0e8c6ea4b5596aa46ca5acc1ff28392aae5558d8096ab055c0ad903896a7143428783b522252d4617a8966969b0edc57e4b2382722ad257ec2010b312a46286851315212b7691992fc844b08946784adb844235c256cc5830aea08da569ccef1ae2088c6b64acf9a5a2b2e0ba8cee958305dc1674abf876e166255dcdb11b2e088c68143eb87d60da255cc50f0a22121c1c44ab58bea180428785130592094c9044aaba62235b2554c0af083d2a5e6ef8dd107b633f2533c68d0a1a143c2a98a67152e382a54ec50d0a224eca16ac50f0a220b5254bc50f152e151c29e8cdc952f14342878ccb19a52a562e68db6952307e40e042c78bea18041634a899b024d946b84a67a6aa1a342868ccf0a1e299c66c42c7858e05fc1654a839b2e145c6eb4a6f8b0214342ba8511075a0fe61fc836c94d703bc9b44a678d0a14fc7054a55a63a3692526c5970362313223fc0d928850bc61d99094853b434c190907503ea048431d829721622734526814b053a056c0ab8a5508fd0a7619090750286052c4e690d303ea18ec14b90b102420bc414e811f0436295252ec1b10b2d295631d81d7285e2e62526c9cd21a60c8483a81f50c760a5c85882dd0042461214ed1b3053a076a520c0ab281e036c0c949e98ae64fb24eecd091a8205bc6c149cd864241d486981f5052e017c16e802114e927161348273102d239e31284e50c1a2e7c1f192a691cb2e7c32148cf88ae453a466c59b0c12150c95290ec917f39ac2038f76910f182456648859f163df41ff8e6e90ff18cc22d881c8ceb0f4433a487d8b8e0f1c211486780ae016c25d47a380b6015c25943798b760de22ecc5c10c6214e21ebd0710c6e4eba145c6090b1e16bc312828b06660cd4945428b8c12163c2d7862525ba502c14587b287ab0f547ed83d6867f0cfc27484ef192d0cfe63a84e518d506a619f81a90bb2219c0af887d09d222d445b87a290fb233446787a290cf23cc47894c090cb189c92e45d98bb2419240ec043008e125a400c87f10fa009a3ebc30f0fb91eb614787a180420ad20d4c1a9294a2eda3c6c1b908d51e2631d82990c0906a619f8bb9173a13a42758b8308b62d941e88fb7035207443158b771d1e2d4c342925d174e18742d08a54867f0cbc19f478789ee3b6a19fc33f0f0e258421f830715dd1e1e19f85f708b64e045c18b6509ce2e7219fc15f1fae17e4301833e8ecb10049064763808e4f023aec5a90ccd1d6e3468f8a8e2b1a3487546ff87f6139c21384431f01147e7da857d0a3d1bee8f392328d23472410a85c503b246a40c1826486eb0dd4029468593ba1a4434246f584d23c6a348c9dd064250041858a668d0b0bdc5da46758b8e108a332c3c7296118de1d383888c43194ca6184d2852b0084329845b0c660a5230fc62b0ce917960eb91f08bb7114c89d43d387a602bc21145b9865e4a4a2cec59328351666287850d0ab114c69d785312809165e2cb91e883fb07f40e0429d853a08641784597938a41341858a5c8b2b1a343324561a8820a448c3934321fd15363af924e8a9701f401345378ca651ca299c5e70bbe0c7437a90588a332e7c661849b1921131e0c78083032513168a88967061e2efa220c441260911be6078c0488d700843eb443f804249b42bd927c881b13ec7aa43b9a11a335a1abc62726f90cfea14868282a31a3c80940218c3e0ee401081510c3e10fc63342d587560e1a146c5b90a59092e3268f4e839f421c3b08797094642cc2ef90f083770a3484340218376092c19f81cf02a2))) (q (q (ReplayFast.packedGroup 6 0x378423e8d4c8487090c0018d2d1afa2b2c0d9c50d0a2201f41f89163013903be02180ef0365090e001822381d21f04036810483fb10042038dde83eb1444001850d06d90786357809083bf4ad40aa41c98bea17fc0218047092506de0209178835f0fb426f40cf8a1a143c65840c181ce40e2054c50d0a1e25ca00dc2a11fc100161f693f48007375c00280031a66006c046c3b326a5006e00d80051bb2000c6998dd509f235d4039c14127c5006e6ec80050036375404680031a6617d42ff86010bde01cc25e862127c233ec05d80a91a3502ee0208b98811b11d423b808d1ba102a66ec850f0a2202a49e98c07071a101c6e840a99bb20fec5d8874b09e9023628785110c6d01ce00d8dd5000a37640018d330bea17fc28685130272136c0398d470bf612449958cfb0076257c0958007114e268c6398a470e76023435081dd035e07046c5401b800a000c69985f50bfe18042f7814526ea188400d93e31ae9006e0018d3300e633ec0a283b3096611d49ba8d5f003602fc63480ba80e70fb426c401b82ca13641f68cfa800b37646e9801b018235d406380051abe01cc6a3895f02ce31a2039c003027234ca002c0c11aea006c6e98dd9000634cc01980e926ea375409a800501521cdc35686bd019e010c53590391a3601cc9c640cf9baa04d40888d468183006c6e98dd9000634cc2fa857b0b0217fc28785110282068403480cd0182346c20f8d5f08020e1c0bb8dd1092e351c23e8c068037374c6ec80031a6617d42ff86010bde13ec27b8d751baa4dd400d40c1800634cc2fa85ff0c0217bc0a6801b8c4216042ba924509b6136400d932b07ee459c04d40bb8272351a054cdd31bb2000c699839f000e257c00280e71a8d001e2568b9f095d00166ec80031a6600cc2bd85810a1e144423a895f08ee351c6e88043071a2aa481c4003815236ec0038dab174e000c67d80d315b9000e0548005000605a46af816f1aea17d43009318800f0014001800719f605bc6ba800b81b22b72003c0a91b76002c16380071b39002e002800302e235d2003c0d5015236ec287851304a6371c55a833b1aea04ec0d04005815236ec07b81eb03ce36ac15a8d8a800702ec6e980a91b7604bc0018d4701c2030407d800501922ad46d5400581c200ec6e980a91b7604bc015850f0a221adc35d86bd0d420e3c1c98dd124360e22001c0bb1ba602a46dd812f01ee00ac300850f0bde033c00186ef0d7607240028d1b00721a6c36b80071b160adc15480fb001606dc4a382d726aa2efa0d9c5130a2200c42a540078176374c0e4802b019e02a46dd812f000a346c01c869b2152000c35d804301ee15ec2c1850d0a26144401a82b51b5606cc15080fb01be001c07180271abe01f467d8091043a07f47fa8ddb1b3a097c2e68243125d06ce05480f7056a36ac01c8dbb025e00ac28685130576070c0e28d9d1bb6087413a400580061aec02180a91b7604bc0028d8b006a29ac6af80e3054e03ea002c0030d76077c6d580bb1ba607240678043015236ec097802b05524dec07d8d5f000a002c535869b00621b5c67d82230365077e0548dbb01ee0ad46c5937b0306357a0e4c0bd018e346c0be8d74800702ec6e986db0006032405e81f51b56346c6ce818183e6037612a9056800702ec6e980cf015236ec097802b0d4200fc01e80391ba2367468d800300de0ea41d590571baa376c12a863d1b5617343424003805602ec6e980cf015236ec09786a10072346c01f8dd100061aac390850f0a220e1c55c83fb1baa376427b843b086e0f6406e8091273e33ea06ec0391a3600f46ce821d04e609bc6d540cf871e0e7c1c98bbd1ba9030605482a71b7502ee05d8d7501b62b7205dc0a9068236ea054c0c11b5602ec05480db2465030605480dd019e03049198d7481830304054816f19f64f846eb40cf8182072435c80f70c02143428985ef019e33ec018807d23ae362c15c82ab03c235d409680fb01be038481c80431a8d033e05481c92152077c0c08d1b00ea033c048418183be06040548b531bb603040e486b900821b7c0418d8b03d205e46ba812d242a03ec10e80df01c240e46a390bb072e09bc11d8bc71b39077e0ef80c0830303040c081df817e02dc6ba81791a3506061508cb31b1602a45a98ddb03d2072485481810122001c6ec90791792072435c802b0246052c09e814701fa37545ae8d471aea13e44af84a5278d060605480cf843a2d62060c1df030235d40e490a91abe033c67d8169018236ac07180a90d7215ec2c080fb009204c409293b526ae37546a383d9043a0ecc9c78ab9084602c423f41df839242a46af80cf19f605a4060827b1b55030606081df26ad09ee0c08d75054207860a390788303357c0678cfb01520724854879b043a077c5ac8daa819f033c05480d72465033e6af80e303921ae46ba9321025a03ec1508cb30556362a054c0cf1b5602a405dc3431ae902a691980cf1b5602a46ce80bb03921b5c0fa90a90bea180406980cd19f6346c0ef8075012205a45608d5e817702a46ce80cf1b5607840e486d703ea00f415e802b02f6357c0bf81811a8e346c09291710175077e2868513043a088c9028d8a819f033c5b48d74819f033c68d827b19f601d40e486d7015236740fa803d057a374c854802b025a2ed40b78d8b278a077c34f86d10d62) (ReplayFast.packedGroup 6 0x1a6c02990a90e4610dc6ef8cff05aa124c6b1816f01264f140008d2108f629ac6a542d582ca4ea212fc02b005a00a412f8ce8856b12cc161930c813b02d4163934100f6027201fc0030a1a0e9400d800300722dec6f780c7266604d45ca8de7007e07b4683802904464c920f6c003269200e20f3c0030072079c16a850d0a220db41f883f919ed079e2fa85830c0214342ba850f0a2607740f381ed03de07a40f18da71b12366c0e082b502723fca0f3cdc503d6079c6d98d9916460ad216ac01b06d6000c01c8b7b172a0b54111801b017e000c28685110f820db41d2806900de0f646f3803f0f6e4bc410e82828447006c001816f02ca34fc1118d6a85ab006c00183f905aa05bc0b28d310446357216ac00300722dec1fc8dbf05ae006c05f802906d62e5416a8dbd007e487c38f850d0a221f041b6806900de0f643db843d043a09cc1418da6892734dc9098d6287f30d0400d42d78036000c01c8b7b1be90af616a80028073000c65a803884eb4cd46c28d8d08f60b0c6a2425f99e24cd467b4039800614342888575007216041fc409583de07a46df93351b2100e600d800304be00e40638dea807302546ff82bd0a1a000c2ff8039074a006c9ae825f012a2e5498185f51be634ec6f1802b007e15046b380ef092609d416b45418a1a000c01c83a51bc600fc69d802b1be6097c6f582bd00364d7498185412486487c9ea81e31b860b0c6d142d78a1a143c4d382d7134915066a7827518d10af601c82bd00350b5e2a0853f278d0af60b88d3a80730af4909801b0c6e025499b82d7266a000c12f809500364c0c97c80388183010c06040398006097c5ca801b006e144c2888df70a9604d402180e70072009c03d8d2685af000c12f8095172a006c98180370a1a143c289851106d61a742fd92f90086039c6b5802700f6349c16b80390476475c6d981f114a91a7600d863782ce359a2fdd33725f2152e00d80030a1e354c06e8c6908ea31ea15ec2bd000513d606280bf19e912ce01f803d1b3d129613a8de286d704d40998dc0807300e400d80030a1e0b5c0cf823b0d9a1b4c35691f507f63ffc1b486a1005a36449c58d8c86d3077482b8d8485af52349b742c7818e4d320fec1b1161904be2bd858108324cc206ecd6b1bde354ca2f8df726da379a061c50f166a0b5c5cd85471679006e00182c70035025654e800280ef039492b401b83fa000c28685111a224ecc65a8d8101ba35b40f4802d008200dc6bc83a1025e4bbc6bd80c31ae20da406480770db245f46a180e7207201ec56982c31ade006c8ec4077817635543548d7d0a1a144499d836d19de0f6403b8094818714446bc836b018633bc286933b1af911fe18c81d086d703740c0812f1ade00f46c08d79074235b40f4802d06d61a743718d6f1b0207a428683a516c647b21b5d2ef1af604ac9b1412f9b0235e41d08d2d06d633bc061847f094a04bc0988d73295235ea252c0dd1ada06046b7803d1b0207a401680370a1a144434d90a9094a355421d93b4894b06046b780410a2614440418a6b004e350c06f946288ff0dac6c080dd0b0614342ba850f15122b4c1198a631736299221dc3d906d90fae0c382ce86d74e7c1f88d7c86d335cc6c0863d06d103766c080dd1ae607bc65a8d7907421434289851125de35ec09b863d06d20ad48eb8a91017633bc10e836d074a355406183d91aee05b401f87b686d32a2434240dd9b0232d46bc850d0a2607ec659933503820a8469692ef1af604c46be80dd07e24e7a06ec02b043a0e842c1857519de08d40618175242a2fa406e8d6e85af143c59f8b348487033c2cb41fd8006143c12183fb1ffe1f041d681fc858f48c43e042bb824a4702121c2430576000c65a850d0a22000c9d980a30af6160416a841d1bce143428782c68577090c05180030af61604286850f06de0aec54e8cb5083a37bc163c987058e261215dc36f0486028c2bd8581084a107415d80030a1a14449d9850f130e14344c28d81058f14fc4c542bb8b020dbc2bd80a3084a1074121800305760b1c9778dfd06de17d42ff8df3091a11dc4bf42c78a1a14441f8923106d10aee121800306de16042bd80a3084a10742fa85ff0a1a14441b692ef12fa0f64246897f057612744c542bba41a340213acdf308f6353a121c003048609d415d93491af90aee6aa816d19dd09d61218003057609d43e080691a5d0afe7058a951be109d600180a304ea0b5415f836b0b022dec2bd841d058e0b5a1cbc05703410b1e0018b7b25de0e5c0b48d0119fe0b1c682439780062dec9778d371a7a34e4163c3ff058d0dae16a92ef0bea17fc24642d799fa05a469a42d58a1a0e9215fc00304ea2dec6b180a31ac20ffc15f42c788ee13dc60342bf9ac216040018b7b0af610746b192ef1aca17d42ff82bf091a35a423b8c06857f13dc6b442bb8146000c2bd85810a1e097c15d841f1ffd0aee12182ba857b01b43e042bb8006097c15d850d0a220af4977933b1ace0afc1ec81f4857f0b1c6ef8de1057e1c749c442c79bd64e2c35a8723271237ca15fc0bd23e90af62868511267637f215dc25f0a1e0fec7ff81fc84bf143428883ad07d5090e12f824284f737f46f1847d1a9d09d653787c084df1a9c60841fd83fa37b41ff8de484bf1434001851124620daa12acd5104aa11dc23c8d4884ab)) (q (ReplayFast.packedGroup 6 0x258c4ad805312ce13a40108937009e255204bc963012e256c029896709d6008449b862506f21ec43a68fac812f258c5cf895480a725840298962812b46740e840538bd6014c4a98955012a257430e8150812b2e7c010893705a6256c30385ef0bda16342a38305039e191448089510f2e49243af85211239014e4aa8021126e0b4c4ad8607173e014c4ae861d21e5014e2c6854728924f5a027c62505a650943c78fa90e5e133c83f911f123a204c0e8404d809e01344b18955173e196c30e895d012a3e52027c499009a196c4b189550c3a257430385eb12b6014c4b3804f012b151c4b0404f809e0252029d13f202607444b0835712a5013e2728f9a809b196c4b189550c3a257430385f10bd614ec029804f12ce18940268499076e256c9fc806b027e18fc0e78559092e1e3c4a883831f5213544a98ba312b1013630e865b0a76014c027896712c625544ae80210c0e17c42f5848d09220e947f081b1009a02560e7895909aa2542029c65b12c6255430e895d0c0e255c228849d21e2254426a895b04fe25642708f92809f44fc2a9404d89ca3dc2025c4df189e136a024c0491ed20ffc7b34049880e10047b2401b8062144c28881b68007013400080bf0172000c00d934119ce00e40c08d0719e6013c67e83490a560124675804b19da0394029837708424c3a029c04f19fa11f4682404b8002013c67e8349017633a4682847d0e021e12024c0bf0036000c9a080391a0e02e4673818119e6013c67e852b00960104535804880970004286850f006a012c4694049803602fc00180b919ce060467993410072341c0278cfd0a56160c300850f19da0bbc0e882e10091012e28b8cf08093062467c401b8006031c00d82c7008206046d0804900a6012c0c483371b91014e289850d23ae36449738d3726be08749f3404b818e006c00180010a2614348eb8d910096145c6f782c703020104018807b207202d42fa85ff0c0203d41678201006217d42ff850f0a22095c09793b11fd205142484049818e006c28980030a1a475c6c882c7008200c403d903901be012436a86db0d76014c9208d4a80a700c404a404b818e144c001850d23ae006c6c882c703023684020803100f640e406f804900961b5436d86bb00a6352c04ac0ef018234ac69b82ab01f5014e02492408097068c02581b5043a4b3200dc513000614348eb80b90002143c01c801b1a4e344c28b80951a3a02740298d23018a011412980dd0586346404b863d183e0dc40908c7c81bb348c68e8197000234341af8d0b25ce062a062c0b90036014c04a8d1d0002000c01c8d270a2614348eb8d130a2e02d468a852b012e07fc2bd85831a522d64140932b04ca0cb434340979a46349c286850f1a3218f466340538172006c04a8d1d0002000c01c8d270a2614348eb8d130a2e00c405a850f0766031404b8d150a56235402940c58766027400080b90036025468e8349000600e469385130a1a475c6898031016a010c09f807103e6345429580c50e0651941ec92ec818b068c02581cc813b006c04a857b0b02108a04bc04500a5025605c801b074e48e46924053a1262ad2027c413009d006e00d85f501de000c300818107d5013e287851127a1006e03d801b00a606240274053a696353a027c07b008200c481c81970236063a01cc3b515f9006e001807b008200c481c85130a1a475c06f934b003500ae1a483728037000c0c08049009602d46cb8da30346006c059823b0dc2043200dc10b0092013400083fb082609ec6f1810f06921b0c3868372800703140638ba109ea36bc03d934b1b61000600192ef0006143428893b3000600e428685112676006c0158001265a4be2000c02b0002013c02581dd03ce000c01c8b7b0036143428993331a7e014c65981c1054208740b881ed1a0e48549df40538096006c0018d8506d2366411d81e5058636cc6a98181268a349c36190af0d6635ac05281b31a0d00ae00081e7000600e45bd801b0a1a144499d933502860e946c29213058600ac02993331a0e088c06e4053a66a3614161804b03d2025467882751a8a355c27e803f82ca31a2015cdf703d23652000c1e7000600e45bd8b950036143428880011bd200ac99d81431a02484c6b293bb02723532015c001057a378401f801b000600e45bd8de9018e37dc286851126ba34e4015921f0da20db41f8836b1a0100fe001850d074a079c16881ed04be0004680801b000600e45bd8de9018e2e5415a81f507b21f0401f8d6527760b546a686a90d3e04e49ae403f800600e45bd8b95000207b468081e705a2097c15a81f507b2006c6f480c70a1a144c036806f24264d74994869b02de42a404b821d0382089c6ca400185ae000c28685110876000c01c8b7b0036027401c800316f62e540f3803f057a000415a801b026a0b4421b84b304be0fe434d805321521c8c16a843d1a6a4d0c6b0443d96f6150499a81430f82124c909806900de10f41ff8d571a1e17346ad828303020a0410e8d59047615122a0cd3707fa34f21fcc2b5003604d4168825f00a61c8c1fc44b3a692000a21bc03900062dec5ca81e7057a0ad400d81350a1a144401580530d3e1c8c368836b26760fe60018b7b19fe33f49c98d0486d7006c0b7819e80030ad400d813505a2000c5bd80370a1a14443e0836d00b601b41f8934104be) (ReplayFast.packedGroup 6 0x16ac10782810465079e129831b0fae09840f3889b03ca4b720f3c1e704ae097a0f3c30903cd095e3eb91210f3e3ea496e90230c5a095a130c6090c26226a129c25f0fae0044403880b22421e7c7d48261204618b412942618fae0044403825f0cae19a402f805d00620184031831504c2452414087eb0f7609cc04786871c75098600888190c4a200c403880b22421e943a6825f1f5a1274129425f8022098440390c30fae004440591210f3e3ea412f426185f2098418d87d7107a44843cf8fa90f4e1d7c309858f20be408c0e8862d108209c426690770a76467441c4261906e0bfc0f3425fa5ba206212ec011100a0bcc4014257939a22e2129c9cd101907d63b981e5a0063e9a0ddc7b30ebe496a0dac7ff018a1fe20c9c035006e168c29340f98b5e174204ec0c103c900460fa81b504a6064c04e80f90c4a017c02e806100c6004417c91450fde52cc3fa41b584a6027407c806100c606d412b85ab0b4a218446b855d037614fc90e88de84af082c9ad41b584164d6c0c9809d01f2182403080630b4a15742048193013a03e40da828a84a703e404e8193006a00dc3f88897051614ec2a3948f112503e604e80f9061a1ff207cc09d113600c401a820b01f24484961886281f30274342858f032616bc105805f00ba018403187a70f3e1d7c7d4801120fe2ebc470831504b90276018803501f207d404e886304ae1ff204ec1f504a6030412f80c5013a1fc43fc826103ea1fea130c19300be0174030806300220a8a12fc09d0fd9095e10592c284a70c7c42a82f3018220ca0fac30503e9088e060883083eb030417a831f103d07b67d481b283d3030441641e78182208207cc1e701f207a418f883c83d30bdc3e640f980c2017c02e8063002203140198037097603040f488d90fc220c41ac80f91d1507a60628033006200dc5cf81e903da3a2470d8359011e02743fc41ed818a00c401b80f9105a0d640ba8e4083d3031402f805d006600d401b806100c61f643de83591d120aac78141e7913a079c24c806100be01740318011032619a401980370d0e3dc20f3c1e900c2017c02e80630022227447a860d03ce064c3128035006e23b465c84550f62236c3a685a50d9618fa0f3c1e70ffd07a602f806311ea22741ec803109762e7c26f8e4483cf023c3f241e586220c0440f41cf905a151c41741cd807643e20dbcfbb1f460de20dac543243a234a0d9c4eb06f106760cc908b2905064e7ce831f0182215c1798834831702c49f2940482a318cc90140fb908a031442a40ef8c4e150c859409780ea02dc0f080a480233e7404b80710022228407d8011012e01c40a880ef112213bc44641818162172c195826104b6161c0ec83d681df02c41958015085603bc1c4415181f602c419581210342064a07dc011012e01c40c09219012e01c400a832b0316048407d900d070e143c0a8921c83170604008809700e221ac279888c8303004404b80711f3a22820a8c0df273504be30b90f081f718ec16482c50c0607641c384968023004404b807102420cac07d80b125f6064a07dc0110976037631d81210922117430194788023025c038801101ba04bc00a8f9d01f621a427784f310be216c2158181071103ee04b8071002203740978f9d02a203ec27484f310e90546195809700e2005405883c702a104be7ce885d025e06062ae921c825f005409783c707ad04be461886f09d622a206ec011012e01c401a803701ba21742d185230ab6168ca6e8035006e1bb419582dd1765037604b8071002203742748a5c81bb00d401b8f9d10d2168ca6e852311ee03742ad40fb9112139c46840dd8be60cac7cf8bb323520dbca7940118656025c0388015272e004407d812f01ba02c41e8815187ae03be0ec80ee81bb00547ce93f701ba230c43788b1116a031445e85bb0852233445c40dd802a0e149fb83d900663e7406e888911d20dc422388f102a210a47468469096e3dca06ec0c50026005427988791106200430980dd22421e94317828518f20c6441c412f9f3a04bc0ce88c2825f3e740d9812f119103ee04b80711f3a03ec0c0818b033a06ce27484ef118d067645184e51151062e04b807101f600541c4842b031622b41ac88b1115a21bc1ec8037088e155c45a84291749062e7ce809700e203ec0c084f310ee0d6443c8037031611dc25b88810ab214fc7b6418b833a22020c0c0150712230c47488dd06b204bc464842b11120dc40a8c88907b200dc22388f108523d92097c4e111a103ee195801503b24fdc05880efa80a096c105828281bf18ec010828f0a6d03762c7905e818b1874a0f40c180420a3c53a409d841616a49ad40979f3a010402380970182222c7ee832b013903060238f9d012e011419592c1202e231427688cb02be1fa417b88588177011402186030bee0b3a04ec0450082161c2be8264812f025c04e832b258202ec43884ef10e6057c3e582f7107502ee27984f1114a057c3e882f7108502760238045008618ec24b860306560b3a04bc047008a01042e593e5265d014e8e680212729013e52e8994809b25844ad805312ce258c31285af013a07442a1804d0cda1ec43a690b312a901364b1809d03a2150c02989670b5e256c0278957012e254c30384e512b23f0c02689650b1e2b3432c84f7254902760278957012e254c2f88118809f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x932097c519025e3202207c0ab01462f8c2e191f1038e14ec0c08425081e0f4c1028c8d049b09c42d9824d205217521e9ca670b1248fc2d385ab19260c3452741818c72170c29c818083af138c27284e1087618e421e85c30a72018455b8181a0ba0e0c09081d707a60d6424b40618c72170c29c921d1f3e07643a0837f0656060405894050546107c1058060887b138c2728c0f11162a7c19581211f3e07642e291a907020fac0568ae888772b5464388eb010a30a221bc64b28d900a62c98028882b51bc89942f182b6009a114c45308e100a6014802d0451003e00782f08813003c5aa4295801e0a521fcc00f0ec50f5600783d487d7003c25343b7801e306a1d2c00f15890e46007942e8713003c95f4387801e427a1c2c00f27b10dde00793da86db003c7bc436b801e4baa08ec00f02390da6007861886bf003c8f14359801e43621abc00f20910d16007877e865b003c8304311801e412a180c00f1fd90bfe0078fe8804f003c0134071801e01c215cc5bd05710bf671b8f2507b63c72170c6510cfd0216007808485af0d4c232835108310b562dd862d09ce19b47d1884a825317242e081da821b04a408642c787b21bfa00ac39f00290af632585da857318b43bb42b78c262eb2130c58d04c10ad632a915a8567144c3c442ab8b7a14ca154c3c708810a8e2e5841482ab038c0aa402b872200aa052c0b70149047e14d811e850f0084159427b80420ae213ac0211f9d09ae31392ae84c316b450f425f973e30ca12bc60b1d71094e305940c84970084946423da71a13eca464009824a038423e80092645005627b8014846f32e4865925e844709c47634133826a04cc32141e988f639b20f3cea307fe3a920e7c04700823ba472883ff1dc506d6a4d90030f5105560b59360821f008415b40c580f202e435b86b90d5a1b1c36791f502aa138c0cf40c1a15a001a059c9d113ce277c9f4893280131acc38680a700120dca04ec2c523260b22031c5b1085a150c07792890ba9018600785551fc5017e05885cb2179017605f82d480a7051402940498b1a18a424f9366806f18a424f91ae804710bc87a84e120761d3c8d0401f803e008c0b04035806a3b8419c8ed8806b0d1479f40338256043a018c42f08522d7a00ac13108f2001c8528784802315cc2bf8236801f0304008805d00c20a040da80c500be003c00a87fb138a0b740188684801f003c008805d00c20a040da80c500be09c418482dd11ea00c6169868f1e210056008805d00c2079a007c011001e07a40da80c51036205c40488070c2a16c418682570fd5004e72c8f1904923c12007c1e9001e03140e78882801f02749378011001e205c21485b1102a0314008881b119a2062007c033006a0c54009805d00c607a41ec8447013a003c00880b30062005401b86a5070e01241ed8e1107fa383a009c315013a07a40088013002a0184031840107fe092435281db070e3c2a01ac03500660314476809d036a00c401b82ff109e088c20083291c7e0f6c7a94223801e017400881e90166088c194809c844700c401b8e5d07b63832019c0c5006a23b42cd81b50c2a191c2df805d00c607a41ec8447013a003c00880b300c200cc68f90ed0f4e1e7c914824b0502213c72b8323047a397a019c035018a23b42cd81b50c2a191c02e806303d20f642238033048a091c1118ac70f3e1962111c01100ba01841408dac80670314476805d00c607a41ec8447013a06d402f803300620bfc42783290fba38f4743816f03423b6a01ac05d00c607a41ec8447013a003c00880b3006a10a41118d8f1b26394c129832f1e01094e2c88245048e41dc56387788447088c008805d0066018414082711d01088e0da801100ba01841548223050209c4786422380be018416e41e9a552027604e80c511f2073e18481b5813a20d4954882f0022200c06288330b1e208c415842d29be1dec34a949b1049064e31a83232169031606286570022017c02e8031006a018403180c10aba0a0416e822f03261ff40da87eb0fda1fec16982710a8e3c3a0c9c0c103260c14418419380c2018c062855d0022017414080c1138a064c18281ce832700c401a8efd044e38e2024c0491cca399c1fe8e6281f7163428b8520813b027407d80c104bd03ee04e801100ba01841408253006a411c3fd8305018220ba04ec22300220174030828104a603140c9809d006a4fa413080fb208e1fe418281e884c3064c11193e904a6031417981e88447094c008805d00c20a0401a826110a6411c3fe830504450986179822284bf213c41782fd0fb9094e04e88ed032609c4129425d82d23aea129c09d11ea0974a2887ff0c4a027447681930b7a4fa418284cf11b620cc3d980210ebe094a12ec01100ba01841404253806a00dca6e85250b1650520c9c0c10325079e1409450832700444018193060a1faa0c9c01100ba0184140809d103600d4823825c813b079c04e819304a6004418687ea8327030412f83110fae163c2d7825f04d6079c0c9809d1f4e1e9c3af85d3084a00c401b826110520f2c1fb8579295d0986412809d050e2734413425f83ce027412983090fd9027604e80c104be42843f7425f83ce064c3eb85af04af16ac2c78031006a00dc117945304ce0fdc212902f1f4d064e30386130c22064c449425380220174018803500c2) (ReplayFast.packedGroup 6 0xdd20b7c16f1c751bde48b8901061a2592379cecf06763c42377c16f1c551bb68e9830b13f1185e30b8ecf06823c42370cef702ce3b022e6ce3b1c9a173472140f58bf203d236fce851d3a173474846db88723cf236cc5c923151b5613893ce8da73a140b18eba8d973bec76746bb8d7605c40b98e168d7738b40ba8e768d6f0bdc187830b14311ad690e865887eb15d42c083f48bcb4b2414f85e48d57194419480868d4f0ddc3d045bb9cf205d4717459b8b76166c5838e708d4305c40b98e188d3f052c98d84b88d3b38bc0b68eac8cff15dc8b545738ae61e4a32dca3313c512ce25984b7085a25a232cd31525ed191e2c6860b252a46ba30fc2730c3d18de7ce832f0c6d1916a7585d28c8348aca0e463f800208bc67a8db3093a361a31bc6350139133627d84fd1e5d11ee23d84cc8563011403841f983f207fc15845d78082032c03845d58bae157c2ea462f84e609c44f8461f84e227d230cc27304e227aa30bc343238d145e27484e11379144628b8510890f121c09f84b88c2b00bc37b4611a3d63814329864f09b5181e2ba858107ed0ffe1ff938b248e00aa2fdce3102da3aba2f6c4f71f21179681b80268bb7114c473424788a6091a2ddc1731c2516968e9893705ea23fa2cdc16b02da38520b2c16502c63882004c40700110ff61c983fd0011161e72d83ff1e411616442840107fa39a212ec25d1c7515f6271849f0e7e520a2b6c4e513410d1e32682090b664d44a6f424d849a0d1a2b4c4572212520a204c27313d90ad620482b487bb16443af871707ba4aec2e745658042143c31c9216801f0104007412b9f3a1a3203bc0e5073e01dc5cf812a876b0ed42254559a2663e8c0d9455789361ea42748fd88a4719a42a585228aa3109c51845238a4629422a7c9a309de26c22a5c54b09ca13a4522454b94ae138452744a7885e129a2a4cb8909c22e5a2a2c4c702c1150676c8f4d09fa3d1a20ec3c70b86107229cd2c1032a063c06680708a6f1d3c28045338a7649da0fbc04503ee01c2293d0e909b114960ba81731cf9148e2778a46884715dc2b98041008e108a28bc51709ca13a458b4517964213bc58c451196662ca42708b1e89eb13bc278897e899b15247c544b7885e109c4c444b3938625c42148982894f10a4517449d844e145c21e40318062469c5ce403180622d3c2168b4689273aec75f85cd1d8911ee27d84f91f0509be607826e88e3053c123446f927a023c4fd426f84de11bc64d444780420a447de443d888e2844190843c88cf10bc8e744658332455221ec43d1422111e17b890e888318b489a443d852e4b241768275121e0c1c501443b88b60b82209c02114b10676276842d03390a7e14f815705d9103e30688e487af182c382874d0a3619040d682d1050d0f4e5cf94fe86ff4ab43a9437b8b2210bc2eb435780da4582196c591085e4c220eac3d70656161c19681d5280907960f287a886a713a47d4854e8237076408d434f83fe07ec117412b825612bc852803285fb1894272866c836f13ac0db411988b6046216bc3bf0e5504ce06386430c7e04cc84c424d8ace15945bf424781e6139489840ab8c5618b431280aa83c30a3c14341d7828a4eaa0e9c0b7291a029208dc5c323e20dfc058832b04ca085c10983eb004e046ca3c412f83f20a1a068c3a708260342079c7b509ca19c43ab85bd0c5a1a6407991b1025e13948d881d3184a2b444718085190504be0eb81e1029e262c4d58741126103ce07984e50f6a46c409784e523621a6433887570c5a16f40eb81e1950e2e143a08b6683af16f418f829d156504be07984e50f6a466c272812f03a716d430f412f83a20c7c56840f389ca1ed4379856909ca1ed43ab40ab853a320a045c08b24de022c27184e125523e7431a84bd18122a6443d832f24da0a74090857b03a2308c18b827105f2309c1798b05051e28047fc906308be0b640ed801d015605844c39225029e3ada045c4e501161384643829d03a20bdc4ed408b811613942718c0f053a2dac17b898e8157048414e84c7031e007c0b083eb08be119a045c1d709ca138c270812f0302508411d818117c23234217859129be1dec38994a101160efc1ee835504e216cc079837b0c72170c3258a4f0156113412681d30a6a08041a940ab949e2f84646842f0b22537c3bd87132942022c1df864b016a02ac123923b01b21a347358eeb274601d40cc81e0848f02ac6468591085e537c3bd82710b660b5c6da8e5b0ee208241238b8906423c6a16bc68b0b5208d410791f8849b11341408f2b05fa36b434587710cba4962097c1d709ca299c0c084e101e60dec2e1834f049a293c2d5812e849b13842729420820304043d0412f9fe247e2079cbe30b8647c40e3853b0302323407983c70552108c20c80a3084a093409782090caa2e22097c4250a760f4c102824c81e7060461f8181191a2f8421780f317c6170c8f881f70a76179431c853908a60b5c055923f06ae01c42a8812e86af323411d91b504e20d4e3468f2a85af2f8464681f70476108c20d8585065a0ed408d9271089a181c06d8a41031a0c54190814d0ada2e22079c5c30bca2f8c0c086390a7212f4079842308360d5c1a983c7076a046c9ee818c81e706042e185fd17c647c40e3853b0146103c16b841901e6161c1e3906d17c22e241048c8d085e)) (q (ReplayFast.packedGroup 6 0x4760fe8ea881eb0d6408e80f5004d18de31d863683574d643a581aa8d3b0c1c17b8dcb0d3a2bd2292c52509f613dc71881751cf516ee09085bb031d1a762728ae68c6f04848ef90188b77048419592a088cf1a842dd41fd82d639da08ac69d02ce05cc713410983fa165a083c109020e473408a445d85ee1bb21bfc2ad25520cbc09094ed08ba0dfca43445d865e1a9495481210c6601a4033845d201218da1bfd2e50df618da1a9c27f1de50ab6183835303aa066417b87ef2926119c57293cd15e22bbc1568ae315be18a421794e708a2141c1bf8aea8fdf0bdc0ea830706a64aa47df8aef15ca2b840ce8ae68dab1a3c7c34511888a4f8a1a9c3530daa1444183835310411446187862d06a6075418387ef0a222c9c22b83e30e9e201c24a4821861e2c723f7d29106a6174e183846785ee0c3c579435386a607521cbc055072d023e16e808f245d0d4e0cc8467060e20842888b2906a62c543f7907329fd119e1a9830708ce0c2c82689fc88cf208418385110c5a119c592845707c61d3c24a849b161d119e410830706a6174c23390730fc1119e0cc8a730636119a2e9c821060e174c1a948238b4e0ad22e9c3250f521ecc3af85af280247240a687e113fe09cc2c992650ba62bec21685a7056a2c0a322c2730b26191237ac27d0de9208694883528f271a347f24503885a140c3a8874f20a61e4a1a9c353060e0bdc572435786ae4f8a1a9c82106a606641838af5162a1fbc2888fa1165120861a984e9060e20821a9c68d03320d4c881830716862c543f78b01085e141c3a9872921f63f9459d43538d1a0664881830706a5191632285029043066431682f715ce2b8c22b849b0a6f0f8c29b4467a2aa2c2a1a9c4e908ce126c8aa850106321d3c1a98aee88cf2c3c57c84e908ce1ea240fc81f178610bc605481f885a46f240dc4e7085a468240cc42d0aad118e974810708c63f2a406c49b101915f6216857c83cb18240f247238b1a1c8a40bd43302ce05cc712433986723cea3acc26914911cfe18d9081200242e237ac31b0de91b56187830716890db614b836c889316bc82084488c8f05c474d462ba6ea3aea00fc01f250d0de62788ac90e8e1ed41bc45b78a8e191a296c50b0c55148e13885910e7d12c610483170da912162d68543292e14b40c5c1c706de062a1b6cf9f090a46a2176c759287d07560ea92a903aa0bb431a8b410b2e06c461a8c4727fe2ff46228aa30b6e150c3b4877d0a410bb60ea832f0d4a07560278a4d102e0db40ea943514ba30d46208aa30b7a41cc22441d583aa0db4010846d102e0db40af9441138e0c3c52f41d586da206440b829103aa50d4826852315ee0bb45238bd909622ab2176caf708ae206c0a682ed062a19c43d7905321c20c2c512481b889216f418589f28a470c2c29141d582be51040ea48198c4a165a242c10b09091f56a1682ce856b0f1c15a436d8faa413440b40bb81760db21c4c15f25820e2240bc2f7102d075652e830b1475046e08d81d4902f29745b848158362311a310c28f059d0dae2ff85f506d514962928e3302e2387a1b5c60106d61882409cbfb09463032303c00106aa181a406cc01093e2fea404c601152209ea16ec80905b90196036806508950d3e5bc849f16d90b765e584a317b90ab615684a309362c6a156cb09093e2c42117c34f045e0ab416e447b901a11ec405480d88f63bca405cef909ee3baa404c49f09362f4a403cb1309362c72377c343066e3c6a257c07d0ddd0e5623b8395095d129e51284a714b520160dc81e09007126c4d548019336127c4c842cd81ae4fd48a382cc8a934b642a447ff88ae0f048b247fd9e6a3cb427c8eca8f8312cc3e047fb9dee05cc72447f99dee05c474c47f78b4e53320ddc1bb175d1fd6034945a8fe3076416247ef962a126c58f47ed8042485a3f5c31f22151f962f18be50e151f862d78448836f128c0db45198a3230fc24f849b18c91bde1a083370fee190a35bc6b70ded1f663f087d909f213ec7bf47e19dda3bd427b8ee6888b01b422247dd841a009a3eccf8509fa3e3a3ebc3411e991f4677b8f9109f23e5a3e6c24317d918de93681210b8218da0b4cec31c9605a474d47c1896e25da126c4e508a609323dec14b20f10ce67b083391ea11eee31d8b308f6f0104023841a8f4b06644b5462b8c9218ac88c907e8f2b114c86294d68f273ea43ca46af87c61d3a20ed3c50d5e0292122c5552722420c25d42419cc209041228e5484bb09747424383870610723c4c59703622f3211ec079047905be0b78e848eff138c955477781ca4c3a3b1c0b9033d08f6063823c8e9707cc822403f817e00fa369c0d30da50a5643f829487bf16441ef473f8b6645ca351c60b0d450e9601083a48e6f036c22546f3a722483a01ac0350de63c6a395c72b0e6e263c27289808e6f138c27589bc8e5727244c184f113611c8e931851a8a97148c2a58a608e3f0cac96b456d92a20bcc49c44f58ada13d44c084f3134115b64d789bd09da263a2a7d023205a03e213cc27104e627ba13bc27904ee01c228bc54f1392145c4d7454f8a9e145c2b6471da4a2174a389c58d0b2610f2377c0e902c11b4e98992448b0b1b4c76740c98b0a22fc44240bd817a032472d4165a18e05943778e748e0305cc0b88e208dff0ddc13d4433a32a076a1bac42d0866) (ReplayFast.packedGroup 6 0xa8c83841bf8b5a373a0d7c62514d9048e309893c821308b49e44105a50a2552067c4e921cd030e2de873e8183128c57640a982421eea03ec45d0b49000e2d98002809713543fb4039886a0dd2017c1350181002e276856880070c5c80340018002002c9aa8dff0072000c95c868f00061434289932b25ca48840e0802e8003002c001800106aa01f41fa8073009501f6005800300024d546ff804b0da6340c03e83db00e637aa03ec00b00064b4c6b3816d0151000e001805700b612ec03e402f801600041aa8a830465000e0058d7d0006030c13f939122de11d401780710766143c286800b22de2afc6ff861f020900be000800b157e37fc1ce802f024605140a5813f1a76370c6a780e103de0732054c0a912f1030e005850f0a1a030c0828d7d1be613e46fe40c3a6aa002c6ff407d839216ec02380450086002c2878dff1b46378c25285e48097143c2868553001600046f98dff1a7611a42f740399c06002e01c800b00aa48cc8514039801616ec0238045008617d42ff850d0a1e20743d18255117622ac45788b30a7e4dac5b1400b8072002c9a7803900161804025932b152201f432f828680fb00e4025932b1522002c30082870072012c995800b028601f499e860709b10236095827c80971a3c9aa804a807300e42ba927880fb002c2c085ff09a500e6005807d00e600e41b5407d80724d5402586890b0615d411a8fbf0d6d012e005869d1b0602347048e0b1bf613e41214039801617fc973804a801700e400580390a1a01f499580c3021206fc31f82250c024cac06741098b3200e2061d32b0c02143428980d3273a48cc3d081c5054a16640618db31b3234fc6b5822102d6137203ec5830a1a15d403e823526aa06fc31f82250c02033e0df827b0036137203ec1af00fa1a3c2bd85f50a1a143c33d82bf263e299c342924b1c12382c067943d0a7e0c0c27281a9193d01f601c80d30bfe160c30086470f42070c9cc804a807301f424e8039055a08c49958a9110120424152850d0a1e25144a3894b11fe14fc1134109a6562024548850d0a1e197c3de8d7f020a4754084403980020d542fa857b0b0217fc2878b4d00722bf46bf86070756165c0d88c450f12123420c8a97186a0dc45fe449d80fa143428991d70c0209ec24e93e70bf6160c30082ef0b49127699581af0d1e1a7203ec5830a1a15d49aa807d046a06fc24e44dd8a1a10f428788ff122a244429f91d480fb4d5403e81bf265608c634786ec80fb4d5403e86010f4218e415285830aea08c400280c31b66381c6f78d991a7e088427d8171121901f69aa86ed00fa06fc995868e80fb4d542c186010aea08c431c827b000a01f417785fb25f2381c6f784fb23aa372a03ec07d09b91bb69aa869d035e277498f469d8f9a38246f884fb1b05197e9958b58844f36641138d068c8f1434287923300d2444a31cc5830aea08c400083550a1a18e20dfc6010a1a144c0df81c4893b18fc1a1849c8b3348c4972859889a7484c26945ef8a1a143c5ba85ee837f06fc3d046438632258a26ec583196613722f7c50d0a1e2e0226ed1e70f390dae30385ef06d61372119c5830a1a15d41198abb087908961108224850748d41414287850e3f8455a46399ada2aac56d843c893b2b64000850d093906fe00083550aea144c0fd81be8c3f37f46f584fb1af912766b68cef093a36022fec4e909d621c207fc46901fd06be0d7932b000917ee6958d5502d634b2226c05b00aa1132082ccb10b2d006600c8057020917c65cf8a7a83e33fe40f082c50c7207c22f2c52b1165174e5cf834e8b77016c02c859886ff0a3c7fc837f058915de31a8ff888c7037c26c437f8c72526408742f1901a204a156d32d159d0a663ea82c883b70b1496581da823f0e9c08f423989aa118a0d5c6ed0c3e39fa0b4d4b50cbd059634291ad1029047e1f692ec823b04740b381711ce5041e2fd817302ce38a2081c2f10bc9006e00d86fb020503d6312927f0c85006e0819115055a18ec090849106fe17c433182ad003601f4057c1210c760a74a0380f48037041c15681210c7616ec08f818d091e124400d8041270a4e7c2fe85ab015d03d6a5680f4820f0ab47f085f12421040e1568103020e05eca828636820f0ab40819231020e08e4a03410786fe040c98b82ad0ba6041c0b485b9053a1a72083c121244217ac2bb4103855a048431d810702060dfc3318107055a174c1bf816522061bcca034165820e0ab4090863b02060dfc2dc829d0d3a191a081c5f102061242083c2ad053a18ec09085d3031e063402081650b76117406585a9020e047c3a58299041a429c0d581a5046105961bf82ad020e05923f7c7ef225e3ad23f7c16702e638aa323c6471df1180e06393c285d7136c3fc415b8c0605ec0ad92c905d617e407a4603891e011c301474b831a01ec1af45d38ba60ab2380d3e10cc51bb60b8816b1d69198e3808e3502ea39fa30fc1671ce915de87486610cc613642bb8fb487ff0ffc79545f18be217f42fb85ff28fd09061208f1b1e0e092472d43ff9e42396c78f83ff1d75180e93384910bd6180c1b4409d8c760272292d3272019119e2928466882f187c342435f804e0d645f340f5891e011c1af40af86fa02bc20b820d01e917ae2f585f10921174e14e85d286ff0dfc34646a182da38ca0fec4f71d91))) (q (q (ReplayFast.packedGroup 6 0xe9c24340779d0a0054767812d029a1614a458015029a161403c8e8501c61b3436381530d9e42a41fd8ecf1e7608f42038f2b1e423cdc08f8e3b05f61e6a019ce8501c60054767812d029a161403c806d0d92054c01986bf0d720bcca454033802a00cc767406d802a3b3c033c6c10067049c8fb4015802a3cea015c01b05c500560538ea1005a0054799814900663aec072802b1cb60104066800f07f201c47958f21075e11f478f83990e1e1b14089402b802a3ccc0538ea1005611d423e8f210752426a015c0a300660054799802b07660ebc1d483fe8057029c75080331d7600547998149005a00ac03893df016a3cac20091f50d621b043c280e6805700cc0538ea11d76039402380551e42101c01586c300ce48cc788402b8d661c349d1938b005604ec71d40338b4a05e472d80331e56100405e80151e66029c750802d024a03841fe8f21008e0ea49dc8e3b23e64e8a019c17b1e3605e472d80151e6605240538ea1005a036c1d983f9056201c47908f0704b611f41249017101d00560538ea108f200cc75d817902f6396c03b8141028e3a143c280150d7e1b0c79590a90d6602940368e3a814b00b403a80b7274602941fd823b088a0f64049837f003501de0198ebb25a60432019c0a71d4211e403b8f2b014e3a8407280330d7e1ae406d923300e63c440aa8e8480ef11e427b8076821b05ec78d81791cb6029c7508479093200b474280e1002a3cac06d80d300e20ac429a8f0704b6092440740ff86e63caa035c3ed07e23cac3018f1e805b00b497283411d9d019e053810d1d4100b6035806700de3c4418081fb04063c1c77f8f3d03464b9476780ff02fa097479581df1e4200b41ec8f3707e23c7c36d834906ba1c0c37e86e30e0e072c9c3823b07f64cc42c3402d9e56080c0be81fb1dfe019c037806b06023c1c0ee8067241e3aec0168127025a179c750402d818e00b401e86930d5a4e2c2cc41df9e224b94767825d1e56031c10180ff02fa07ec77f802d00ce01bc03583011e0e00f40ee81df0d361b5c1ce834b1e7a3bfc78f93ef043a02821cecf1103f6080c07f8f371e7a0e741f88438873b3c4410180ff02fa07ec77f802d00ce01bc03583011e0e00f49728ecf04ba3cac06381dd03be1a6c36b93730542006c992837389f63cea0efc127026a077a12ec0ff00de160a0efcea125a23cca0becf3d07420e7409dcf2b25e63c7a07fd2e5026203fc79d41319c7605cc76740ff9e224b947678e3b017e07ec77f802d00ce01bc03583011e0e00f41018f3d03ba03fc8b78f3281ff04d41d184f9264903f608884791e75039e9a98e8481a73a141c783b3075a0e9c7998f1f29463c840988349080e11dc1b987090d7203f429f80fe814f05f472d813b0342039c74281771d76038c79d80d301b638ec12e8f2b014e1d9425e8f3707b21362073c0e72489029e0be8e5b017a01e420081df014d179e09c8e84847b04b40b1823c8bcb05cc71d45df87f23c822ddc3fd2726396c1ec939e8b4b4b4c7424599a73e396a2c4c0c701723cac0078e5a80db01b42c1d2391e6d079e0f38e4e8adf13f47a5447189f613e47a042e7829e11c407985df0bce1d1c9fe856f0ace0b9a232c31908c9091e18a82468b0319a411d86870de915ee8d58cbc8aeb150c29e8ba88a6b010c78443ab853a07520d8c597036207541d5829d16e10eae17b804e85ff17140ec853523e21fc410183ab068a051c17f80cd04b515a627594d70e8e140c19e80f2848f0534123453f8542006a287c50d12da006c287830b0a3a288229bc4530a5b139429b450d8a1a143e5ef830f12d914364b6801b0a1a2d2c194949309b24f2a286cbd903322f6c7ce8a8f062e09c4954832f0886207c76d92251e2513b68ed90b285c7247417182f912650b8e17189270a1a0084276846d123d13b620c893512520b8c493850d01be2494316891d063213a433887b10e520a3c93984ed1246114487d86f1125513b648e82f511f90b8e48e8419126a0c6449480f30e6a1cb427292730a1e2484491824708a60bcc17189250c5a13b2171c419126a24749398181125a0b8c296450f883224d4494891d063203cc3a3850e88333b54498892f1252106449392a31245143ea6b8922883310642878924883311d4498832f25521a9420c892c8a2710b43bf450f81be143648d82f3123913b627087e489bb0a3c16544d382821eb2264c62d218213bc22b8810894b16c43b740f585a603d224ec1af135e18a44f2448d84221f72235c6092565002e1b8800a88d3113ca4f44638c5e2af204ac53b0a860252204c2710811117614e8c3a8877466403e43e1a4f60f820d5c70103551066497892512423f1449143f581be006a116c75f04590f9e14e89528003000423143cf80021e32166c00105990dd600087ec813f000404f436b80021aaa043c001010d0bb6000843a85c3000417040df8002037a029c00100a50b2e000846a857f000426442af8002409a156c00124910a96000941085470004157407f800201fa078c00101e10a360009394850f0004967424b8002092a12ac0012459090e00083e681d70004075423380021622118c0010c0908b62c7925a844f0be44ab422585ee2eea110c66d20fe18b44d3411b879e046a081d2c90205073614782ca8393189c2a182ed0519071631381be8387) (ReplayFast.packedGroup 6 0x15e007807080ab13347914047899a3c9a022c4710ade3d12021c0431eb613f47ab404389f2103200bc4a103361402009d26f1f3a004c9548fbf002e0bdc1858a0680834b94918855a80333b340528ec6802f3efc00d8651002e154c0de863509b9005e954801b054245d414782f714f22d9ca4a85750c4e163413083d70ef9004e7df82f703a1003e02280fd0026010402380190836231407f800f01fa075402080470032106c43883970221004e02080470032106c009888b0082011c00c841b01fa03fc433800f01fa075402080470032106c0214013802623cc07e81d500aa005a009c0fd0032011c02084f300ae075400987a31cd9004e07e801280af13cc00bc0fd00ae016c0ea84b9002d010e1cb81990219005e00c80470082010c216801703cd015602080470032106c07e80ff118a139c4454045801e011400d401980ae01540d09423084a015402d80f70226112c2268081023e04943458018825b06ac3fc4019801e0064175412580aa016c225800f084602048a6801a823f0204007801b0042057c07e8715001e047c428830311dd047e00781d5023e23ec1818858823f003c08f889f060620fa08fc00f0aae210c18188c0822705ec07b41118332073a086c04700863b8c74f8eef039e31c207fc5fd03a903f602b80470086016c25d848e81ef0e5c0218041031903b62d7871c81cf1abc27f40e39fb219b2022c045008618d4197862080b332e431284ec802f07a47ba4013916e126c44c400f80ae01540d08013001e0c843e4400f8026003c3f3864f002e010402182df05e60bd43e287b900420a3c3ae818d057e0b0400c87ac80270e5ca11400f80261f7c32b805905c61a1c007405980b20be43e4815f0fa61f7c2c780130fd2011402f87cb09e20adc3e74059896a038a009c7df0fc618242ec87db0c4e150c02c805b0ab616b42c78055008a010402180e705c60a04138800f06124a2c00986770f8a0b440e640e7861a1ee402280410b92082c132832701c70be43e4400f80aa016411d8271001d03862d8927481a7138c86b40d18c620d9a065c625252e4b72062c27d13ee001a05fc65b061e089205ec269122502e63ac8ab0816f15140c740b59e523cc427b8f38814f09c417140a589f607f2049c34d22bd01e61e38078812300841bb82308103010402387b710fa113203dc42f077e0d1a03cc5ab046501de0d484e1172101d62d192c680db2e7c401406b85f224da02ec5b1077a10a42054051885a16c4322403f8e521c2a01ec01b129500d60f581ef0ba100cea6f82e2805f41748ce87f503ed00b613e8006802b071c061400f8502001a004c03d220d001e00a8ecf0012396c0198ea1001e3ccc0038e3b017e00b47958f371e7613e423c803501a20fa478f839b026200ba01ac00f1e6600cc79d80151d9e13e424781d4805b003c79980151d9e00cc03c8ea0800f003c79980151d9e00b479584fd000d00b600480771cb5001e05280091cb64e7c01686c50e7a1b0c0078f33002a3b3c0198ea1024e00ec79b8f3b00d613e40288006805b003c79980151d9e00cc750812701f9003e00a8ecf007e03fc00a80091cb600b4007814502963c4401a8e8500663a840048e5b002a3b3c0c38ebb0b0a3cec79b807501a20f641f68e3b00ba01b4354407580663a84790847d054e0aea01fc0331d42002472d802d007e3cac007814502963a149a28e851e22002472d80151d9e1af43668075017e38ec03bc07b26963cda03ac0331d42002472d80151d9e0cec96d8f1b030e3aea01fc0151d9e00cc75081270012396c01680c7007e3a1479d8075030e3c6c19d8f11029602943c286c30d7a1c84366819f02de032c2dd85de80eb00cc750803f002a3b3c0638ebb0b0a4de201fcf3b0c56051400a8ecf00663a8409380751c7600fc076847507b6075c78f407580663a840048e5b002a3b3c01680cb0bae0fe41d78f211e3e11f41cc84210eed00ce2f38f3b002a3b3c01980751e6613e40d84075802a3b3c016813f0b1100ce01980091cb6060c75d80151d9e058c0968f3b031200b40cf803509f213ec09e8f33001e3caa019c0151d9e04b407b80091cb63cec0c18ebb0d9e1b4435c8739010200cc79994a309f22e7c79b83951e420d2c1ec83f101da38ea019c0091cb6060c75d80151d9e1ae40408f3b005a04fc0078f2b09f62972004c0151d9e00cc75d80091d42061437740099e76005476780331d7601d49ba8e85017201dc0a584bb071e0ea40048f2080ef005430b40759e7600547678f33026a01dc27c87630da21ce403a839f014d01d600a8ecf00ee3ccc09a84f90ec61b4439c86cf21521b3435680331d763cdc05c8db91b6a3cac9f08e3b00ea024c04881d32746167c10385bf0eea0e6c053c007014b11d40ea407780663aec03b8ea11e7600547678f37027205bc9f08f2b09f604840ea4077802a3b3c79b80331d7601dc9ba8f3300f23cac9f085e480f3049c27e839f03aa11d408890a5000d01de00a8ecf02e23a12019c0a3002a0534019818c80cf019c36440338272053400a8ecf1d0a161409680e30066031479d403380663a8474280e3002a3b3c096814d0b0a02e403b91f50d5a1b3479d819f047a13e47958f3301a64ada03bc0151d9e3a14096814d0b0a00cc75080b900ee067c79d823d080e13e47958f211e66)) (q (ReplayFast.packedGroup 6 0x9cc052832729b6021c0658203060a11ba065c5150d4a2dd2052c273014a16cc10380870b1a142432583bf26a24992052c273154e151c1828a7100420a4404383bf00460dec550877b0c660b84052905308d100d60c380350b5e03d417e85470f661d7c93b81a30b4e032a01ac5af0b1a061c07a86250c16151c01a928b01f21df40eb829107ad00d607a860b04ce07742048273006a13c480e8a2881eb28fc0ee80f509de117207ac3bf0b5e1634284864b063e2a9c1038fb1153500d616b85470b1a14242d78cb908aa08dc5c787b3073604dc3b0875f086e12b428d85cf01f200d439d8431043e1fcc9b840cb87b213942c685090b5e192431282fd0c16151c22a82370f661ebc5c7849f095612a41aa87610ed61d7c82980350a36173c94d80f9084a10d41ad81bf01960eec1e183f70c2a4e14436888f07062252065c571097e087c22c87f30c2901de03b8b8280572a04543802b00b229f45458a7b05c6066427492530b5e2a12015d0f30056008404e80cb08da29da065ca8700b209fc5408a7d093e4aa41638a78813b29fc171805914fa2a042708457150e127c3148199092a14b43a88a8b20a6034c07a405995022a1453d809d00362a1c02c8a8b013a004c95181ca813b016420c8a8a80b301645428a87150217c42ac4059950e2a1454082310a52150c53d860d0946016406584e5062a29fc04e8525280d08c65408a79150e2a1423a81d1290a046429d8a7f09ca016453d41cb81be29fa016c273005903d69548a7881c70f6401781cb01ea08c411e84610c3a3314071423d89aa0f2c11e4243867a001a07ac51d003616a407a810589aa165207ac3d9005e072c28e904d062a1cac5d787af20a6090c07a810521920bcc49d424392b2254c864895481c716bc0d8872b093a01b43b980e30f6210b43a6898b235e26120e5c02f0462263c4cf89e503621a349519103137900be01782310a3a4134122406d83aa01b4400409d824218dc8b7809c805f41340178242827b06044da40f5993a2562017c5af0c9e0ab434691a500360b8c0d8831b039600bc12487b10e9a09543068b9f01de03d44a3402f8b52193c7f782ad05c646940e58271000e48f49f98ffd1fca41e425d802f00da04f212ac03d04970bcc4b14249a5ba19bc4eb424592ce0bcc4a742438a3a413400d856c847b132c3ae42318d1a469400d422589b20fbc00d4203877e10bc1f0837a83fb535c59b80e083ef02040f54045808a3b4c76884f71dad07ae31d837483bf1bdc280414b893631b209ec7d71de5024e319915f289e024c1a58361092e3f9c8ae4111867e32b42708c8c810f0774043801b133e040649e82f312aa500c075c305120d021e0ee81a3010e267c2d383e50c6a03ac0d8899b09aa061c0e7832302224e044c8857d12f903ae01081b11336193c1f784d5030e4ac44aa80eb083204044cb917521a2457c0de92c527d60ec409e902b0c62092a080c2090b66192c284858d0a8e14843bd877107824aa44be40eb8b920ab4105897d04864fac2d8842d2586265c0d6860b0a8e1c8a043c5a70c9e077c0f583ef09aa06c434692b103fa1724105918b04864fac1e483cd0cfe4b0c07e81b90296021c319863104fe154c5ba81f716d204047fe40878042193c04380eb0b362da409841fd87de135434692b10042193c0fe8203037a4b149f5824b0279080e327820305ee2de45b9858d0c16151c290877d0e0a146c0d684dc840706c40cc868d030e29ec0f392a9152507f631a868c83ef066477882f7069d07ae0ef81eb0d1a41a40f7c57f0cf23fea0f5d26903d30c2c50441e7885a4b8c271908a83bf46940d881992446290c0628273000e15541228ffd1de6202c28c80850c8107760d185a70cd21a348cc81ca839f241c17a89548397073c334868d03ba072c881818683971894334868d036216bc17e87b10e9a072c00d893d108e151c4cb861d234507760e786250cd21a340d8821d0b2609cc0038555048a41ec7fe87d109aa061c27280ed084a15040ebc2d303ad073e334868d0b4e46640e741d7803624f20e9c2a10209073e00d899a8397006c48341a397a2072c0e78a8d04e2068c13e81ab8d1a001a0d1c1ab169211cc5ea820f0b52072c5eb81cf151a0c6c5e881a3179e467c5e941a383562d242b081a2839f06ac18f8b488397072c0d882dd17a22f2c13f92a91782110c21684e71f01072e0d887a517a24aa45e0842d08862f445e994ed151a09c40e581cf030e138c79391b527e601c406c84bb1e8a0a047c0863d04023e220e7cbd129da2a3413886332926116c5a492252a0a124418b817f1e25072e77484e3030e524c0e541cd8036145a0e5cb4903570bdc4b541a3803625aa0cfc3bf085e0f720cdc12128f1061e4c98187061628e20c4c4630059061e17b904d16dd0616195828f024246a20c1c08505c505f629d921d05c505be2de867c82c70c548a94155837a0b2a0a5c05b04a905261388006828b43d48878fae812309fc3ec400f801e024209fc00f05fd04f6007848c8237003c08d4103801e040a09dc00f06bd04d600782768263003c3534125801e1bfa08fc00f07a9021600780848227003c1f54111801e0eda086c00f074903fe007838481fb003c1bb40f7801e4e0a052c00f06d10206007835880e3003c1a2405b801e0c42013c00f004d) (ReplayFast.packedGroup 6 0x4b7400b877b001219a412480ed0b22163c07c80bb047e242c4b780e3137503e6482896901c62632076c5cf29be05f2061c59709d6262a05dc0df05e600f201cc0091202254c01c831506360b8c10580ad006a13c4335895901be501c49b84991f5a258a056c5c503b23e7c0cd8265070202b40894039a5ba258a017c767005200e40c0866f002e1dec00486691222021417194df0b22163c01789d880bf00e4337805f027a19bc08c80df05e6251a02fc95902320742014c0090b5e01ec3168bef206a4084267831506320b8c480895312b2018410583d10a6211fa00bc6e90b5e109400b802900f618b45f790352042133c18c81dd05c500a601480390302092201cc31b030500a601482490632254c216895a806b2ebc016d07f08fd00a6016803509e200a2016c02d12b20c6496e89b8805b00b401accb90c862eba016c009005210b4214840112b625c448684b11fd60b8a014c95306324b744c54017884a00242d79291002e4304190829d2802242200bc5af053a2684316811a80130c340d780f9017600a417a87c7035e07542c982730c5a13a4076842f0f521ebc016842d03e60f1c22b87b50d2e414c3d88733086a017c1d08425043a073c7d285e30eda130400b836f01ca0f14a30815305c61b2400480c2805b0bd44a84029817606bc0ea87a90f6a1a5c3d790530f621ccc3d986eb0dca164c139862d09d203b402f821d0b5e19a40e582e3005a0c6c061802904a21a2c0f184bd006a3e943b680170a560f0c01c41cb889202ee0d781d50b2609cc31684e901da10bc216842503960b8c1018325040e51ec0af80bb096613444c64207937625bc4118980840707cca3d82f512b107ce17a895283970874334823b039507764a9947b12b103e608f89aa80bf164c13980f90ef23ea402f818b035f0bd408f819f853a258a0c5d035012d017e0cf859304e603e43bc8fa90efa1da417a821d03ba06bc02f895312fe0854a578bef1301017e18a85af00c20884335805f03a21e040c5852e80bf16bc02f901d03e6507408d41dd833e164c13982f50a9e18b404b81af810a0f9a0cfc59304e603e408f87791f520b8c18d84cf0f56071c37385af040e093c54d86490bba16742028249035e41744c5411f8b2609cc312819f05ea153c18d811f05c5067e10e853b033e3d0c7f286b50059067e10e86690d0e00b42a1853b243a0c344ec411f8b2609cc07c828b0ebe067c4b2829d023d067e2c9827301f21de47d48cb90c4a1df43a688470a9e1da418a864f033e24dc14781bf03a21e04242949706de254c0e384f3202e01ea0cfc59304e618942a783152826164c13986250a9e0c5407c87791f5232e41c4877d0e9a211c4a0829d09de067a0dfc565243a3e7c0cd806106a241f203dc9ab03ae26bc4ab89a3135218d40df8909168201ea0ebc0971351072603082e282af26a44d1815700ba26ba0abc9a9134610b42df81571212407c3be89ab0e9a075c4d380ef1321055e11d807b8cd226ac0ee8203127e008403d850d08da26444d092a302ad01ee1718203127e4ac44ab82090c9a09c42d9859124ca49bc3bc89a70dce142c0e484b1158e01ec1b780a312fe19d44d0420385e6500c4ab41dd935a26bc184893f05f24ac44ab41d7921217040eb906912ad075e4d581bf9f3a06fa081c29f020506fe1718209062e193410e827d005a49b42c982710b66171c2e0867912fe269c6d48f170a860724201859c833f3efc04b89ae82af4aa44bf411b8cd219b426782e3239252cc0ab84f50b9602c408d841e823f0c7c3d9811f05c5025e4d1805d812e1ebc34a87b3033e0b8c02e89ad0b1e06fa0cfc6690476067c4ab8321280224240e5c68d0059067e0cf82f91359067e04b87b30ebe16bc334827105ea499448480e30a1d025e334819f05c6072c5d790230cde145c2758623134e4a444bf89570b8608240eb89ad012e403c4848523005d075e0e58baf0cd2145c9488226833f067c0e5c1cb035e1dca0e5c6690395067e5d7866f09d6269c030897e812f16bc33487b3033e0b8c04b89a7044219bc0e5c51725220c644ab419f8f66047e0d784ce812f01844bf81b31355017604b89a70ebe16bc33481cb0a7614f44d290f718f6017428780e31212047c0cf901e83971d7c3b585af0cd249dc3c0850f06de038c4848593023e173c0cfc97f084a0f1ca3040978ebe025c90e85330a1d047e2d7842d203d025e2d3864f0b8a025c1e584d50466084c08f40978e3616bc33489a10a2e01847cf897f06de4a6202ec75f0b5e1644217901f1212082ca5e89090b521d7c93b853b085e164438d8717047616bc4d38aaf134a18740cf92d5134231ec215897f09d60ef402e809707bd06fe9268990826f49bc4d389a9135610b42c8826b132103ae00d80eb048903d6179896681d7006c4a7904d2861032e32583c10949029605280cb01d6510451e830b133103ae05280eb019650d4552831b030e053414e82b9187103ae075903b0e9e032c052818718c20ca495481b11ff62ffc4cc8f5f09c646b424a40eb830e029414e84b5029a06c49808c388197006c49e904d01d502960529403014a16a42ca80e309b1029601a80a5010e0f6487740a58036040401ac0350f2610f41858996806b06c401a80a50d1a0c7c06240a5810e061c0528a3f00460a7451b40a58b1a)))) (q (q (q (ReplayFast.packedGroup 6 0x250400b893b009e253c01e83791279005e0178941009e253c00b81b109ca01ac49f862d08ae0f8c3a78033126e24f426d84d90936169c28082b505c616f418d8c99224603cc1e287350bc600ee072806702a500ce0518939078e013c4a7802f128206c4272806b127e115c31683e30e9e0fec3df893d093613fc2808425018e03041b7839328c20b8c2de8033063a05bc07987b30e6a1bac2f181270076098c13691dc8183126c31684e51f4a132439885672871028e0178941009e253c035893f077e448c2de85b501dd01ae0908181128e013c4a7802f128206c4272806b032e16d449e9253007901ae0c0894700d60a7449b406b809e253c01789410362139483f87b30dd616d404282e3063a00cc0a6818d014647741388948802f013c4a7894900d624dc00b894d001223fc2d492df041e1d744a2803d0be6058c8cf401782462524027894f002e3e9a035c04f129e0be44a6831925be013c4a7803d1292094c4a2402f823206c401e80c10c12013c4a7862500f20fec3df87c300d624fc24f84e9227213fc280811f20fe19b42af846b0b7a14ec017411f8c121ec43d7874d0d2a45b4099406b80f203041e8906500d504660d8803d01821824027894f0c4a01e408f8119128e07d47d388870a861e9c27b822c823f06c4060804f129e24fc0da893c8183253401e80790ca606c408f84d5127a24e4060845b1f6e04644a38865128a18740ae81590c760acc090813a818300f4027894f023e24f426a8939036224fc27480c11291047e03c804f129e06c47e1893f09d200f424f8a1280f300f403c89391276013c4a781b1036e24f203cc1b1007a013c4a7811f127e127c49d81b30f621ccc31284eb00f2253449e827f0472178c5f2868d1d2d047e03c8e8f129901e649d81b1009e253c01e81b309d6047c49e404f927a00f44a48137244619a449f81b10936013c347807924de251a09ec49f06a504de0d88949255224ec09b8941007a4a8c49e4137a552524c49b82f9129a3a3c49c80031291047e30987b50d2e18945cf81de81df07244a340798c1a16b4077911d0f2e23fc375876b0ebe0714196836f127201e449d8fc52546047c49f40798ca2171c15782ad00f20f1c49b82e3040a0c5c138824f20361752017c02f05c5013e29d894f007a150c4a3943b0a8e251449e860d0d1e013c87b8b9f06aa0d2c954893b22561e5408fce8f1281046e13e80a7000d02f64bc89771206047c4bd40a785c6029c05e40b984f202e2089c43b0d6d037604280dc815b0cac0564101851e06fa07ed4db003503e627282e681db13c428140d3828608ba065c64b0499030e964831f03b502be7cb85ed1f0d02ae07e800f079e0202049c52709b500ee072803b018e0fca02dc05b297100d60cc831923a100ce0b782ab1715000e00183d909be000c01a83d908861b52001c003077a00d42c883d900be00cc0d880930a120124a73929b0ef61de48298991015602bc0c380a509c6032c4aa82e5098502be2f48100815700040804093815606c42c88093132e09ac93789ca812706c41de85b10c3a16841ee87551036024c5cf8507026e53b41718b9f109a1df41a0909c81270f644c8929112aa4a14049926881570f6405584d925be265a055c1b12546136457f403380be000c1de85b1006a16441ec8443036200cc4e783dd0e8a1d5405589b92926266c4b1884b135653b4171827105e60d1c6d6803d012609f2055c4e301a643d427f844f135612643198fd0806716c42c8851500661d7c2e794df0a76196490e8418806706c43aa899b0b22212ca2289ab0e3218cc3c18b410065017e00185b1006a164402f89e50362030c4cd80ab139e511438887170e323ea43aa87830eae3f4c19e80e0815706c44cd881913560ef42d883d925be0f7426c87550829025e004891480bf1e4c0d8800300be265c0db89d280bf539c94d899f03da1de201cc009120d00be90e8946804700e40a840039316000c4c7802f0006017c4c6898f0c4a00a428e87b112761d34169840f12f9000e0019493053a26044bf8023009d000e7ce82e312a600d42c894df0ef21b9c00181c705e624ec18b83d9051e0cbc831897f04fe110c4c1849f1ea9017e4c5830d120a164402f898f05f2500c4a9405f8b5e0a2c004802906120be42a389050f6624ec4a98985041e153201cc17702fe147a01ac3d9096500be08f8904802f1e7c34a8fa9002d00a600485af00be0b8c01a8039062a0c6401780b10156025c480802917de082c8c7876912b2099c3be82a528f6162c80840ab80be1faa017c0350072062c18c83150cd2254c055802e807316bc810862d012d00d602f82e300720c2401a866f05f20c7c49b818503a100d601c830900be0b8c004831506320a7404283e7120224dc10580df015a256427880348073017c17180090cd202bc18a8319053a02141f38965120200e4071820b0f2e2544056875f0b2211fca2c854312c502be31d805f05c60484124832b027e48740cd87f1031e131c14793b7015d02ee042872a80bf0c6c96e80bb00be262c54d84eb036102ee267862d06364b744d5405f95360c6c337805f09ca06044e0405f853a017a00bc017063e005c334829d05c6127426740ab853a0e2427a402f852e16bc54d8baf0cda0b8c18a86910155005e2d787910ece00a401780390632) (ReplayFast.packedGroup 6 0x1a643da86971fa61c542874045801201149488b82808b0fd4021c0090362000c3348007008613ac4d48e8f0886048c3ad4043800e262200ac01505c5008e0018669000e017c4b440098012000c334868d036213a423a800704fe0bc47c94009800619a434681b109d211d400491a5003609fc0368f928013000c0d890350f6a1a5c01182d50012001c7e981990265008e00480030cd206c42748475017a0b7424a4009800619a434685a709aa0f2c828816902be01f2001c1b100460024003804312f6000c4f04043804600242d38104801f3f7c14140098012001c9e684428013003ca498007008a0b8c19894ed04fe02440218337001101160079493000e0244099804100c22e7c01d8021008a2624147897705da01ec13f82c6808b000c138896900c649b42e089748083044c342400f801e524c003807900c2092a007c041001e4b94424950501be3e7403680a71e450106a828021000e11b4091832f008a1a94020917500ce3d6419a80b4808b48c4912813516d2134a011c007003600840679493008a541402c802308da042a007d493000e012c0074059a462001c39b4023808a008c02c404b9f8e4e74025405985ee006c010846d29260664003811f01d601645c140eb89ce3e0424d834e80b32e1428785d3020e540c4264045a926066400d8021000e03ac0938ee905ee047c0d484e700b23b9407a81992926006c01080eb024e0bdc77481a900b218cc14a810d008a3b6a02cc27f272245bca7680590502088a093c01b004211b4a49800702170bdc018409189aa3a3c04840eb800e11b422140cf8616006c00380cf09aa3a3c1f7827f0a3228d452784e71f1d033e067929105ee2d5a067c01b01be001c067929105ee2daa067c01b0a32066401084270a0e1d543a98717019e324461f8a4f288a16a464081bd213a0b440f040cf8a320664213800704fe139c77785111f01023e29e81ba801f00c417a84a7024e28742168a268013110c0d8807b024604cc24d8ee4800f4a4400381b1033203ac004803b0042135405691a50cc2003c08d4007801200ec954851d000d003ea3d80b1210a1c7a003c007001e002401d92a901be06c413f807b00da3bbc274947112cd003e07592a909aa0f44346835720e2046a003c0eb03624aa426a83d102161a3404792e52a0a0d5c4249071000e27dc05180cf01723edc0bc800e811f4aa4346810b01d606c4004803b09aa04fc23d8ef3000a38d406f808e827f002409f803a8217002401d92a90a3903d62e98b8481d7002401d91fd015b4aa4346400980120a8400d92911e9100261e8800921b652cc8e94009a5520a8400d806105c64a444f285b304e206c400480290f661d7c93282f30159028e13e84170355018603080a325520a8400d80eb28060c1448240eb87f601840d880a329260a8400d829d01d6046427189a081d7028c14e829700c218d40d8949306520b4c150801b0c1e03ac1648193021603d47d7878f0e5e45dc05240f5838e26a40ab911b05c607644d340eb81460a74030940307f606c4a4982a100364c6c8f3869f20f6112c07589a913424a8c05240eb80c206c4051949306520a8400d8faf093e1e443cc90530d2e03ac21689b729ae0292075c5051eaa0cf479140a385e60a8400d81b112c203ac03d8faf0f321a5c051881b12a503ae17982a1003625840d880610df2006c1fd81471d1e2564951895481474aa4030c2a1003603ac31280f500c200b43d8874d05a6103c14e81d2805b0a7431284cf05c602ec051802d2361018615080f5039a006c07581d70542006c0d880eb0c4a03d47d782f30f1e3ea439784cf036646c483f82e3062a01844c08953130e115c1b640618542006c0d880eb0c4a3ebc3c78fa9099e0b8c07a8061136a11fc0a2882312e903ae15080ea81eb4a4407a862505a60a8400d82f312aa103c3c78fa90052258207ac2a1003603d20a3c0030ad904ce4cc8003034500e601c899882630bcc01d412f84fa052208bc29d1211044e001897881ff0c1401d40af803653e42094089a5621472008c5c923060042007c611003648c497280af08360df40108489022e0a1c2458177001e03dc07f8088815f27a42f58113025e199c34780ae82274b9400d841b06fa4bd44f483c70cca433420f92250d1a15fc0ad8113046a03dc04c8141028e04c2097c0010035022620f857f0111045605c8006820f3e740154047808e3b32022d3cd03320ccc19a80452686119c33980188207041c099811509ee04ba071c01b01c64f2c0bd844681c7006c14880e3252241348378321096a4eb4964829f0206016e13a84d906c6016a065cb9f0c1a189427280cb08a6176c14283e305a21e84392947680bf017c4c44151a86e1d4a0a1c1a7046504fe06f827e82774c04a1b8742826f151c30590b30d4616dc3c88285035a1c9ca3b827a826713e427e81671d7904be3508eb2824f10bc2a841238f8206c208fc01316c9046627384e1130103be0bb81f081c7036c03992330f41031e0ff812e81830084874800123f902b64a880e31201028e056819b1f3e084c10b829b072101ae36f81750b99019e32c93070d09010e0218edd0f0e3b7a027c04f18261384605404f89ce138c635403b8036005a019d05b023500be31280f30e6a1a5c27284570882448c24f83c5090200ec2804017805e)) (q (ReplayFast.packedGroup 6 0x6c4485802f122900560d8801d002a0024000891500c2005c0658906803b00240008003121500560048001123100260048001000602940e74009801206c400e802d00c2005c011801512fe032c95489ae802b00cc00085b9002a021408d4033805a018400b81b1003a000c3278035011618ec14e812103d60a3c019852908be3fe405b82db05b248c4a82853901ba52b414c40358c9e00b4030801703d6117c090829d0c762e7c004800300663fe405b82a32a0a3a5415d8ea680670cbc3464015805a018400b828f004600544c74023805a06c400e800929ae1d1c3da81b3004626bc14e8b50804706c49518009135206c495184e300c2005c000802329da0b8c053827d12c20c5c1978f16805b00740d880010d0a164c04b827313ca07f4a4e401d8012000c4d089b900c2183400b801d0c660a3c936832f024238742e082cf05a226d459589b6804718cc000803303de419a00ec003137226f40308017051e00244d080158c4a018400b8003005a1ec43a6840f05a202a400a94c480330004008c68d0189003e13e8114801b006402384f900a90026011800d062a003c00880090002046c11d81b1067237349198e4b01b62cbc0668f8b1cde12dc20e40118d1a008c00e81b10002000c34289b9122a164c13992a9131603843bd90530021008e0d884750006145c9548118803b1a3403080170362127c007847504fe10fc2fb80011682029c797400f801e0004046400f801a0c5400e8681001a11d400185170046003a018c00127e1008e00085551ffa09f418a8ef90676250c0588f5116b20b0c0e1841a801f00042aa8ffd03621904007847a803b00042aa8ffd04fa003418a8475000617242e285cb27e20964320838b019206444c0898f131205343f0400d88ea09fc001801d004626e40d8849f08ea145c0068f5a8047000c00e8001121600340d88475136e09fc13989b900c2127c00b80231e29007623a827f003a11d400680310d0a018400b8001122600e401a827c8073007423a800d00621a1403080170362127c00089131e2a029c01ad4db05ea2582018c27f00da0004018891504e63c5401180fe806306c40008061002e008c78a8273005f241c9518b60804706c4000827d29b64aa43208f55085a254c17a8904803b1a3400e400f8002003a00ec00d036213847b0400d803a06c4274802308ae03cc39a8747006a003425f9483077606c422b862d09d2000408d803109363e9417a80e706de470c482400d806a008c0d8801d09d203cc3a38457097e0f141e1856b0ace110431686710f621cd4396800d005e258a006c14d08ae06c400191bf014a005c24d85e30c360af424180e504520a2400640359e860072018c0010071008e000800312160bd41908958803b0cbc00094670642259a004cf6104863be2000c01d0012000401892b1002e01849548040800300740018035029a0024011801d0002000c4d589b913ca110418a83192802258a01ac4b50063007400485a9000613641f78667002e0bcc026402380c2135c00b401d8012000c112400b8006097c0a581868013002c00d851d0016008c00d92e52462065c000827f0362007400192b10aba00240188685006a0bdc03b8b77170614041e9860d0ea605ac01f403580364ac40018bc48063006c018818705ee2e4c5be8b8d0c5211442a38df9026d00c60cb803103ce004a018c0131c4606745b640098016008c00d92b1032e06c400081650012000c12f85d303ce4aa417840238362002c0008003004600c424f8b9f014a0bdc5b6401f803e10fa018c1b100160664000827f0046018401d81b100160bdc77780890006152403b801309ce138c5be40238016006c28e83ef0062000413f81b10016000c3428013085a008c7778f8102e60fb472340318012002a011c4e709c631b2004c1b100060c1c17b803d0012126c0528b78801306c4000800318da2e1495882910012324200ec00b0062006a005c001003a018400b806d0362193c28e808900f618a40058023006200d44be8999132e0ab401b82570b6e0b8c3cb875f01f500d6000807b08ae192c3148061002e06c44df813729d100c628e83ef004216a4327915f22ea06f49f590d106c608047dc820b042246d4318828d0249008e000807b0c52018400b81b10006193c4ac8187136e19342288137051e18d40aa89b28017018400b8021036200042d480030016061c4db8049103605444d9400b89ce18a42be916921ae002c4cc874313aa1704068401d800626e400e898b000206c44cd806d0a261a1200ec01d2552279200ec1b1000626e4334801d0a3a095200ec66908c217cc004c00322a6029412380088003000400d803b00c20bcc0cf4011a9ae266a004c20f05dd00062d4864f003a00041198211041a07da000c01d234a0fbc327800103d6048431d8009010202642b9868d0022171c36c867901b2513200ec63b07de000c011864f003a02041ba4023879a136200ec025003a02aa004c293079d001e01882f70245000e011801b01be4a440228023008600240d88003000e066401a8b5b141613ac02840358b5e0bd451584eb085a00d2022c02300361d240014023808600240d8800300ba06c400180430cd2001c74784430966008c275875a8087010c00d80df0006011418c8043003600840d88199001219a40038c0b09d6) (ReplayFast.packedGroup 6 0x752000c001003a057c009401d8042115c00492a9003200bc31683ab03320134296400980020534010801f00120064279801d0ffe004a00ec01d02be0002004c01d0012524c0094009803e008401e84e7005e0664a41903b0e9e002200ec015004200bc0ea8005001a0062000c001003218d4010832f2552007c003878b008e0074026827f06e200947bd4009a3720022000c001002a008401e802f001b1194004400186424724836801d041e00040064025a11a4ddc1c6838b004a01bc9f984330481005e00b830f004e0c3401480311216245448c88cf022d00c6826801680533efc00b4027a522005e187800b800a06c401c8041004e189400180170016133c3d8874d006608ec8ba80488017005c00180390082009c312802f00521ec43a6803100f600dc0059175006714ec8598034806300e401382e3005e00a43da8697002e010406f80bb009e10b401887410065013e872803480730be40d88039000a259a01cc963007218944aa8b9f12c2163c0da804f08d601ec04a8952809f18940288954802f013c00b4033804e00cc2a180290f621d343138035216606c201fc9ab0b2e006c02c8291007e31e4636942b1922139402a403f80b2006c01f8c9100aa139463694bf001d00fe01f805900a60c345254059807e0c0c5c24055a3fe006c01f80550f5e1a548a5831318fa158452540558caa324483f8c831536040455940538652452400d400f800e003a028c61309d607d2027c131061200e201dc30f05ee00ea000c0010b010136000857a8097000405f4049800202ca023c0010771011600084c48087000434440418002278a01fc001191d00f60008cbc807700045c340398002259201ac001133900ce00089d8806300044c6402f8002277a016c00109b5009e00089e68047000467240218002322a00fc001185900760008ad680330004671401580022eda009c001195500360008a68801700044e840098002317a003c0010d1d001600090f280071adc000c001000a002400184d9015d000600a80050042000c2d390e9001a07bc00980011ff619dc1b540018026000400280150012003407e827d0b4e0f9400380030432086c13a800b00321aec0749213004e4aa4032805a8033001410c80150002004c13a82e9001a00842d383e5253e0fc403486a500e9002e009814d002a0084002800d001206c407e800b0b4e000c05280010172118c09d8416802700148dd800d95860052005c015165a0012003c01d000b00141978006800b00140048007062a4b940008849000606ac00586dd13ee118c05180f9005d002e19580078016001c0028015001a03340d09233219e05048f087a0801b000c0058195295a0034003800525ca005414790630c761a340948682801b001c060801480170484003c0350032001c346800b001200140ea801f25ca00044248013085a3c9c7ce800c801700240ea80010006013c00984e309ce291417a8b7c800f488c00c80052462426c0ea801f25ca00044248003035609bc7c58f93000e008c0b2800b0a3215a41784019800a075400f92e5000221240cb801500064aa40d5868d23fa0064058866509b1006634680010006028c00c8189005a02e2011c3d90061007e00292e500022124918801506ae1cdc9ef807307b24aa40d5868d23fa0fa40d88023003e3e4c7b88031810e0592011c01500420d5c00092310e6e4aa434691fd07d2036c91983c70b4e4b941c3807327be193c0c091e1091e01d408784110286070200fc0010006152c1398110801b00040018463082e02e42be8618800b00340018005002a0084327801f0c6603c40b0808329a1007e0068005002a000c00f400d80060054010868d01262962002c001000a09f401185c9001a0354019400d800a00240d8800d006200042aa80150042193c9a9828d0bf2031ca0e81028047005401080090d1a198487481090fdd003600a80090002166c0fc9488800b008c0d580230012193c40b811d000a09fc3198052800b06c400087fd000a0032011c023006b002400091b6804700ec01a8023001209cc0d881991d6a09c400080030072027475883350cba3aac01e8331143500d613882730076002400080030c9e06c40cc8035059a00fc01c809d0b96172450380ed143500fe00a80010012035c9fa864f059a109413980210006053c23185cb0b92171491b83b5145a295c529836509d60c64389808f087900d60048001000606c401d9385006a00fc0a7846300820cc40c840418826005201fc01523fa00240cc827300023b9c21680ad140d00d600482730002000c0d8819904e24e1401a865d004600e404e803d14364aa4a768a07033a282a01ec0010c9e03b450385cb00660aa404f4035806a0d0c775403584e600040018271006a0274507842d085e281c3328a04806b09cc00480010006053c0c48035085a10bc5168665144500ee01d87ef001100ee0118039007600045078a15001228243468a1725464aa408f403b8046000c134812b013900e60008003141a09cc5c840358002000c5288273192d00ce000864f0142026c2d3807e805f002400e8001005e2e7c0f4402f801200740d886250002000c017830b141900be004801d032e000429b81e8805b189422b849f0a59008e17b8008803b038c00440158036002600080091226005400480010006))) (q (q (ReplayFast.packedGroup 3 0x3ff438f8073002a001c7fe923125ca03dc00d828f0006201487f855d002605ec0774009828201cc00a8139001100560a0923125ca03dc7fe80d300064b4c25a400980360024346832f0aed002600d81e10002005c7fe923125ca03dc02b828f003200240bd90ff0029006606181f12322000a00bc1b9034a002416240158fea004e249816d0b99002e005832100260a5c00540138016001c8a99105023500360cc800d000e00fc01184e91df10036003803b033204f2004c00d06560c8400380090055003616f8002801308ec0974001802e000414e801505ee00ba000c00900024aa400c4001805e000400a8021001a) (ReplayFast.packedGroup 2 0xc0968663037a08ac2f086cb02e21b7a004c001000a002400381b1001e488c006400f800e002400d80df001e00b4370400d808a012c01d81e50019003e0008005000e0024257802d0ff5001600d84b5209a50d40af829d000a05340218189001e1f840084009800200242bc8563246205049728057019a)) (q (ReplayFast.packedGroup 1 0xa3c004827b0f4207ec16d8005000e06c400181bd001e48c4038923301ee502406d806a801f04b423d400d80360a3c004827b0f4254140008005000e) (ReplayFast.packedGroup 0 0x2c000800d0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27709 : (runProg 6 (evenMask 217) (s27709,get4 s27709 0) p27709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h120 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27709 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4184,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),(R Z5081 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1986,(R (R Z5714 u106 106) u124 124),Z1986,Z1986⟩,⟨(R u121 Z2943 121),(R (R Z6697 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4542 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5228 u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2212,Z5806,Z2212,Z2212⟩,⟨(R Z3261 u111 111),Z7112,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z469,(R Z4754 u78 78),Z469,Z469⟩,⟨(R u30 Z1509 30),Z5362,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6010,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3637,Z7533,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z739 79),(R Z4851 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1805,Z5554,Z1805,Z1805⟩,⟨(R u117 Z2747 117),Z6342,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3830,(R Z7834 u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1087 30),Z5129,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2028 u111 111),Z5741,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2981 121),(R Z6747 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4586 u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1288,(R Z5268 u106 106),Z1288,Z1288⟩,⟨Z2249,Z5826,Z2249,Z2249⟩,⟨Z3355,(R Z7237 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4773 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5390 u112 112),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2608,Z6078,Z2608,Z2608⟩,⟨Z3692,(R Z7672 u64 64),Z3692,Z3692⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4868 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1837 4),(R Z5570 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2784 117),Z6426,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4386,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R Z5155 u106 106),Z1134,Z1134⟩,⟨Z2060,(R (R Z5761 u106 106) u112 112),Z2060,Z2060⟩,⟨(R Z3074 u64 64),Z6858,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4616,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1374 91),Z5290,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2318 u46 46),(R (R Z5850 u112 112) u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3425,(R (R Z7394 u46 46) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z583 68),(R Z4791 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R (R Z5412 u120 120) u124 124),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2670,(R Z6166 u64 64),Z2670,Z2670⟩,⟨Z3735,Z7718,Z3735,Z3735⟩⟩,⟨⟨Z913,(R (R Z4884 u78 78) u112 112),Z913,Z913⟩,⟨(R u53 Z1885 53),(R Z5653 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),Z6514,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4498 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,(R Z5177 u112 112),Z1179,Z1179⟩,⟨(R u121 Z2126 121),(R (R Z5785 u106 106) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3206 u94 94),(R Z7008 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4698 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1450 30),Z5329,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2402,(R (R Z5869 u120 120) u124 124),Z2402,Z2402⟩,⟨Z3503,(R Z7460 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4822 u78 78) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1741,Z5536,Z1741,Z1741⟩,⟨(R u53 Z2724 53),Z6266,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3780,(R (R Z7795 u64 64) u111 111),Z3780,Z3780⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4900 u78 78) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),Z5679,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2922 57),Z6634,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4210,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),(R Z5105 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1998,Z5720,Z1998,Z1998⟩,⟨(R u57 Z2947 57),(R (R Z6706 u64 64) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z225,Z4550,Z225,Z225⟩,⟨(R u57 Z1244 57),Z5233,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,(R (R Z5811 u120 120) u124 124),Z2230,Z2230⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7147,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4759 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5373 u106 106),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6026 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3644,(R Z7604 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4855 u78 78) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,Z5558,Z1815,Z1815⟩,⟨(R u117 Z2752 117),Z6358,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3837,(R Z7840 u111 111),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4282,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1099,(R Z5138 u106 106),Z1099,Z1099⟩,⟨Z2033,Z5746,Z2033,Z2033⟩,⟨(R u57 Z3002 57),Z6774,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4594 u112 112),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1302,(R Z5275 u106 106),Z1302,Z1302⟩,⟨Z2259,(R (R Z5832 u120 120) u124 124),Z2259,Z2259⟩,⟨Z3375,Z7295,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4777 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u79 Z1595 79),Z5396,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2613,(R Z6098 u64 64),Z2613,Z2613⟩,⟨Z3710,Z7676,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4872 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R Z5574 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),Z6457,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4402,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1146,(R Z5161 u120 120),Z1146,Z1146⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R (R Z5771 u106 106) u112 112) u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6880 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4646,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1390 91),(R Z5297 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2328,Z5855,Z2328,Z2328⟩,⟨Z3445,Z7429,Z3445,Z3445⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4795 u78 78) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),(R Z5522 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,Z6206,Z2678,Z2678⟩,⟨Z3741,(R Z7723 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4888 u78 78) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1903 117),Z5661,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),Z6578,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4510,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1184 32),(R Z5188 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2151,(R Z5789 u112 112),Z2151,Z2151⟩,⟨Z3211,(R Z7021 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z418 65),Z4706,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,(R Z5333 u112 112),Z1487,Z1487⟩,⟨Z2407,Z5958,Z2407,Z2407⟩,⟨Z3538,(R Z7476 u111 111),Z3538,Z3538⟩⟩,⟨⟨Z657,(R Z4838 u78 78),Z657,Z657⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨(R u53 Z2729 53),(R Z6282 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3787,(R Z7805 u111 111),Z3787,Z3787⟩⟩,⟨⟨(R u4 Z986 4),Z5061,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1961,(R (R Z5689 u112 112) u120 120),Z1961,Z1961⟩,⟨(R u57 Z2929 57),Z6654,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4226 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1059 117),Z5109,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2009,(R Z5725 u112 112),Z2009,Z2009⟩,⟨(R u57 Z2951 57),(R Z6728 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z249,(R Z4558 u106 106),Z249,Z249⟩,⟨(R u121 Z1268 121),Z5256,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u111 111),(R Z5815 u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3319,(R Z7162 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4763 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u30 Z1518 30),(R (R Z5379 u106 106) u124 124),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6042,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3671,(R Z7642 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4859 u78 78) u106 106),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u4 Z1822 4),(R Z5562 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),Z6378,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3859,(R (R Z7845 u46 46) u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4302 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1124 u94 94),(R Z5144 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2046,(R Z5750 u124 124),Z2046,Z2046⟩,⟨(R u121 Z3036 121),Z6788,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z327 79),Z4602,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1335 u94 94),(R Z5281 u120 120),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5838 u112 112),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3385,(R Z7303 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4781 u78 78) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u79 Z1599 79),(R Z5401 u112 112),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2639,Z6126,Z2639,Z2639⟩,⟨Z3718,Z7680,Z3718,Z3718⟩⟩,⟨⟨Z882,(R (R Z4876 u78 78) u112 112),Z882,Z882⟩,⟨(R u68 Z1860 68),Z5579,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),(R Z6478 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4408 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1154,(R Z5165 u112 112),Z1154,Z1154⟩,⟨(R u57 Z2086 57),(R (R Z5775 u106 106) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6943 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4670 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1394,(R Z5304 u124 124),Z1394,Z1394⟩,⟨Z2346,(R Z5860 u124 124),Z2346,Z2346⟩,⟨Z3471,Z7438,Z3471,Z3471⟩⟩,⟨⟨Z619,(R Z4814 u78 78),Z619,Z619⟩,⟨(R u65 Z1700 65),Z5527,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2695,(R Z6222 u111 111),Z2695,Z2695⟩,⟨Z3759,(R (R Z7731 u64 64) u111 111),Z3759,Z3759⟩⟩,⟨⟨(R u91 Z948 91),(R Z4892 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1911 117),(R (R Z5668 u106 106) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2881 u64 64),Z6602,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4520,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1191 32),(R Z5198 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2161 u46 46),Z5795,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3234 u64 64),Z7053,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4718 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,(R Z5337 u124 124),Z1499,Z1499⟩,⟨Z2415,Z5974,Z2415,Z2415⟩,⟨Z3594,Z7481,Z3594,Z3594⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4842 u78 78) u112 112),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1782,(R (R Z5544 u106 106) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z6302,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3803,(R (R Z7816 u64 64) u111 111),Z3803,Z3803⟩⟩,⟨⟨(R u68 Z999 68),Z5065,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,(R Z5694 u120 120),Z1968,Z1968⟩,⟨(R u121 Z2933 121),(R Z6670 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4150 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4242 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z5113,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2024 u111 111),(R (R Z5735 u112 112) u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2955 57),Z6742,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z264,(R (R Z4576 u106 106) u120 120),Z264,Z264⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5263,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2242,(R Z5821 u112 112),Z2242,Z2242⟩,⟨Z3341,(R (R Z7169 u46 46) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z529 91),(R Z4767 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1557 32),(R Z5383 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,Z6058,Z2581,Z2581⟩,⟨Z3677,Z7658,Z3677,Z3677⟩⟩,⟨⟨(R u32 Z774 32),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u4 Z1831 4),(R Z5566 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),Z6394,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3863,(R (R Z7851 u46 46) u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4378,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1128 u94 94),(R Z5149 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2053,(R (R Z5757 u106 106) u120 120),Z2053,Z2053⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6827,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4610 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1339 u94 94),(R Z5285 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5846 u112 112),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3413,(R Z7339 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z574 68),(R Z4787 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1611 32),(R Z5405 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2665,Z6150,Z2665,Z2665⟩,⟨Z3727,(R Z7685 u111 111),Z3727,Z3727⟩⟩,⟨⟨Z895,(R (R Z4880 u78 78) u124 124),Z895,Z895⟩,⟨Z1865,(R Z5583 u120 120),Z1865,Z1865⟩,⟨(R u53 Z2819 53),(R Z6491 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4420,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1165,(R Z5172 u112 112),Z1165,Z1165⟩,⟨(R u57 Z2100 57),(R (R Z5780 u106 106) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6980,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4682 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1422 91),(R Z5309 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z5865 u120 120),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3491,(R Z7443 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z638 79),(R Z4818 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1729,(R Z5532 u106 106),Z1729,Z1729⟩,⟨(R Z2716 u124 124),Z6242,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3763,Z7785,Z3763,Z3763⟩⟩,⟨⟨(R u91 Z961 91),(R Z4896 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1924,(R Z5673 u112 112),Z1924,Z1924⟩,⟨(R u57 Z2914 57),(R Z6618 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4534,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1211,Z5224,Z1211,Z1211⟩,⟨Z2196,(R Z5800 u112 112),Z2196,Z2196⟩,⟨Z3246,Z7076,Z3246,Z3246⟩⟩,⟨⟨Z459,Z4730,Z459,Z459⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5353 u106 106),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2461,Z5994,Z2461,Z2461⟩,⟨Z3616,(R (R Z7487 u64 64) u111 111),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4846 u78 78) u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1796,(R (R Z5548 u106 106) u124 124),Z1796,Z1796⟩,⟨(R u117 Z2741 117),Z6326,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3826,(R Z7824 u111 111),Z3826,Z3826⟩⟩,⟨⟨(R u68 Z1008 68),Z5074,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1974,(R Z5705 u124 124),Z1974,Z1974⟩,⟨(R u121 Z2938 121),Z6683,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4190,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),Z5082,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1988,(R Z5715 u106 106),Z1988,Z1988⟩,⟨(R u121 Z2944 121),(R (R Z6698 u46 46) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4546,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5230,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2213,(R Z5808 u124 124),Z2213,Z2213⟩,⟨(R Z3263 u111 111),(R Z7114 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4756 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u30 Z1510 30),Z5365,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6014 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3639,Z7541,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4852 u78 78) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,(R Z5555 u120 120),Z1808,Z1808⟩,⟨(R u117 Z2748 117),(R Z6346 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3831,(R Z7836 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4270,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5130,Z1088,Z1088⟩,⟨(R Z2029 u111 111),(R Z5743 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2999,Z6764,Z2999,Z2999⟩⟩,⟨⟨Z281,Z4590,Z281,Z281⟩,⟨Z1290,(R (R Z5270 u106 106) u112 112),Z1290,Z1290⟩,⟨Z2254,(R Z5828 u120 120),Z2254,Z2254⟩,⟨Z3357,(R Z7275 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z546,(R (R Z4774 u78 78) u106 106),Z546,Z546⟩,⟨(R u91 Z1592 91),Z5391,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2609,Z6082,Z2609,Z2609⟩,⟨Z3696,Z7673,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4869 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R Z5571 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),(R Z6434 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4388,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R Z5156 u106 106),Z1135,Z1135⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5766 u106 106),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R Z3075 u64 64),(R Z6873 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4618,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1375 91),(R Z5293 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2319 u46 46),(R (R Z5851 u112 112) u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3427,(R (R Z7396 u64 64) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4792 u78 78) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5414 u120 120),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2671,Z6174,Z2671,Z2671⟩,⟨Z3737,(R Z7719 u46 46),Z3737,Z3737⟩⟩,⟨⟨Z914,(R (R (R Z4885 u78 78) u112 112) u120 120),Z914,Z914⟩,⟨(R u53 Z1888 53),Z5654,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2844 117),(R Z6518 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4502 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,(R Z5179 u120 120),Z1180,Z1180⟩,⟨(R u121 Z2128 121),(R (R Z5786 u106 106) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3207 u94 94),Z7009,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4700 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1453 30),(R Z5330 u106 106),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2403,(R Z5871 u120 120),Z2403,Z2403⟩,⟨Z3505,(R Z7471 u111 111),Z3505,Z3505⟩⟩,⟨⟨Z653,(R (R Z4823 u78 78) u124 124),Z653,Z653⟩,⟨Z1744,Z5537,Z1744,Z1744⟩,⟨(R u53 Z2725 53),Z6270,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3782,(R Z7796 u64 64),Z3782,Z3782⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4901 u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1949 u46 46),Z5682,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2926 57),(R Z6638 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4040 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4214 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1053 117),Z5106,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2001,(R Z5721 u120 120),Z2001,Z2001⟩,⟨(R u57 Z2948 57),(R Z6710 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z228,Z4552,Z228,Z228⟩,⟨(R u57 Z1253 57),Z5234,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2235,(R Z5812 u120 120),Z2235,Z2235⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7149 u111 111),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z493,(R Z4760 u78 78),Z493,Z493⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5374 u106 106),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6030,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3645,(R Z7615 u111 111),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4856 u78 78) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1816,(R Z5559 u112 112),Z1816,Z1816⟩,⟨Z2753,Z6370,Z2753,Z2753⟩,⟨Z3839,(R (R Z7841 u64 64) u111 111),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4286 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,Z5139,Z1114,Z1114⟩,⟨Z2035,(R (R Z5747 u120 120) u124 124),Z2035,Z2035⟩,⟨(R u57 Z3010 57),(R Z6778 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4596 u112 112),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u30 Z1305 30),Z5277,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2261,(R Z5833 u120 120),Z2261,Z2261⟩,⟨Z3376,Z7298,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z555 4),(R Z4778 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5397 u112 112),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2623,Z6106,Z2623,Z2623⟩,⟨Z3712,(R Z7677 u64 64),Z3712,Z3712⟩⟩,⟨⟨Z859,(R (R Z4873 u78 78) u124 124),Z859,Z859⟩,⟨(R u68 Z1854 68),Z5575,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),Z6462,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4403,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1151,(R Z5162 u124 124),Z1151,Z1151⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5772 u106 106) u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6882 u64 64) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4648,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1391 91),(R Z5299 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2342 u111 111),Z5856,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3446,(R Z7430 u46 46),Z3446,Z3446⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4796 u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),Z5523,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,Z6210,Z2680,Z2680⟩,⟨Z3754,(R Z7724 u111 111),Z3754,Z3754⟩⟩,⟨⟨Z940,(R Z4889 u78 78),Z940,Z940⟩,⟨(R u117 Z1905 117),(R Z5663 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2848 117),(R Z6597 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4514 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1186,(R Z5189 u120 120),Z1186,Z1186⟩,⟨(R Z2157 u46 46),(R Z5792 u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3230,(R Z7026 u64 64),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z421 65),Z4708,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u94 94),Z5334,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2409,Z5962,Z2409,Z2409⟩,⟨Z3540,(R Z7478 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4839 u78 78) u106 106),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1762 u106 106),Z5541,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2731 53),Z6286,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3789,Z7806,Z3789,Z3789⟩⟩,⟨⟨(R u4 Z987 4),Z5062,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,(R (R Z5690 u112 112) u124 124),Z1963,Z1963⟩,⟨(R u121 Z2930 121),(R Z6658 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4228 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),Z5110,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,(R Z5728 u120 120),Z2010,Z2010⟩,⟨(R u57 Z2952 57),Z6732,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z250,(R Z4566 u106 106),Z250,Z250⟩,⟨(R u121 Z1270 121),(R Z5258 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,Z5816,Z2239,Z2239⟩,⟨Z3323,(R Z7163 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4764 u78 78) u120 120),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u30 Z1520 30),(R Z5380 u106 106),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6046,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3672,Z7654,Z3672,Z3672⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z4860 u78 78) u106 106),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u4 Z1825 4),(R Z5563 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),Z6379,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3860,(R (R Z7847 u64 64) u111 111),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4306,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1125,(R Z5145 u124 124),Z1125,Z1125⟩,⟨Z2047,(R Z5753 u106 106),Z2047,Z2047⟩,⟨(R u121 Z3037 121),(R Z6790 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z330,Z4604,Z330,Z330⟩,⟨(R Z1336 u94 94),(R Z5282 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5839 u112 112) u120 120),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3386,(R Z7304 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z563 4),(R Z4782 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5402 u112 112),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2660,Z6138,Z2660,Z2660⟩,⟨Z3719,(R Z7681 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z885,(R Z4877 u78 78),Z885,Z885⟩,⟨(R u68 Z1862 68),Z5580,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2810 53),Z6486,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4410 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,Z5167,Z1160,Z1160⟩,⟨(R u57 Z2089 57),(R (R Z5776 u106 106) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6953,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4674,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1407 32),Z5305,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2347 u111 111),(R Z5861 u124 124),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3472,Z7439,Z3472,Z3472⟩⟩,⟨⟨(R Z620 u15 15),(R Z4815 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1703 65),(R Z5528 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6226,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3760,(R Z7773 u111 111),Z3760,Z3760⟩⟩,⟨⟨(R u91 Z952 91),(R Z4893 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1913 117),(R (R Z5669 u106 106) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2883 u64 64),Z6606,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4020 u78 78)⟩⟩,⟨⟨⟨Z175,Z4524,Z175,Z175⟩,⟨(R u32 Z1197 32),Z5200,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2162 u46 46),(R Z5796 u112 112),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3235 u64 64),Z7056,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4720 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5338,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2418,Z5978,Z2418,Z2418⟩,⟨Z3595,(R Z7482 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u30 Z666 30),(R Z4843 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1787,(R Z5545 u106 106),Z1787,Z1787⟩,⟨(R u117 Z2737 117),Z6306,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3806,Z7818,Z3806,Z3806⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5066 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1970,Z5700,Z1970,Z1970⟩,⟨(R u121 Z2934 121),(R Z6674 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4151 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z5114,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2025 u111 111),(R Z5736 u112 112),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2956 57),Z6743,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4578 u106 106) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5265 u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2243,(R Z5822 u112 112),Z2243,Z2243⟩,⟨Z3351,(R (R Z7171 u64 64) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4768 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u32 Z1562 32),(R Z5387 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2582,Z6070,Z2582,Z2582⟩,⟨Z3684,(R Z7659 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u32 Z777 32),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1833 4),(R Z5567 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),Z6406,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3866,(R (R Z7852 u64 64) u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4380,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1129,(R (R Z5150 u106 106) u112 112),Z1129,Z1129⟩,⟨Z2055,(R (R Z5758 u106 106) u124 124),Z2055,Z2055⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6828 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4612 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1340 u94 94),Z5287,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z5847 u112 112) u120 120) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3417,(R Z7342 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z577 68),(R Z4788 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1612 32),Z5407,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2666,(R Z6154 u46 46),Z2666,Z2666⟩,⟨Z3729,(R (R Z7686 u64 64) u111 111),Z3729,Z3729⟩⟩,⟨⟨Z899,(R Z4881 u78 78),Z899,Z899⟩,⟨Z1871,(R Z5584 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2820 53),Z6502,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4470,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,(R (R Z5174 u112 112) u120 120),Z1176,Z1176⟩,⟨(R u121 Z2121 121),(R Z5781 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3196,(R Z6981 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z378 68),Z4686,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1423 91),(R Z5310 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z5866 u124 124),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3493,Z7455,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4819 u78 78) u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1734,Z5533,Z1734,Z1734⟩,⟨(R (R Z2717 u120 120) u124 124),Z6246,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3775,(R Z7788 u111 111),Z3775,Z3775⟩⟩,⟨⟨Z966,(R Z4897 u78 78),Z966,Z966⟩,⟨Z1937,(R Z5676 u120 120),Z1937,Z1937⟩,⟨(R u57 Z2917 57),Z6622,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4536,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1229 u96 96),(R Z5225 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2198,(R Z5801 u112 112),Z2198,Z2198⟩,⟨(R Z3258 u111 111),Z7077,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z461,Z4732,Z461,Z461⟩,⟨(R u30 Z1505 30),Z5355,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2463,Z5998,Z2463,Z2463⟩,⟨Z3620,(R Z7488 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z734 79),(R Z4848 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1797,(R Z5549 u106 106),Z1797,Z1797⟩,⟨(R u117 Z2742 117),Z6330,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3827,(R Z7826 u64 64),Z3827,Z3827⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5078 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,(R Z5708 u106 106),Z1977,Z1977⟩,⟨(R u121 Z2939 121),(R Z6686 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4174 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4198,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z5103,Z1023,Z1023⟩,⟨Z1992,Z5717,Z1992,Z1992⟩,⟨(R u121 Z2945 121),(R (R Z6700 u46 46) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4547,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z5231 u120 120),Z1235,Z1235⟩,⟨Z2215,Z5809,Z2215,Z2215⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7117 u64 64),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4757 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5368,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R Z2479 u64 64),(R Z6018 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3641,Z7576,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z743 79),(R Z4853 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1813,(R Z5556 u124 124),Z1813,Z1813⟩,⟨(R u117 Z2749 117),Z6350,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3833,(R (R Z7837 u46 46) u111 111),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4274 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1090 30),(R Z5131 u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2030,(R Z5744 u124 124),Z2030,Z2030⟩,⟨(R u57 Z3000 57),Z6767,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4592,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u30 Z1299 30),(R (R Z5273 u106 106) u120 120),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2256,(R Z5829 u124 124),Z2256,Z2256⟩,⟨Z3359,(R Z7280 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z548 4),(R Z4775 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u79 Z1593 79),(R Z5393 u120 120),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2610,(R Z6086 u46 46),Z2610,Z2610⟩,⟨Z3707,(R Z7674 u46 46),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z840 65),(R Z4870 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5572,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2786 117),Z6442,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4398,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,Z5157,Z1137,Z1137⟩,⟨(R Z2078 u112 112),(R (R Z5769 u106 106) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3078 u64 64),(R Z6874 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4620,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1388 91),(R (R Z5294 u112 112) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2320 u46 46),(R Z5852 u112 112),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3430,(R Z7397 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z587 68),(R Z4793 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1623 32),Z5417,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2672,Z6178,Z2672,Z2672⟩,⟨Z3738,(R Z7720 u111 111),Z3738,Z3738⟩⟩,⟨⟨Z915,(R (R (R Z4886 u78 78) u112 112) u124 124),Z915,Z915⟩,⟨(R u53 Z1891 53),(R Z5659 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2845 117),Z6526,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4506,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,(R Z5183 u120 120),Z1181,Z1181⟩,⟨(R Z2131 u106 106),(R (R Z5787 u106 106) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3208 u94 94),Z7010,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u1 Z398 1),Z4701,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1455 30),Z5331,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2404,(R Z5872 u124 124),Z2404,Z2404⟩,⟨Z3531,Z7474,Z3531,Z3531⟩⟩,⟨⟨Z654,(R Z4824 u78 78),Z654,Z654⟩,⟨Z1750,(R Z5538 u120 120),Z1750,Z1750⟩,⟨(R u53 Z2726 53),Z6274,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3784,Z7797,Z3784,Z3784⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4902 u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,(R Z5683 u120 120),Z1954,Z1954⟩,⟨(R u57 Z2927 57),(R Z6642 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4218,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),Z5107,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2003,(R Z5722 u124 124),Z2003,Z2003⟩,⟨(R u57 Z2949 57),Z6722,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z242,(R Z4554 u106 106),Z242,Z242⟩,⟨(R u57 Z1254 57),(R Z5248 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2236 u111 111),(R Z5813 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7152,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4761 u78 78) u112 112),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z5375 u106 106) u112 112),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6034,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3647,Z7637,Z3647,Z3647⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4857 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1817,Z5560,Z1817,Z1817⟩,⟨(R u53 Z2754 53),Z6374,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3854,(R Z7842 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4290,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,Z5140,Z1118,Z1118⟩,⟨Z2038,(R Z5748 u120 120),Z2038,Z2038⟩,⟨(R u57 Z3011 57),Z6781,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z321 79),Z4598,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1328,(R Z5278 u112 112),Z1328,Z1328⟩,⟨Z2264,(R Z5834 u120 120),Z2264,Z2264⟩,⟨Z3382,Z7301,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z557 4),(R Z4779 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1597 91),(R Z5398 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2634,Z6110,Z2634,Z2634⟩,⟨Z3713,(R Z7678 u46 46),Z3713,Z3713⟩⟩,⟨⟨Z864,(R Z4874 u78 78),Z864,Z864⟩,⟨(R u68 Z1857 68),(R Z5577 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2807 53),Z6469,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4404,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1152,Z5163,Z1152,Z1152⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5773 u106 106) u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4658 u112 112) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1392 91),Z5301,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2344 u111 111),(R Z5858 u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3469,(R Z7431 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z599,(R Z4797 u78 78),Z599,Z599⟩,⟨(R u65 Z1694 65),Z5524,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2681,Z6214,Z2681,Z2681⟩,⟨Z3756,(R Z7726 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4890 u78 78) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1907 117),(R (R Z5665 u106 106) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2878,(R Z6598 u64 64),Z2878,Z2878⟩,(R (R Z4010 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4515 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1187 32),(R Z5190 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2159 u46 46),(R Z5793 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3232 u64 64),(R Z7028 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4714 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u94 94),Z5335,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2412,Z5966,Z2412,Z2412⟩,⟨Z3550,(R Z7479 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R u30 Z660 30),(R Z4840 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1763 u106 106),(R Z5542 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2732 53),Z6294,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3799,Z7810,Z3799,Z3799⟩⟩,⟨⟨(R u4 Z989 4),(R Z5063 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1965,(R Z5691 u112 112),Z1965,Z1965⟩,⟨(R u121 Z2931 121),(R Z6662 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4234,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R Z5111 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2016,Z5730,Z2016,Z2016⟩,⟨(R u57 Z2953 57),Z6733,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z251,(R Z4571 u106 106),Z251,Z251⟩,⟨(R u121 Z1271 121),Z5259,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u111 111),(R Z5817 u112 112),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3331,(R Z7164 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z523,(R (R Z4765 u78 78) u124 124),Z523,Z523⟩,⟨Z1553,(R Z5381 u106 106),Z1553,Z1553⟩,⟨Z2560,Z6050,Z2560,Z2560⟩,⟨Z3674,Z7655,Z3674,Z3674⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z4861 u78 78) u106 106) u112 112),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u4 Z1827 4),Z5564,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),Z6382,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3861,(R Z7848 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4310,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1126 u94 94),Z5147,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2050,(R (R Z5754 u106 106) u112 112),Z2050,Z2050⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6792 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z334,(R Z4606 u120 120),Z334,Z334⟩,⟨(R Z1337 u94 94),Z5283,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z5843 u112 112) u120 120),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3390,(R Z7306 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z564 4),(R Z4783 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5403,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2661,Z6142,Z2661,Z2661⟩,⟨Z3722,(R (R Z7682 u46 46) u111 111),Z3722,Z3722⟩⟩,⟨⟨Z887,(R Z4878 u78 78),Z887,Z887⟩,⟨(R u68 Z1863 68),(R (R Z5581 u120 120) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),(R Z6489 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4414,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,(R Z5168 u120 120),Z1161,Z1161⟩,⟨(R u57 Z2093 57),(R Z5777 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4676,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1413 32),Z5306,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2382,Z5862,Z2382,Z2382⟩,⟨Z3488,(R Z7440 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4816 u78 78) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1712,Z5530,Z1712,Z1712⟩,⟨(R (R Z2714 u120 120) u124 124),Z6234,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3761,Z7782,Z3761,Z3761⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4894 u78 78) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1914 117),(R Z5670 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2884 u64 64),Z6610,(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4526 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1205,(R Z5201 u112 112),Z1205,Z1205⟩,⟨Z2189,(R (R Z5798 u112 112) u120 120),Z2189,Z2189⟩,⟨Z3237,(R Z7067 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z436,(R Z4722 u124 124),Z436,Z436⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5339,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R Z2423 u15 15),Z5982,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3596,(R (R Z7483 u46 46) u111 111),Z3596,Z3596⟩⟩,⟨⟨(R u30 Z669 30),(R Z4844 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1788,(R Z5546 u106 106),Z1788,Z1788⟩,⟨(R u117 Z2738 117),Z6318,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3808,(R Z7820 u111 111),Z3808,Z3808⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5070 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1971,(R Z5703 u120 120),Z1971,Z1971⟩,⟨(R u121 Z2936 121),(R Z6678 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4247,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5127,Z1076,Z1076⟩,⟨Z2026,(R Z5737 u112 112),Z2026,Z2026⟩,⟨(R u121 Z2977 121),(R Z6744 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4582 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),Z5266,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z5823,Z2245,Z2245⟩,⟨Z3352,(R Z7172 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z532 79),(R Z4770 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1568,Z5388,Z1568,Z1568⟩,⟨Z2585,Z6074,Z2585,Z2585⟩,⟨Z3689,(R Z7663 u46 46),Z3689,Z3689⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4866 u78 78) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1834 4),(R (R Z5568 u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),Z6418,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4382 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1131,(R (R Z5153 u106 106) u120 120),Z1131,Z1131⟩,⟨Z2056,(R Z5759 u106 106),Z2056,Z2056⟩,⟨Z3072,Z6850,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z341 4),Z4614,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1372 91),(R Z5288 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2295,(R (R Z5848 u112 112) u120 120),Z2295,Z2295⟩,⟨Z3422,(R Z7385 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4789 u78 78) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1614 32),(R Z5408 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2667,(R Z6158 u111 111),Z2667,Z2667⟩,⟨Z3732,(R Z7687 u64 64),Z3732,Z3732⟩⟩,⟨⟨Z908,(R Z4882 u78 78),Z908,Z908⟩,⟨(R u53 Z1874 53),(R Z5585 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),Z6506,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4478,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,(R (R Z5175 u112 112) u124 124),Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R (R (R Z5783 u106 106) u120 120) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3198,Z7001,Z3198,Z3198⟩⟩,⟨⟨(R u68 Z379 68),Z4690,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5312,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5867 u124 124),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3498,Z7456,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z640 79),(R Z4820 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1735,Z5534,Z1735,Z1735⟩,⟨(R (R Z2718 u120 120) u124 124),Z6250,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3776,(R (R Z7791 u46 46) u111 111),Z3776,Z3776⟩⟩,⟨⟨Z970,(R (R (R Z4898 u78 78) u120 120) u124 124),Z970,Z970⟩,⟨(R Z1945 u46 46),(R Z5677 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2920 57),(R Z6626 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4538 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5226,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2207,(R Z5804 u124 124),Z2207,Z2207⟩,⟨Z3259,(R Z7079 u111 111),Z3259,Z3259⟩⟩,⟨⟨Z462,(R Z4751 u78 78),Z462,Z462⟩,⟨(R u30 Z1506 30),(R Z5356 u112 112),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2472,Z6002,Z2472,Z2472⟩,⟨Z3632,Z7510,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4849 u78 78) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1802,Z5551,Z1802,Z1802⟩,⟨(R u117 Z2744 117),(R Z6334 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3828,(R (R Z7831 u64 64) u111 111),Z3828,Z3828⟩⟩,⟨⟨(R u68 Z1012 68),Z5079,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1982,(R (R Z5710 u106 106) u112 112),Z1982,Z1982⟩,⟨(R u121 Z2940 121),(R (R Z6690 u46 46) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4178 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4206,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),Z5104,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1995,(R Z5718 u112 112),Z1995,Z1995⟩,⟨Z2946,(R Z6702 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z219 65),Z4548,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R Z5232 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z5810,Z2224,Z2224⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7139,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4758 u78 78) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5369 u120 120),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6022,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3642,(R Z7577 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z745 79),(R Z4854 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,Z5557,Z1814,Z1814⟩,⟨(R u117 Z2751 117),Z6354,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3835,(R (R Z7839 u46 46) u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4278,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1093 30),(R Z5134 u120 120),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2032,Z5745,Z2032,Z2032⟩,⟨(R u57 Z3001 57),Z6773,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4593 u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u30 Z1300 30),(R (R Z5274 u106 106) u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2258,Z5830,Z2258,Z2258⟩,⟨Z3373,(R Z7284 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z551 4),(R Z4776 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1594,Z5395,Z1594,Z1594⟩,⟨Z2611,Z6094,Z2611,Z2611⟩,⟨Z3708,(R Z7675 u111 111),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z843 65),(R Z4871 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R Z5573 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),Z6450,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4401,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1143,(R Z5158 u112 112),Z1143,Z1143⟩,⟨(R Z2079 u120 120),(R (R (R Z5770 u106 106) u112 112) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6875 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4622 u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1389 91),(R Z5296 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2321,(R Z5854 u124 124),Z2321,Z2321⟩,⟨Z3441,Z7428,Z3441,Z3441⟩⟩,⟨⟨(R u68 Z589 68),(R Z4794 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5521,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2677,Z6202,Z2677,Z2677⟩,⟨Z3739,(R Z7722 u64 64),Z3739,Z3739⟩⟩,⟨⟨Z917,(R (R Z4887 u78 78) u112 112),Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z5660 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2846 117),Z6570,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4508,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R (R Z5187 u120 120) u124 124),Z1182,Z1182⟩,⟨Z2138,(R Z5788 u106 106),Z2138,Z2138⟩,⟨(R Z3209 u94 94),(R Z7013 u111 111),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z415 65),Z4703,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1473,Z5332,Z1473,Z1473⟩,⟨Z2406,Z5954,Z2406,Z2406⟩,⟨Z3536,(R Z7475 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R u30 Z655 30),(R Z4825 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1760 u106 106),(R Z5539 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2728 53),(R Z6278 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3786,(R Z7800 u111 111),Z3786,Z3786⟩⟩,⟨⟨(R u4 Z984 4),(R Z4903 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1959,(R Z5687 u112 112),Z1959,Z1959⟩,⟨(R u57 Z2928 57),Z6646,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4220,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),(R Z5108 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2007,Z5724,Z2007,Z2007⟩,⟨(R u57 Z2950 57),Z6724,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z248,(R Z4555 u106 106),Z248,Z248⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5249,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2237 u111 111),(R Z5814 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7159 u46 46),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4762 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R (R Z5378 u106 106) u120 120),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6038,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3651,Z7641,Z3651,Z3651⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4858 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1818,Z5561,Z1818,Z1818⟩,⟨(R u53 Z2755 53),Z6377,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3858,(R (R Z7843 u46 46) u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4298 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1123 u94 94),(R Z5141 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,(R Z5749 u120 120),Z2044,Z2044⟩,⟨(R u57 Z3013 57),Z6787,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4600,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1330,Z5279,Z1330,Z1330⟩,⟨Z2267,(R Z5835 u124 124),Z2267,Z2267⟩,⟨Z3384,Z7302,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4780 u78 78) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R Z5399 u112 112) u120 120),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2635,Z6114,Z2635,Z2635⟩,⟨Z3716,(R Z7679 u111 111),Z3716,Z3716⟩⟩,⟨⟨Z877,(R Z4875 u78 78),Z877,Z877⟩,⟨(R u68 Z1859 68),(R Z5578 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),Z6470,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4406 u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1153,Z5164,Z1153,Z1153⟩,⟨Z2083,(R Z5774 u106 106),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6914 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4660 u112 112) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1393 91),(R Z5303 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2345 u111 111),(R Z5859 u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3470,(R Z7433 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z609,(R Z4798 u78 78),Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z5525 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2689,(R Z6218 u46 46),Z2689,Z2689⟩,⟨Z3758,(R (R Z7729 u46 46) u64 64),Z3758,Z3758⟩⟩,⟨⟨(R u91 Z945 91),(R (R Z4891 u78 78) u124 124),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1909 117),(R Z5666 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2880 u64 64),(R Z6600 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4012 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4518,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1190 32),(R Z5191 u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2160,Z5794,Z2160,Z2160⟩,⟨(R Z3233 u64 64),(R (R Z7035 u64 64) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4716 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u94 94),(R Z5336 u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2413,Z5970,Z2413,Z2413⟩,⟨Z3585,(R Z7480 u111 111),Z3585,Z3585⟩⟩,⟨⟨Z663,(R Z4841 u78 78),Z663,Z663⟩,⟨Z1765,(R Z5543 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2735 53),Z6298,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3801,(R (R Z7812 u46 46) u111 111),Z3801,Z3801⟩⟩,⟨⟨(R u4 Z990 4),Z5064,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1966,(R Z5692 u112 112),Z1966,Z1966⟩,⟨(R u121 Z2932 121),Z6666,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4238 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),(R Z5112 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2022,Z5731,Z2022,Z2022⟩,⟨(R u57 Z2954 57),Z6736,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z254,(R (R Z4574 u106 106) u120 120),Z254,Z254⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5260,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2241 u111 111),(R (R Z5819 u112 112) u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3337,(R Z7166 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z526 79),(R Z4766 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 Z1555 32),Z5382,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,Z6054,Z2576,Z2576⟩,⟨Z3675,(R Z7657 u111 111),Z3675,Z3675⟩⟩,⟨⟨Z758,(R (R Z4862 u78 78) u106 106),Z758,Z758⟩,⟨(R u4 Z1828 4),Z5565,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),(R Z6386 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3862,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4374,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1127 u94 94),(R Z5148 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,(R Z5756 u106 106),Z2052,Z2052⟩,⟨(R u121 Z3039 121),(R Z6825 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4608 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,Z5284,Z1338,Z1338⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5844 u112 112) u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3412,Z7334,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z566 4),(R Z4785 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5404 u120 120),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2663,Z6146,Z2663,Z2663⟩,⟨Z3725,(R (R Z7684 u46 46) u64 64),Z3725,Z3725⟩⟩,⟨⟨Z888,(R (R Z4879 u78 78) u120 120),Z888,Z888⟩,⟨(R u68 Z1864 68),(R Z5582 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),(R Z6490 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4418,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,Z5171,Z1163,Z1163⟩,⟨(R u57 Z2095 57),(R (R Z5779 u106 106) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3158,Z6976,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z373 68),(R Z4678 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1418 u27 27),(R Z5308 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5864 u120 120),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3489,(R Z7441 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z637 79),(R Z4817 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1720,Z5531,Z1720,Z1720⟩,⟨(R Z2715 u120 120),Z6238,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3762,(R Z7784 u111 111),Z3762,Z3762⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4895 u78 78) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1917 117),(R Z5671 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2885 u64 64),(R Z6614 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4530,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1209,Z5223,Z1209,Z1209⟩,⟨Z2194,(R (R Z5799 u112 112) u124 124),Z2194,Z2194⟩,⟨Z3244,Z7070,Z3244,Z3244⟩⟩,⟨⟨Z440,(R Z4726 u124 124),Z440,Z440⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5352,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2459,Z5986,Z2459,Z2459⟩,⟨Z3613,(R (R Z7485 u46 46) u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4845 u78 78) u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1789,(R (R Z5547 u106 106) u120 120),Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z6322,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3823,(R Z7822 u64 64),Z3823,Z3823⟩⟩,⟨⟨(R u68 Z1006 68),Z5072,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1973,(R Z5704 u120 120),Z1973,Z1973⟩,⟨(R u121 Z2937 121),Z6682,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4162 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4258,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z5128 u106 106),Z1077,Z1077⟩,⟨(R Z2027 u111 111),(R Z5740 u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2979 121),(R Z6745 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4584 u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1280 121),Z5267,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z5824 u120 120),Z2248,Z2248⟩,⟨Z3353,(R Z7199 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z535 91),(R Z4772 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1590 91),Z5389,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2607,Z6077,Z2607,Z2607⟩,⟨Z3691,(R Z7666 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4867 u78 78) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1836 4),(R (R Z5569 u112 112) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),Z6422,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4384 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1132,(R (R Z5154 u106 106) u124 124),Z1132,Z1132⟩,⟨Z2057,(R Z5760 u106 106),Z2057,Z2057⟩,⟨(R Z3073 u64 64),(R Z6853 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4615,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1373 91),(R Z5289 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2316 u46 46),(R (R Z5849 u112 112) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3424,(R Z7387 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z581 68),(R Z4790 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5409 u124 124),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2668,Z6162,Z2668,Z2668⟩,⟨Z3733,(R Z7704 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z911,(R (R Z4883 u78 78) u112 112),Z911,Z911⟩,⟨(R u53 Z1879 53),Z5586,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),Z6510,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3985 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4482,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,(R Z5176 u112 112),Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R (R Z5784 u106 106) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3205,Z7003,Z3205,Z3205⟩⟩,⟨⟨Z387,(R Z4694 u120 120),Z387,Z387⟩,⟨Z1447,Z5328,Z1447,Z1447⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z5868,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3500,(R Z7458 u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z641 79),(R Z4821 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1736,(R Z5535 u112 112),Z1736,Z1736⟩,⟨(R u53 Z2721 53),Z6262,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3778,(R (R Z7793 u46 46) u64 64),Z3778,Z3778⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4899 u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1947,Z5678,Z1947,Z1947⟩,⟨(R u57 Z2921 57),Z6630,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4540 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5227,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2210,Z5805,Z2210,Z2210⟩,⟨(R Z3260 u111 111),(R Z7081 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z464,(R Z4752 u78 78),Z464,Z464⟩,⟨(R u30 Z1507 30),(R Z5359 u120 120),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6006,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3633,(R Z7511 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z737 79),(R Z4850 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1803,(R Z5552 u112 112),Z1803,Z1803⟩,⟨(R u117 Z2745 117),(R Z6338 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3829,(R Z7833 u46 46),Z3829,Z3829⟩⟩,⟨⟨(R u68 Z1013 68),Z5080,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R (R Z5713 u106 106) u120 120),Z1984,Z1984⟩,⟨(R u121 Z2942 121),(R Z6694 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27709 ok27709)
