import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29299 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646432673799) (lf 90117) (lf 90117)) (node (lf 10847144907794660253702) (lf 9298194927933650157598) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980235) (lf 15235530912) (lf 13758980235) (lf 13758980235)) (node (lf 111830139851395718072385586) (lf 120959433703492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1384601) (lf 138547391594560) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 1135009369000984634) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 1022431477910601798) (lf 1761491) (lf 1761491)) (node (lf 140754468946108) (lf 1153049061244076102) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14026940557) (lf 1134993975837704220) (lf 14026940557) (lf 14026940557)) (node (lf 1515689) (lf 1117005965339394126) (lf 1515689) (lf 1515689)) (node (lf 1558312547386998810) (lf 122060555780108) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3195173)) (node (node (lf 102265185853578) (lf 125351037239324) (lf 102265185853578) (lf 102265185853578)) (node (lf 4765294659) (lf 138003608600588) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899593) (lf 1153024868766679062) (lf 136904835899593) (lf 136904835899593)) (lf 3391845))) (node (node (node (lf 1597573) (lf 1134993976442454046) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 1135002771931004974) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 1022424878693253158) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 1153018272636338212) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476885643) (lf 1026938371710943318) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 963883575726948416) (lf 1450033) (lf 1450033)) (node (lf 120960776290452) (lf 140754334384208) (lf 120960776290452) (lf 120960776290452)) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 927843783054671900) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 9150621006130030886998) (lf 105016045559963) (lf 105016045559963)) (node (lf 23623114832) (lf 122056529264654) (lf 23623114832) (lf 23623114832)) (lf 3309881)) (node (node (lf 88521357615247) (lf 783713200876404766) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412634141899923931268) (lf 140752723230734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859787) (lf 122056529362970) (lf 1859787) (lf 1859787)) (lf 3375481))) (node (node (node (lf 1220741) (lf 1135002772669693998) (lf 1220741) (lf 1220741)) (node (lf 1532075) (lf 1144009971320225838) (lf 1532075) (lf 1532075)) (node (lf 131406606508239) (lf 124809469362224) (lf 131406606508239) (lf 131406606508239)) (node (lf 13872496543863466033208) (lf 1153029268558086192) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 43433863667727) (lf 139646433230855) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685090981) (lf 139646433230912) (lf 12685090981) (lf 12685090981)) (node (lf 119311441649815) (lf 140753059471464) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 136347495432220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091067) (lf 1117019159478976608) (lf 16980091067) (lf 16980091067)) (node (lf 127558718603428) (lf 747685509006147604) (lf 127558718603428) (lf 127558718603428)) (lf 3342661)) (node (node (lf 122608365592727) (lf 927828389891932190) (lf 122608365592727) (lf 122608365592727)) (node (lf 8486466157489772093574) (lf 137999447932950) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958119) (lf 120957286219812) (lf 1958119) (lf 1958119)) (lf 3383707))) (node (node (node (lf 335889) (lf 112159112134720) (lf 335889) (lf 335889)) (node (lf 12684927117) (lf 8486421110491804434490) (lf 12684927117) (lf 12684927117)) (node (lf 1712209) (lf 140754334220348) (lf 1712209) (lf 1712209)) (node (lf 1121531562716496056) (lf 1153029269363392572) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 7600842263877932630150) (lf 1144050653854679160) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577454247) (lf 112156629221452) (lf 16577454247) (lf 16577454247)) (node (lf 66526963769431) (lf 846764700271607820) (lf 66526963769431) (lf 66526963769431)) (lf 3178773)) (node (node (lf 14563942553) (lf 1117005965339246620) (lf 14563942553) (lf 14563942553)) (node (lf 105015911243935) (lf 1022399588180606988) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870068535266394278) (lf 747685509140365334) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211609)) (node (node (lf 11208532131) (lf 9150512888952648220702) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 124809334964250) (lf 15638012103) (lf 15638012103)) (node (lf 17248886961) (lf 972878685319921720) (lf 17248886961) (lf 17248886961)) (lf 9060220956)))) (node (node (node (node (lf 155655) (lf 837756401035460638) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 837765192497971246) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 17181925536) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 120960239009872) (lf 2056419) (lf 2056419))) (node (node (lf 1138699) (lf 963882479503720524) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 1116994970223116346) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 124809335324742) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902529086) (lf 140752388292696) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7674638256168252850316) (lf 918829986595848220) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 9150621001731984375886) (lf 16711622809) (lf 16711622809)) (node (lf 16913244364) (lf 720657313769357326) (lf 16913244364) (lf 16913244364)) (lf 3162407)) (node (node (lf 33537051025429) (lf 139646433230876) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624729795) (lf 1022398488803180558) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 999907978994302998) (lf 909421) (lf 909421)) (lf 3424615))) (node (node (node (lf 1335435) (lf 837765197128482862) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 927837187193028654) (lf 12416524455) (lf 12416524455)) (node (lf 990906280989720716) (lf 138003474595878) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712130775) (lf 1153049058962374692) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 6443188231) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1369129474381430800) (lf 1144027563506122816) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1761367) (lf 1044959922616074328) (lf 1761367) (lf 1761367)) (lf 17249050873)) (node (node (lf 1220755) (lf 1026922976333217820) (lf 1220755) (lf 1220755)) (node (lf 1126004373065261210) (lf 125351037239386) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 843875) (lf 7674638246268285353998) (lf 843875) (lf 843875)) (lf 3506491)) (node (node (lf 105014166282391) (lf 9371729702649489375262) (lf 105014166282391) (lf 105014166282391)) (node (lf 56630687948871) (lf 1130504671472320532) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 990893083426488346) (lf 1663147) (lf 1663147)) (lf 3473785))) (node (node (node (lf 122887) (lf 927843786745823290) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 9298276001523035996206) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 1022424879901212728) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956299993) (lf 122060556075056) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 81605370723245044590043142) (lf 1135032459349426276) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103366442385556) (lf 1144040757645852736) (lf 103366442385556) (lf 103366442385556)) (node (lf 135804653068487) (lf 7010402336126691033100) (lf 135804653068487) (lf 135804653068487)) (lf 3326217)) (node (node (lf 5972893719) (lf 112156226453532) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244511) (lf 1144050653250650208) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731273252903) (lf 120957017686036) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 8191210140627843104918) (lf 1026907583170478110) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436416071) (lf 1022424877619511318) (lf 5436416071) (lf 5436416071)) (node (lf 17114718439) (lf 1044926383753330726) (lf 17114718439) (lf 17114718439)) (lf 3506559))) (node (node (node (lf 79791760605869320014184452) (lf 117656670355520) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103365502861452) (lf 8486430117691059191866) (lf 103365502861452) (lf 103365502861452)) (node (lf 12396576851988690042896) (lf 124809469476926) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007675) (lf 1153040264479834172) (lf 1007675) (lf 1007675))) (node (node (lf 1140973581) (lf 1144052852877934716) (lf 1140973581) (lf 1140973581)) (node (lf 135252682408102) (lf 1144026463994642508) (lf 135252682408102) (lf 135252682408102)) (node (lf 12691900403601495359512) (lf 120957017620492) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293461)) (node (node (lf 32437673631771) (lf 117654187327516) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 1022407284762116108) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498697) (lf 855771900197453846) (lf 57731273498697) (lf 57731273498697)) (lf 3391835)) (node (node (lf 1315073083908046852) (lf 9298122870339612098590) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14564335817) (lf 124805576917028) (lf 14564335817) (lf 14564335817)) (node (lf 140753462165680) (lf 140749837697080) (lf 140753462165680) (lf 140753462165680)) (lf 9060433948)))) (node (node (node (node (lf 286731) (lf 918821194462494750) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 8412553062806469427246) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301387) (lf 1022424878559035428) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389599349) (lf 1044953871544025176) (lf 8389599349) (lf 8389599349))) (node (node (lf 5033385995) (lf 1135019265209892940) (lf 5033385995) (lf 5033385995)) (node (lf 131403384938639) (lf 9371972912422530613306) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832787653) (lf 140752723689542) (lf 14832787653) (lf 14832787653)) (lf 141304358953183)) (node (node (lf 1812127763) (lf 95663954444316) (lf 1812127763) (lf 1812127763)) (node (lf 33539064487963) (lf 9372081009808703979598) (lf 33539064487963) (lf 33539064487963)) (node (lf 140202699514015) (lf 720660612304289806) (lf 140202699514015) (lf 140202699514015)) (lf 3309863)) (node (node (lf 1279055281468375052) (lf 1144039658134208540) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1613893) (lf 137999447867406) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 792721505682587674) (lf 909355) (lf 909355)) (lf 3342697))) (node (node (node (lf 1597603) (lf 963865986829303854) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 9150548926545760272430) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551622) (lf 140754334040102) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2089207) (lf 122060555993126) (lf 2089207) (lf 2089207))) (node (node (lf 9731940491) (lf 138547391594586) (lf 9731940491) (lf 9731940491)) (node (lf 11879702673) (lf 1135024762163740736) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419007622332438) (lf 16846143708) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227907)) (node (node (lf 84023517438318590189256710) (lf 1144016568389681180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548349) (lf 139646433230938) (lf 1548349) (lf 1548349)) (node (lf 1859747) (lf 1153025967741452302) (lf 1859747) (lf 1859747)) (lf 3375425)) (node (node (lf 122608365609119) (lf 837756398149779486) (lf 122608365609119) (lf 122608365609119)) (node (lf 118211393167559) (lf 1022431474555158548) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501005) (lf 7969849208440028119066) (lf 8389501005) (lf 8389501005)) (lf 3375485))) (node (node (node (lf 1171591) (lf 1026922978548154426) (lf 1171591) (lf 1171591)) (node (lf 12685025451) (lf 102261024358458) (lf 12685025451) (lf 12685025451)) (node (lf 131405532684431) (lf 138003608961080) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775325369) (lf 990895284463042616) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 96217938927759) (lf 1117019160485757030) (lf 96217938927759) (lf 96217938927759)) (node (lf 12617810068) (lf 927853679867445324) (lf 12617810068) (lf 12617810068)) (node (lf 9076798002144061571270) (lf 720658413146783756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260685)) (node (node (lf 10268893333) (lf 1117004865827602460) (lf 10268893333) (lf 10268893333)) (node (lf 69823350956063) (lf 9372081021903331885156) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407277777095) (lf 1153018271562596372) (lf 131407277777095) (lf 131407277777095)) (lf 3490127)) (node (node (lf 88521290481808) (lf 1144001175226941470) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973286981) (lf 124809469149206) (lf 5973286981) (lf 5973286981)) (node (lf 17114718383) (lf 882802294725836848) (lf 17114718383) (lf 17114718383)) (lf 95660598853637))) (node (node (node (lf 1646727) (lf 8926265408) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 8412679170193105797178) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448465) (lf 140754334236734) (lf 14027448465) (lf 14027448465)) (node (lf 2072701) (lf 140752253861950) (lf 2072701) (lf 2072701))) (node (node (lf 5435957261) (lf 918821190502694940) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 8486466157483194499150) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 7231862344203410636812) (lf 14564384921) (lf 14564384921)) (lf 3227927)) (node (node (lf 50031738740763) (lf 1135024762163740700) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356260921) (lf 1022421578413490188) (lf 35738356260921) (lf 35738356260921)) (node (lf 108807751456828358694338600) (lf 122056529330198) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539291)) (node (node (lf 15369281699) (lf 1116979577060278302) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 124807187529788) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 972880884343177276) (lf 974965) (lf 974965)) (lf 126452897726492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870479077406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 95663551938606) (lf 3288670245) (lf 3288670245)) (node (lf 121509793849485) (lf 140752723410980) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523817079) (lf 17181671584) (lf 8523817079) (lf 8523817079))) (node (node (lf 13624254603) (lf 1026933973798649934) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 9298276008120105762874) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836757) (lf 124809335406672) (lf 14832836757) (lf 14832836757)) (lf 140204310257855)) (node (node (lf 10403111059) (lf 1135002771930857500) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 1117010363385905238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139652943691934) (lf 855771899660582926) (lf 139652943691934) (lf 139652943691934)) (lf 3309873)) (node (node (lf 34636696870927) (lf 1135043453861691420) (lf 34636696870927) (lf 34636696870927)) (node (lf 13758931139) (lf 124809334865934) (lf 13758931139) (lf 13758931139)) (node (lf 1958115) (lf 882793498230161434) (lf 1958115) (lf 1958115)) (lf 3482023))) (node (node (node (lf 172037) (lf 1035923580733145134) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 1026916379263762478) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 1022431476434206768) (lf 114912858300615) (lf 114912858300615)) (node (lf 2039929) (lf 1153022671488221232) (lf 2039929) (lf 2039929))) (node (node (lf 918813498284261508) (lf 136348368306272) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450153) (lf 139646433181760) (lf 1450153) (lf 1450153)) (node (lf 122610110881991) (lf 127558584352872) (lf 122610110881991) (lf 122610110881991)) (lf 3514795)) (node (node (lf 14429659287) (lf 6040322076) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311901) (lf 1144052852273938522) (lf 68723839311901) (lf 68723839311901)) (node (lf 107598678076773038304280612) (lf 140752387686414) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522881)) (node (node (lf 122606218076303) (lf 9150422816960100646942) (lf 122606218076303) (lf 122606218076303)) (node (lf 127008023109831) (lf 138003608666132) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927727) (lf 122060555894810) (lf 7449927727) (lf 7449927727)) (lf 3473789))) (node (node (node (lf 57349) (lf 1116994971095728186) (lf 57349) (lf 57349)) (node (lf 12684976269) (lf 1135009369000771642) (lf 12684976269) (lf 12684976269)) (node (lf 8781587041621250719886) (lf 1022424880169648188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136904835801273) (lf 140752253812792) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 113811198697611) (lf 1144040758250029158) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416508055) (lf 8486466156383682871372) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061472918) (lf 990876589812301836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 10805780629) (lf 113255738097692) (lf 10805780629) (lf 10805780629)) (node (lf 69823216607263) (lf 9372081032898448162936) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 140752253517844) (lf 128108608413863) (lf 128108608413863)) (lf 3408215)) (node (node (lf 88521290481808) (lf 9298077834343338311710) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047159881) (lf 124805308432410) (lf 7047159881) (lf 7047159881)) (node (lf 17248936145) (lf 1044931881311469616) (lf 17248936145) (lf 17248936145)) (lf 102263507337244))) (node (node (node (lf 1646725) (lf 126452763508800) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 102261024571450) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 124809469526084) (lf 1728595) (lf 1728595)) (node (lf 1711436586065690684) (lf 990910678565584966) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11879456911) (lf 86867861291036) (lf 11879456911) (lf 11879456911)) (node (lf 1405189058732695592) (lf 1026933971449757774) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 16711884953) (lf 990893082486964236) (lf 16711884953) (lf 16711884953)) (lf 3490077)) (node (node (lf 102815008776331) (lf 126450683035676) (lf 102815008776331) (lf 102815008776331)) (node (lf 11806208975238779568176) (lf 1022435872064864268) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257865) (lf 1153018271696814102) (lf 15638257865) (lf 15638257865)) (lf 3440993)) (node (node (lf 56628003282983) (lf 1116979577060327454) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107553867) (lf 124808529707088) (lf 6107553867) (lf 6107553867)) (node (lf 974899) (lf 140750106132540) (lf 974899) (lf 974899)) (lf 138547391594524))))) (node (node (node (node (node (lf 155653) (lf 139647037456412) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 9298275992726942973982) (lf 11745435815) (lf 11745435815)) (node (lf 13893198019) (lf 16846143648) (lf 13893198019) (lf 13893198019)) (node (lf 2056439) (lf 120959567921222) (lf 2056439) (lf 2056439))) (node (node (lf 1646745) (lf 138547525812288) (lf 1646745) (lf 1646745)) (node (lf 131403519221927) (lf 1144016568389943354) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728707) (lf 1130517868967493702) (lf 1728707) (lf 1728707)) (node (lf 139104999932092) (lf 122060556337232) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 11879587985) (lf 1144001175226662940) (lf 11879587985) (lf 11879587985)) (node (lf 1515673) (lf 1135020364117311566) (lf 1515673) (lf 1515673)) (node (lf 12765696388194831515674) (lf 140752253452300) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260709)) (node (node (lf 102264984453258) (lf 126450683084828) (lf 102264984453258) (lf 102264984453258)) (node (lf 5033730115) (lf 1044959917515800588) (lf 5033730115) (lf 5033730115)) (node (lf 16712016073) (lf 999903580947726358) (lf 16712016073) (lf 16712016073)) (lf 3424613))) (node (node (node (lf 1138823) (lf 1134993976576671774) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 1144009971319963694) (lf 7046897705) (lf 7046897705)) (node (lf 990906280989769924) (lf 1022425978204897318) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986798679) (lf 990893084097576996) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624369291) (lf 1035945571099918422) (lf 13624369291) (lf 13624369291)) (node (lf 35737416622097) (lf 113256140750912) (lf 35737416622097) (lf 35737416622097)) (node (lf 118761350267028) (lf 124809335472216) (lf 118761350267028) (lf 118761350267028)) (lf 141304359002361)) (node (node (lf 10182728842672787832836) (lf 963872580610506780) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399583387) (lf 9298194958719975735382) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556769360) (lf 1044923084010487822) (lf 193520556769360) (lf 193520556769360)) (lf 3359035)) (node (node (lf 105014166282395) (lf 783713202621235230) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630279) (lf 140754333843470) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 1044923084815794202) (lf 1859755) (lf 1859755)) (lf 3408249))) (node (node (node (lf 1351813) (lf 1144009971790233646) (lf 1351813) (lf 1351813)) (node (lf 1400971) (lf 9371972905825460846638) (lf 1400971) (lf 1400971)) (node (lf 122609573945487) (lf 138003608895536) (lf 122609573945487) (lf 122609573945487)) (node (lf 13872496543862660726840) (lf 1153030368069730352) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 81604190059559036492267526) (lf 139647037456480) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685090965) (lf 1135032458745249856) (lf 12685090965) (lf 12685090965)) (node (lf 122609976631495) (lf 140754334580840) (lf 122609976631495) (lf 122609976631495)) (lf 3227913)) (node (node (lf 1253401) (lf 138546787123228) (lf 1253401) (lf 1253401)) (node (lf 2072765) (lf 1135033558256894048) (lf 2072765) (lf 2072765)) (node (lf 1044961022799544484) (lf 846764700808478740) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211591)) (node (node (lf 122608365592719) (lf 963857187447767070) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486466157489704943750) (lf 1022407285433204758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2089199) (lf 828753601639153702) (lf 2089199) (lf 2089199)) (lf 3408255))) (node (node (node (lf 598033) (lf 112159246352448) (lf 598033) (lf 598033)) (node (lf 103365905563812) (lf 9298077849736501100602) (lf 103365905563812) (lf 103365905563812)) (node (lf 53331750412365) (lf 1022424880303865918) (lf 53331750412365) (lf 53331750412365)) (node (lf 1024123) (lf 1153030368875036732) (lf 1024123) (lf 1024123))) (node (node (lf 7600842271574581174406) (lf 1144052852273938437) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16577454231) (lf 1144026463994593356) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769417) (lf 855771899526365196) (lf 66526963769417) (lf 66526963769417)) (lf 3195157)) (node (node (lf 14564139161) (lf 1135020364117164060) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 1022401787203895308) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 792721505414152214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227993)) (node (node (lf 11476983971) (lf 9298086841542593069086) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 138003474497562) (lf 14027399365) (lf 14027399365)) (node (lf 15638077617) (lf 120958628397112) (lf 15638077617) (lf 15638077617)) (lf 112159246352412)))) (node (node (node (node (lf 286727) (lf 837756401169678366) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 7600896323561772761134) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 1022408385884373028) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 1044949473497514064) (lf 2056403) (lf 2056403))) (node (node (lf 1006739467) (lf 1026932874152804428) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 1135009369001033786) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832836819) (lf 124809469542470) (lf 14832836819) (lf 14832836819)) (node (lf 1720444884832141374) (lf 127558248792168) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1204243) (lf 927837185984806940) (lf 1204243) (lf 1204243)) (node (lf 16711622809) (lf 9298194954321929224270) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579599) (lf 720658413281001486) (lf 140202699579599) (lf 140202699579599)) (lf 3211559)) (node (node (lf 33537051025421) (lf 1035953265466703900) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161600707) (lf 1022399588314824718) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 122060555862038) (lf 893003) (lf 893003)) (lf 3457383))) (node (node (node (lf 1597579) (lf 95666437619758) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 8486430111093989425198) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 138003608813606) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 1153018272770555942) (lf 2040055) (lf 2040055))) (node (node (lf 81000833945388945089052676) (lf 9060483162) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681310224) (lf 117654187327552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106488855) (lf 140752723837016) (lf 48934106488855) (lf 48934106488855)) (lf 141304291885304)) (node (node (lf 1253525) (lf 1035930175722176540) (lf 1253525) (lf 1253525)) (node (lf 9224227824150619963546) (lf 126450683084890) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876195) (lf 1153018271159943182) (lf 1876195) (lf 1876195)) (lf 3522875)) (node (node (lf 122606352326807) (lf 837756396404949022) (lf 122606352326807) (lf 122606352326807)) (node (lf 98530627489893313900199942) (lf 1022424877485293588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030763894587562) (lf 990895282449776666) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 3539321))) (node (node (node (lf 188423) (lf 963872583764852794) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 9372080992216517935150) (lf 12550758563) (lf 12550758563)) (node (lf 122609439694991) (lf 1022431476971077688) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303956299961) (lf 140752253747248) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 81605370723245044522893318) (lf 1135032459483644004) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12617973924) (lf 1144050653250650176) (lf 12617973924) (lf 12617973924)) (node (lf 122609976533143) (lf 7231763265011608305676) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 3825410069) (lf 112156629106716) (lf 3825410069) (lf 3825410069)) (node (lf 69823350956091) (lf 1144052852273938528) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798918) (lf 122056529313812) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457357)) (node (node (lf 8191210140627843104910) (lf 1035914782559436830) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5973286983) (lf 1022425977131155478) (lf 5973286983) (lf 5973286983)) (node (lf 16040911055) (lf 828759099197292592) (lf 16040911055) (lf 16040911055)) (lf 3539327))) (node (node (node (lf 1187975) (lf 117653516058631) (lf 1187975) (lf 1187975)) (node (lf 103365905514636) (lf 9150512904345811009594) (lf 103365905514636) (lf 103365905514636)) (node (lf 14027448525) (lf 138003609010238) (lf 14027448525) (lf 14027448525)) (node (lf 2072827) (lf 140752253845564) (lf 2072827) (lf 2072827))) (node (node (lf 3288473615) (lf 783713199668314140) (lf 3288473615) (lf 3288473615)) (node (lf 135252682408086) (lf 9371972922318135263308) (lf 135252682408086) (lf 135252682408086)) (node (lf 12691900407449987383320) (lf 122056529248268) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326229)) (node (node (lf 50029859676187) (lf 1026938369496236060) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 1022408384273760268) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 882793497961725974) (lf 57731273498665) (lf 57731273498665)) (lf 3440987)) (node (node (lf 10773348921001831055364) (lf 86867861782558) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638077641) (lf 124805711134758) (lf 15638077641) (lf 15638077641)) (node (lf 130857454665904) (lf 855787294031331388) (lf 130857454665904) (lf 130857454665904)) (lf 9060483100)))) (node (node (node (node (lf 548875) (lf 927828393717252126) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 8486340039101441851438) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 1022425978070679588) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121131109) (lf 140751985180760) (lf 8121131109) (lf 8121131109))) (node (node (lf 9597722763) (lf 1144026464464650316) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 9150620990736868098106) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832787605) (lf 140754334302278) (lf 14832787605) (lf 14832787605)) (lf 141304358887647)) (node (node (lf 10134659219) (lf 1026916379263352860) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115739) (lf 117654187360342) (lf 34638576115739) (lf 34638576115739)) (node (lf 139652943757518) (lf 792721504877281294) (lf 139652943757518) (lf 139652943757518)) (lf 3457327)) (node (node (lf 1302559) (lf 1117019159478976540) (lf 1302559) (lf 1302559)) (node (lf 11953832472922519257092) (lf 1022413881966198798) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811051) (lf 828750302701617178) (lf 811051) (lf 811051)) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 95666437832750) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 9298122879135705120814) (lf 12416589993) (lf 12416589993)) (node (lf 100949364581849158054887438) (lf 1022418282294476848) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16577781975) (lf 140752253665318) (lf 16577781975) (lf 16577781975))) (node (node (lf 112709673787531) (lf 125353251864672) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450159) (lf 6443188288) (lf 1450159) (lf 1450159)) (node (lf 122610110882003) (lf 127558584336488) (lf 122610110882003) (lf 122610110882003)) (lf 3260675)) (node (node (lf 10256777027746147745798) (lf 112155286831132) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35738222026781) (lf 1144039658134208602) (lf 35738222026781) (lf 35738222026781)) (node (lf 57731139018789) (lf 999917874062229518) (lf 57731139018789) (lf 57731139018789)) (lf 3408193)) (node (node (lf 105014032031895) (lf 837756398552432670) (lf 105014032031895) (lf 105014032031895)) (node (lf 127007486189767) (lf 1130517865612050452) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 1153025968546758682) (lf 1957999) (lf 1957999)) (lf 3391869))) (node (node (node (lf 1237127) (lf 1026922978682372154) (lf 1237127) (lf 1237127)) (node (lf 11879669901) (lf 1026922976333267002) (lf 11879669901) (lf 11879669901)) (node (lf 131406606491791) (lf 140752723574840) (lf 131406606491791) (lf 131406606491791)) (node (lf 141303956185305) (lf 1153024871048380472) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 113810124972175) (lf 1135033558861054054) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819308711) (lf 963882476483821644) (lf 12819308711) (lf 12819308711)) (node (lf 8191327264458147414166) (lf 990874390789013516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293453)) (node (node (lf 10805780631) (lf 1135019264605519900) (lf 10805780631) (lf 10805780631)) (node (lf 34638576082975) (lf 9298276032309361573990) (lf 34638576082975) (lf 34638576082975)) (node (lf 131407277777063) (lf 1153024868632461332) (lf 131407277777063) (lf 131407277777063)) (lf 3211601)) (node (node (lf 88521290481808) (lf 7896125284738862252062) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028805) (lf 138003608682518) (lf 7047028805) (lf 7047028805)) (node (lf 16040714415) (lf 936845490254381104) (lf 16040714415) (lf 16040714415)) (lf 95666437472284))) (node (node (node (lf 1187973) (lf 9060483136) (lf 1187973) (lf 1187973)) (node (lf 34637904994319) (lf 8486466146488078221370) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432137) (lf 1022425980218163268) (lf 14027432137) (lf 14027432137)) (node (lf 1711436586065756268) (lf 140752388079678) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5436219409) (lf 927828389891653660) (lf 5436219409) (lf 5436219409)) (node (lf 66524816023593) (lf 9150548944137946316878) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762043081) (lf 7010510422517748121612) (lf 136903762043081) (lf 136903762043081)) (lf 3277079)) (node (node (lf 50031738707987) (lf 1144031961552699420) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356260913) (lf 1022424876948422668) (lf 35738356260913) (lf 35738356260913)) (node (lf 13282196222757233557544) (lf 140748227002390) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3318163)) (node (node (lf 1384613) (lf 1134993975838195742) (lf 1384613) (lf 1384613)) (node (lf 5302231115) (lf 124807321747518) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 120958896832572) (lf 958547) (lf 958547)) (lf 136348368306204)))) (node (node (node (node (lf 1138821) (lf 1026907585385365534) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 95663954591790) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301381) (lf 140754334023716) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147495) (lf 127558248300648) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403045515) (lf 1117005966212005966) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 9372062984415078187066) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564237461) (lf 124809469624400) (lf 14564237461) (lf 14564237461)) (lf 9445881521099734106334)) (node (node (lf 14161207443) (lf 1144009971319816220) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 1135024762163822678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1144036915261587614) (lf 882793497424855054) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3178809)) (node (node (lf 34636696838159) (lf 1144050653250650140) (lf 34636696838159) (lf 34636696838159)) (node (lf 13758963909) (lf 124809469083662) (lf 13758963909) (lf 13758963909)) (node (lf 2056431) (lf 936836693758705690) (lf 2056431) (lf 2056431)) (lf 3391859))) (node (node (node (lf 303109) (lf 1035923580867362862) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 1035923578652721198) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300559) (lf 1130517867491098672) (lf 114912858300559) (lf 114912858300559)) (node (lf 66527500640313) (lf 990895283926171696) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1171471) (lf 136348502524000) (lf 1171471) (lf 1171471)) (node (lf 1450129) (lf 125351037239360) (lf 1450129) (lf 1450129)) (node (lf 135804653084887) (lf 138004280361064) (lf 135804653084887) (lf 135804653084887)) (lf 3547567)) (node (node (lf 10671546515) (lf 6442975260) (lf 10671546515) (lf 10671546515)) (node (lf 1423205656064114716) (lf 1117018059967332448) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 107598678076771388835266596) (lf 1153049057485979662) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567)) (node (node (lf 122608365592731) (lf 9297996769550045495326) (lf 122608365592731) (lf 122608365592731)) (node (lf 7896134315035445444742) (lf 1044959918052671508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735119) (lf 140752253567002) (lf 8523735119) (lf 8523735119)) (lf 3506557))) (node (node (node (lf 139271) (lf 1135009369605242938) (lf 139271) (lf 139271)) (node (lf 12685025445) (lf 1144016568389730362) (lf 12685025445) (lf 12685025445)) (node (lf 8781650092566125297806) (lf 138003474776124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058410315186392) (lf 140752388030520) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 113811198828687) (lf 1135043454465704056) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577405095) (lf 9150548943038434689100) (lf 16577405095) (lf 16577405095)) (node (lf 9076798001593970114710) (lf 747685508469276684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)) (node (node (lf 12416393365) (lf 113256140750876) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 1022395190134030348) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 140752387735572) (lf 131407143297191) (lf 131407143297191)) (lf 3424599)) (node (node (lf 10805772432) (lf 7896134291938117009438) (lf 10805772432) (lf 10805772432)) (node (lf 13490512069) (lf 137999447965722) (lf 13490512069) (lf 13490512069)) (node (lf 17248936113) (lf 140749300826160) (lf 17248936113) (lf 17248936113)) (lf 102263641554972))) (node (node (node (lf 1253521) (lf 136347495432197) (lf 1253521) (lf 1253521)) (node (lf 97318524510375) (lf 1026922976333479994) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 1044959921273897028) (lf 6107619411) (lf 6107619411)) (node (lf 14020088513050675347516) (lf 999917877820325958) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14026940559) (lf 1026907583170199580) (lf 14026940559) (lf 14026940559)) (node (lf 1405189058262794264) (lf 1035941170838716494) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117012018962432152) (lf 1153024868095590412) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3522845)) (node (node (lf 837756402512576650) (lf 136347495645212) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1441187619047702584) (lf 1130522263121756172) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16712016101) (lf 990893083158052886) (lf 16712016101) (lf 16712016101)) (lf 3490145)) (node (node (lf 10846892702916925472774) (lf 1134993975838244894) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107521091) (lf 124809066578008) (lf 6107521091) (lf 6107521091)) (node (lf 811091) (lf 120959031050302) (lf 811091) (lf 811091)) (lf 138546786828295))))) (node (node (node (node (node (lf 548869) (lf 783713205506916382) (lf 548869) (lf 548869)) (node (lf 15503532199) (lf 9372062969021915398174) (lf 15503532199) (lf 15503532199)) (node (lf 13893197963) (lf 127558583844968) (lf 13893197963) (lf 13893197963)) (node (lf 2023651) (lf 122059079548998) (lf 2023651) (lf 2023651))) (node (node (lf 1646761) (lf 139646903238720) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 1026922976333529146) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728659) (lf 1022435875957178438) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 140752388227152) (lf 2089087) (lf 2089087))) (node (node (lf 14027071633) (lf 837765192095219740) (lf 14027071633) (lf 14027071633)) (node (lf 2039993) (lf 1144027563506270286) (lf 2039993) (lf 2039993)) (node (lf 12765696388194831515674) (lf 140752387670028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309861)) (node (node (lf 837756402512576650) (lf 136347495694364) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13356277955) (lf 140752723214348) (lf 13356277955) (lf 13356277955)) (node (lf 16712016041) (lf 1153025968278323222) (lf 16712016041) (lf 16712016041)) (lf 3457381))) (node (node (node (lf 1204359) (lf 1144001175697211422) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 7896125293534955274286) (lf 11342766245) (lf 11342766245)) (node (lf 936861435992506508) (lf 1022431475763118118) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114800375) (lf 1153024869706203172) (lf 17114800375) (lf 17114800375))) (node (node (lf 7453250302387237781643) (lf 1135024762768031830) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215908654132681310224) (lf 1117005965339246656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120960373522580) (lf 124809469689944) (lf 120960373522580) (lf 120960373522580)) (lf 17249067261)) (node (node (lf 1243006692703223812) (lf 102260621656092) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015911211163) (lf 9298276023513268551766) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556769360) (lf 140748226936846) (lf 193520556769360) (lf 193520556769360)) (lf 3391803)) (node (node (lf 122606352326811) (lf 783713203023888414) (lf 122606352326811) (lf 122606352326811)) (node (lf 56630687899719) (lf 124805308383252) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056395) (lf 140748227035162) (lf 2056395) (lf 2056395)) (lf 3424633))) (node (node (node (lf 1613957) (lf 102263507386426) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 9150620984139798331438) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967695) (lf 1044959919931719728) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872496542763149099064) (lf 1153035865627951152) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 81605370651179753903570950) (lf 1035953267681312868) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416491669) (lf 1144039658134208576) (lf 12416491669) (lf 12416491669)) (node (lf 122609976631447) (lf 720654015100207116) (lf 122609976631447) (lf 122609976631447)) (lf 3260681)) (node (node (lf 1677910037) (lf 139646432968732) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 1144040757645852768) (lf 1564735) (lf 1564735)) (node (lf 125909249589412) (lf 855771900063236116) (lf 125909249589412) (lf 125909249589412)) (lf 3260743)) (node (node (lf 7010483411371519295630) (lf 86867458916382) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1646665) (lf 1022408384944848918) (lf 1646665) (lf 1646665)) (node (lf 1958095) (lf 846768000148668454) (lf 1958095) (lf 1958095)) (lf 3441023))) (node (node (node (lf 335897) (lf 113258623778880) (lf 335897) (lf 335897)) (node (lf 96768433094796) (lf 7896134307331279798330) (lf 96768433094796) (lf 96768433094796)) (node (lf 53331750395977) (lf 1022425979815510078) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040507) (lf 1153035866433257532) (lf 1040507) (lf 1040507))) (node (node (lf 7600842271574514024582) (lf 1144052852743716988) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16577257623) (lf 1026932871938179148) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769369) (lf 936836692819181580) (lf 66526963769369) (lf 66526963769369)) (lf 3227925)) (node (node (lf 7969822190145161576596) (lf 1144027563506122780) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200551866527) (lf 124805308317708) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 828750302433181718) (lf 1908841) (lf 1908841)) (lf 3342681)) (node (node (lf 1017906985415508131) (lf 9371873817837565493278) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14564270277) (lf 124809469181978) (lf 14564270277) (lf 14564270277)) (node (lf 17248690353) (lf 122058140024888) (lf 17248690353) (lf 17248690353)) (lf 113258757996572)))) (node (node (node (node (lf 548871) (lf 86870344597534) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 7896044228741662457902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386436) (lf 1022413883442593828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859795) (lf 120960775880792) (lf 1859795) (lf 1859795))) (node (node (lf 1812062219) (lf 1035940073407561804) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 1144016568389992506) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564352197) (lf 138003609075782) (lf 14564352197) (lf 14564352197)) (node (lf 1720444884832075838) (lf 17181688028) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1543675923) (lf 963865983540641820) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 9298276019115222040654) (lf 1531963) (lf 1531963)) (node (lf 122609976598687) (lf 6124994650483552600078) (lf 122609976598687) (lf 122609976598687)) (lf 3227943)) (node (node (lf 33537050976269) (lf 1117018059967332380) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161633475) (lf 1022401787338113038) (lf 14161633475) (lf 14161633475)) (node (lf 892971) (lf 140752253534230) (lf 892971) (lf 892971)) (lf 3211625))) (node (node (node (lf 1335443) (lf 918829990421299246) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 9298086850338686091310) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 1044959919260631078) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114783975) (lf 1153024869840420902) (lf 17114783975) (lf 17114783975))) (node (node (lf 9887797105876965343236) (lf 125353251864666) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369129474381381648) (lf 1035945568885194816) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 12618104419557713788998) (lf 140754334449752) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162371)) (node (node (lf 1237015) (lf 1116994970222805020) (lf 1237015) (lf 1237015)) (node (lf 1126003273486385306) (lf 136347495694426) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1892579) (lf 990895281644470286) (lf 1892579) (lf 1892579)) (lf 3277117)) (node (node (lf 105014166282383) (lf 7600896314765679738910) (lf 105014166282383) (lf 105014166282383)) (node (lf 98531217785703672605851654) (lf 1022425976996937748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 999902481704517658) (lf 8389501029) (lf 8389501029)) (lf 3187075))) (node (node (node (lf 319495) (lf 102263507599418) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 963872580610555962) (lf 12550758539) (lf 12550758539)) (node (lf 131406606491847) (lf 1130517868027969592) (lf 131406606491847) (lf 131406606491847)) (node (lf 136905775456473) (lf 140752387964976) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87420906365067) (lf 1144039658604183652) (lf 87420906365067) (lf 87420906365067)) (node (lf 12617973908) (lf 1144052852273938496) (lf 12617973908) (lf 12617973908)) (node (lf 135804653068439) (lf 720657313635139596) (lf 135804653068439) (lf 135804653068439)) (lf 3195149)) (node (node (lf 5972893717) (lf 1026932871938015260) (lf 5972893717) (lf 5972893717)) (node (lf 35738356146207) (lf 9371981942711529554020) (lf 35738356146207) (lf 35738356146207)) (node (lf 108203214782563847118798886) (lf 1044923084413141012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359055)) (node (node (lf 8191210140627843072142) (lf 1116979577060065310) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7047028807) (lf 1022431474689376278) (lf 7047028807) (lf 7047028807)) (node (lf 16040911023) (lf 846773497706807344) (lf 16040911023) (lf 16040911023)) (lf 138547391594503))) (node (node (node (lf 1253511) (lf 8926216256) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 963872580879171642) (lf 1433647) (lf 1433647)) (node (lf 114912858316945) (lf 1044959920871243838) (lf 114912858316945) (lf 114912858316945)) (node (lf 2089211) (lf 140752388063292) (lf 2089211) (lf 2089211))) (node (node (lf 5435957263) (lf 837756396002066460) (lf 5435957263) (lf 5435957263)) (node (lf 135252279607446) (lf 963883576398102606) (lf 135252279607446) (lf 135252279607446)) (node (lf 14564384969) (lf 1044923083876270092) (lf 14564384969) (lf 14564384969)) (lf 3162391)) (node (node (lf 32437539397643) (lf 1035945568885194780) (lf 32437539397643) (lf 32437539397643)) (node (lf 140200551768223) (lf 1022413881831981068) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500754985) (lf 972865490509299734) (lf 66527500754985) (lf 66527500754985)) (lf 3473755)) (node (node (lf 10773348921001831055364) (lf 1026907583170691102) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143177) (lf 124806382223408) (lf 15638143177) (lf 15638143177)) (node (lf 140753461969072) (lf 882808891795603516) (lf 140753461969072) (lf 140753461969072)) (lf 125353251864604)))) (node (node (node (node (lf 286739) (lf 963857190736281630) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 9150422825756193669166) (lf 3825541159) (lf 3825541159)) (node (lf 121509793849541) (lf 138003474579492) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389566565) (lf 14899970208) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403029131) (lf 963883579015348302) (lf 10403029131) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 9298194943326812946490) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14161584277) (lf 1022435876628267088) (lf 14161584277) (lf 14161584277)) (lf 141304358887615)) (node (node (lf 10403094675) (lf 1035923578652311580) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 1144031961552732246) (lf 32439015923739) (lf 32439015923739)) (node (lf 122609909481630) (lf 828750301896310798) (lf 122609909481630) (lf 122609909481630)) (lf 3178801)) (node (node (lf 17044242358287) (lf 1135033558256893980) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953940559313576148996) (lf 1022424877082640398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 614443) (lf 846764701211131930) (lf 614443) (lf 614443)) (lf 3457387))) (node (node (node (lf 1089541) (lf 95666572099630) (lf 1089541) (lf 1089541)) (node (lf 15637815465) (lf 95663954804782) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551566) (lf 1022424879364341808) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023655) (lf 1153049059096592422) (lf 2023655) (lf 2023655))) (node (node (lf 13758472331) (lf 125353386082400) (lf 13758472331) (lf 13758472331)) (node (lf 11879702697) (lf 136347495645248) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 17181728988) (lf 119311441748167) (lf 119311441748167)) (lf 3326211)) (node (node (lf 10268893331) (lf 113254932676636) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 1144040757645852762) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930162274341) (lf 122060555796494) (lf 59930162274341) (lf 59930162274341)) (lf 3440961)) (node (node (lf 122606218076311) (lf 8412553054010376405022) (lf 122606218076311) (lf 122606218076311)) (node (lf 127008023060679) (lf 1130522263658627092) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735143) (lf 990906277566218266) (lf 8523735143) (lf 8523735143)) (lf 3416479))) (node (node (node (lf 1368199) (lf 1035930177802911802) (lf 1368199) (lf 1368199)) (node (lf 12684976293) (lf 1035930175722225722) (lf 12684976293) (lf 12684976293)) (node (lf 8781650092566125297862) (lf 140754334187576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303956185273) (lf 990910677626060856) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 113811198713999) (lf 1135033558995271782) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819308695) (lf 963882476886474828) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061571222) (lf 999881590043754508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 12416393367) (lf 1144026463994478620) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 9372063008604333998182) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288199) (lf 1153025968144105492) (lf 135805324288199) (lf 135805324288199)) (lf 3244369)) (node (node (lf 10805821592) (lf 918821191442595870) (lf 10805821592) (lf 10805821592)) (node (lf 5973352521) (lf 1044959918186889238) (lf 5973352521) (lf 5973352521)) (node (lf 17248936169) (lf 120958091526192) (lf 17248936169) (lf 17248936169)) (lf 95660598853639))) (node (node (node (lf 1253509) (lf 125353251864640) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 9150548933142830039098) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432081) (lf 1022431477776384068) (lf 14027432081) (lf 14027432081)) (node (lf 14020088513050675347516) (lf 122060556238916) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9731956877) (lf 963857187447488540) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023577) (lf 9298122896727891165262) (lf 66524816023577) (lf 66524816023577)) (node (lf 136903762043033) (lf 990888684440387596) (lf 136903762043033) (lf 136903762043033)) (lf 3293463)) (node (node (lf 50031738707979) (lf 6443188252) (lf 50031738707979) (lf 50031738707979)) (node (lf 35738356228145) (lf 1022425976460066828) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638257893) (lf 990882088041611286) (lf 15638257893) (lf 15638257893)) (lf 3375457)) (node (node (lf 1876133) (lf 1144001175227154462) (lf 1876133) (lf 1876133)) (node (lf 6107537483) (lf 124807724400708) (lf 6107537483) (lf 6107537483)) (node (lf 958515) (lf 122058408460348) (lf 958515) (lf 958515)) (lf 136348502523932)))) (node (node (node (node (lf 1204357) (lf 1035914784774340638) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 1035923578652459054) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 1022413883576811558) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147479) (lf 17181687968) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476787339) (lf 1135020364721520718) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 9372080998813587701818) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832672917) (lf 138003609157712) (lf 14832672917) (lf 14832672917)) (lf 9445881521099734106302)) (node (node (lf 14161240211) (lf 102258876825628) (lf 14161240211) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 1144031961552781398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556769360) (lf 936836692953399310) (lf 193520556769360) (lf 193520556769360)) (lf 3227961)) (node (node (lf 1288063580369010710) (lf 1144052852273938460) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 15369576645) (lf 138003608616974) (lf 15369576645) (lf 15369576645)) (node (lf 1958091) (lf 972865490777735194) (lf 1958091) (lf 1958091)) (lf 3424627))) (node (node (node (lf 565253) (lf 1116988374025961518) (lf 565253) (lf 565253)) (node (lf 1433771) (lf 1116988373153349678) (lf 1433771) (lf 1433771)) (node (lf 122609573945543) (lf 1022435874480783408) (lf 122609573945543) (lf 122609573945543)) (node (lf 13872496543863466164312) (lf 1153024870511509552) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 43433863553039) (lf 138547391594592) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959840803) (lf 136347495694400) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881943) (lf 17181728990) (lf 122610110881943) (lf 122610110881943)) (lf 3383707)) (node (node (lf 14429642899) (lf 125351036977180) (lf 14429642899) (lf 14429642899)) (node (lf 1548475) (lf 1135032458745249888) (lf 1548475) (lf 1548475)) (node (lf 128108474179749) (lf 999881590580625428) (lf 128108474179749) (lf 128108474179749)) (lf 3195205)) (node (node (lf 105014031999119) (lf 9371783745845017919518) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486430125394151096454) (lf 140754333892628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735087) (lf 140752387784730) (lf 8523735087) (lf 8523735087)) (lf 3539325))) (node (node (node (lf 204807) (lf 1135009369739460666) (lf 204807) (lf 204807)) (node (lf 11879620749) (lf 7896125300132025040954) (lf 11879620749) (lf 11879620749)) (node (lf 8781650092566125265038) (lf 1044959920737026108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153058410315186360) (lf 990896384243122236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6420178585566483398790) (lf 1135043454599921784) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577405079) (lf 9298122895628379537484) (lf 16577405079) (lf 16577405079)) (node (lf 1777753) (lf 792721504743063564) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 14563877013) (lf 1026933971449659420) (lf 14563877013) (lf 14563877013)) (node (lf 12819325087) (lf 1022398488668962828) (lf 12819325087) (lf 12819325087)) (node (lf 135805189808295) (lf 1153049057888632852) (lf 135805189808295) (lf 135805189808295)) (lf 3473751)) (node (node (lf 1335331) (lf 927828390697353246) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1130507970409906202) (lf 14027399367) (lf 14027399367)) (node (lf 16040730801) (lf 846777895753318456) (lf 16040730801) (lf 16040730801)) (lf 4295196677))) (node (node (node (lf 1384593) (lf 136348368306240) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 1035930175722438714) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586627) (lf 140752723673156) (lf 6107586627) (lf 6107586627)) (node (lf 141304224522429) (lf 122060556255302) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805715085) (lf 1035914782559158300) (lf 10805715085) (lf 10805715085)) (node (lf 11511308769138242289688) (lf 1117005965339344974) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1558312547387064394) (lf 990896381021896716) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3522847)) (node (node (lf 86871821664394) (lf 138546787336220) (lf 86871821664394) (lf 86871821664394)) (node (lf 1441187619047702576) (lf 138003474382860) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241481) (lf 990895282181341206) (lf 15638241481) (lf 15638241481)) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 1144001175227203614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 15235514528) (lf 13893214411) (lf 13893214411)) (node (lf 811059) (lf 122058542678078) (lf 811059) (lf 811059)) (lf 138547525812252))))) (node (node (node (node (node (lf 90119) (lf 783713205641134110) (lf 90119) (lf 90119)) (node (lf 11745419427) (lf 9372080983420424912926) (lf 11745419427) (lf 11745419427)) (node (lf 927853687049044106) (lf 17181728928) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 972891879459455056) (lf 2023635) (lf 2023635))) (node (node (lf 7379454317793767374980) (lf 139647037456448) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 1035930175722487866) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 1130522267014070342) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884832141422) (lf 140752254074968) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14027202705) (lf 95661806960668) (lf 14027202705) (lf 14027202705)) (node (lf 16711622825) (lf 9371972923417646891086) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 1153049057351761932) (lf 16980353229) (lf 16980353229)) (lf 3326245)) (node (node (lf 15944730714125) (lf 138546787385372) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 140754333827084) (lf 13624713411) (lf 13624713411)) (node (lf 9150634525732254580904) (lf 990900779739562006) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359079))) (node (node (node (lf 1204363) (lf 1144001175831429150) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 918829987938271278) (lf 11879653543) (lf 11879653543)) (node (lf 990906280989769868) (lf 1022435873809694758) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130791) (lf 990899681167441956) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 6443188229) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430824) (lf 1135020364117164096) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 120960776175764) (lf 138003609223256) (lf 120960776175764) (lf 120960776175764)) (lf 17249067257)) (node (node (lf 1243008891927830532) (lf 102261024309276) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1126004373065261226) (lf 9372062999808240975958) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 827491) (lf 1153012773601722382) (lf 827491) (lf 827491)) (lf 3473723)) (node (node (lf 88521357582479) (lf 9297942726354516951070) (lf 88521357582479) (lf 88521357582479)) (node (lf 47834057990211) (lf 1130500273425743892) (lf 47834057990211) (lf 47834057990211)) (node (lf 2056363) (lf 1153018271965249562) (lf 2056363) (lf 2056363)) (lf 3449251))) (node (node (node (lf 1105927) (lf 918836587491065914) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 9298194936729743179822) (lf 12550791339) (lf 12550791339)) (node (lf 122609439695047) (lf 140754334122032) (lf 122609439695047) (lf 122609439695047)) (node (lf 141303956300009) (lf 1153040263674527792) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 81605370723237347941498886) (lf 1117018060839911524) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12684927125) (lf 1135033558256894016) (lf 12684927125) (lf 12684927125)) (node (lf 118211661586583) (lf 6124958620587021942796) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 3825410071) (lf 963882476215304220) (lf 3825410071) (lf 3825410071)) (node (lf 35738356244527) (lf 1135043453861691488) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 936836693356052500) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 8191075032088930599054) (lf 86867861569566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4899528773) (lf 1022413882503069718) (lf 4899528773) (lf 4899528773)) (node (lf 1958063) (lf 120957420437542) (lf 1958063) (lf 1958063)) (lf 3473791))) (node (node (node (lf 598057) (lf 113258757996608) (lf 598057) (lf 598057)) (node (lf 103365905563788) (lf 927843784262795322) (lf 103365905563788) (lf 103365905563788)) (node (lf 53331750395921) (lf 1022431477373730878) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007707) (lf 990910677894496316) (lf 1007707) (lf 1007707))) (node (node (lf 1187857) (lf 1144052852273938439) (lf 1187857) (lf 1187857)) (node (lf 104465954029718) (lf 1117004865827766348) (lf 104465954029718) (lf 104465954029718)) (node (lf 12691792317210438467608) (lf 972865489838211084) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3277077)) (node (node (lf 1269787) (lf 117653784674332) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 137999447851020) (lf 12819226783) (lf 12819226783)) (node (lf 66527500755045) (lf 846764700942696470) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 1351717) (lf 963857188119035934) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 138003608715290) (lf 15638012101) (lf 15638012101)) (node (lf 140753462165712) (lf 1044936279357980728) (lf 140753462165712) (lf 140753462165712)) (lf 117656804573212)))) (node (node (node (node (lf 155659) (lf 86870478815262) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 837765194645454894) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 1022418281489170468) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 137455464104146) (lf 122060287508568) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 2885902347) (lf 1117004866700378188) (lf 2885902347) (lf 2885902347)) (node (lf 131404458746023) (lf 8486529196882861523002) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564352149) (lf 1044959921408114758) (lf 14564352149) (lf 14564352149)) (lf 14093884496544902529086)) (node (node (lf 1812111379) (lf 95663551791132) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399003) (lf 9372062995410194464846) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699579551) (lf 999881590177972238) (lf 140202699579551) (lf 140202699579551)) (lf 3260711)) (node (node (lf 10478020865789331144716) (lf 1135032458745249820) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8338874188302428700867) (lf 124805308334094) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909387) (lf 738678310154043418) (lf 909387) (lf 909387)) (lf 3309929))) (node (node (node (lf 1597587) (lf 927837189676056622) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 963865984212058158) (lf 12416524453) (lf 12416524453)) (node (lf 43435743043599) (lf 140752723427366) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114783959) (lf 1153025969352065062) (lf 17114783959) (lf 17114783959))) (node (node (lf 9887797112474035109892) (lf 136348368306266) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11879702697) (lf 1117010363385823296) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788950) (lf 15235530972) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195139)) (node (node (lf 10256524826167014998022) (lf 1135009369000722460) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1126004372998013082) (lf 138546787385434) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1859779) (lf 1153024868229808142) (lf 1859779) (lf 1859779)) (lf 3350935)) (node (node (lf 122606352326799) (lf 7896044219945569435678) (lf 122606352326799) (lf 122606352326799)) (node (lf 98531217821732469624815622) (lf 1130512368053829652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 1153024869035114522) (lf 7315693645) (lf 7315693645)) (lf 3219847))) (node (node (node (lf 581639) (lf 102263641866298) (lf 581639) (lf 581639)) (node (lf 11879669925) (lf 102260621705274) (lf 11879669925) (lf 11879669925)) (node (lf 122609439662223) (lf 1130522266074546232) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905775456441) (lf 1153049059767681072) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 96216999387275) (lf 1144039658738401380) (lf 96216999387275) (lf 96216999387275)) (node (lf 12349374612) (lf 7896134317226884448332) (lf 12349374612) (lf 12349374612)) (node (lf 135804116066455) (lf 7231790286609372577804) (lf 135804116066455) (lf 135804116066455)) (lf 3244301)) (node (node (lf 5973155865) (lf 1035940071326973980) (lf 5973155865) (lf 5973155865)) (node (lf 69823350956079) (lf 9372063007504822370404) (lf 69823350956079) (lf 69823350956079)) (node (lf 108203214782563297027211302) (lf 140748226986004) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457359)) (node (node (lf 8191210140077751713934) (lf 1134993975837982750) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436416069) (lf 124809334931478) (lf 5436416069) (lf 5436416069)) (node (lf 17114718415) (lf 855780696961564720) (lf 17114718415) (lf 17114718415)) (lf 86870478536732))) (node (node (node (lf 1384583) (lf 9060433984) (lf 1384583) (lf 1384583)) (node (lf 34637904994343) (lf 963872581281824826) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448521) (lf 140752723623998) (lf 14027448521) (lf 14027448521)) (node (lf 2056379) (lf 1153049060572987452) (lf 2056379) (lf 2056379))) (node (node (lf 3288473613) (lf 86865713807388) (lf 3288473613) (lf 3288473613)) (node (lf 135252682260630) (lf 8412679181188222074958) (lf 135252682260630) (lf 135252682260630)) (node (lf 16711885015) (lf 140748226920460) (lf 16711885015) (lf 16711885015)) (lf 3211543)) (node (node (lf 50031738724379) (lf 1117010363385823260) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019321196232862) (lf 1022418279878557708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738601) (lf 120957017702422) (lf 66527500738601) (lf 66527500738601)) (lf 3490139)) (node (node (lf 1351843) (lf 1035914782559649822) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769540) (lf 124806919094328) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140753059315888) (lf 936852087324147772) (lf 140753059315888) (lf 140753059315888)) (lf 125353386082332)))) (node (node (node (node (lf 548883) (lf 86870479028254) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 9371783754641110941742) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 1044959919126413348) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 127558114082920) (lf 2023543) (lf 2023543))) (node (node (lf 11476770955) (lf 113258758144078) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 9371981919621785370682) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836805) (lf 1130522267685158992) (lf 14832836805) (lf 14832836805)) (lf 141304358756543)) (node (node (lf 14161191059) (lf 1116988373152940060) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 1035945568885276758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139652943757470) (lf 846764700405825550) (lf 139652943757470) (lf 139652943757470)) (lf 3244337)) (node (node (lf 34636696870935) (lf 1144040757645852700) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953940561512800755716) (lf 1022431474152505358) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 109412288176133264657432618) (lf 855771900465889306) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391))) (node (node (node (lf 106501) (lf 1026916381478387758) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 1144009971320176686) (lf 15637881001) (lf 15637881001)) (node (lf 12322920480632667160590) (lf 1022425978875985968) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023639) (lf 990893084902883376) (lf 2023639) (lf 2023639))) (node (node (lf 13758505101) (lf 126452897726560) (lf 13758505101) (lf 13758505101)) (node (lf 11879702673) (lf 138546787336256) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 17181925596) (lf 119311441748119) (lf 119311441748119)) (lf 3416479)) (node (node (lf 10671562903) (lf 117653516058652) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860061) (lf 1144050653250650202) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280644) (lf 140752253468686) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506497)) (node (node (lf 105014032031887) (lf 8486340030305348829214) (lf 105014032031887) (lf 105014032031887)) (node (lf 127007486173379) (lf 124809469132820) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927759) (lf 990910675612794906) (lf 7449927759) (lf 7449927759)) (lf 3441021))) (node (node (node (lf 1630343) (lf 1035930177937129530) (lf 1630343) (lf 1630343)) (node (lf 11476967565) (lf 1116994970222854202) (lf 11476967565) (lf 11476967565)) (node (lf 8191291231262545068174) (lf 1130507972691607612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303956054201) (lf 122060556140600) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 96217938911371) (lf 1144040758115811430) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577454265) (lf 8412679180088710447180) (lf 16577454265) (lf 16577454265)) (node (lf 9076770979996205891734) (lf 720660612170072076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 14563877015) (lf 963883575726948380) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705567) (lf 9372081023002843512934) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288167) (lf 122060555845652) (lf 135805324288167) (lf 135805324288167)) (lf 3359063)) (node (node (lf 10805821584) (lf 918821191845249054) (lf 10805821584) (lf 10805821584)) (node (lf 7047094345) (lf 140754333909014) (lf 7047094345) (lf 7047094345)) (node (lf 16040927409) (lf 122057603153968) (lf 16040927409) (lf 16040927409)) (lf 95666571690012))) (node (node (node (lf 1384581) (lf 125353386082368) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 9298122885732774887482) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 941365585509941392) (lf 1022435875822960708) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711436586065756220) (lf 1153049061109858372) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805715087) (lf 86867458637852) (lf 10805715087) (lf 10805715087)) (node (lf 1405158271937216536) (lf 113256140849230) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 16711885001) (lf 1153018271025725452) (lf 16711885001) (lf 16711885001)) (lf 3326231)) (node (node (lf 102815008776339) (lf 125351037190172) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222010417) (lf 1022431474018287628) (lf 35738222010417) (lf 35738222010417)) (node (lf 16712016103) (lf 999890386807996438) (lf 16712016103) (lf 16712016103)) (lf 3408225)) (node (node (lf 1368103) (lf 1026907583170740254) (lf 1368103) (lf 1368103)) (node (lf 5302214723) (lf 124807858618438) (lf 5302214723) (lf 5302214723)) (node (lf 974931) (lf 1044938478381236284) (lf 974931) (lf 974931)) (lf 138546786828293)))) (node (node (node (node (lf 1335429) (lf 1116979578067157022) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 1116988373153087534) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301325) (lf 1022418281623388198) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800679) (lf 990888686051000356) (lf 8523800679) (lf 8523800679))) (node (node (lf 13624270987) (lf 117656804655190) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 963882476215304256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960776290500) (lf 1044959922079203408) (lf 120960776290500) (lf 120960776290500)) (lf 9445881521099197104318)) (node (node (lf 945840594210685075) (lf 918836583665713180) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 94905178124557991190806554) (lf 9371972927815693402198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 23623114840) (lf 120957017636878) (lf 23623114840) (lf 23623114840)) (lf 3277113)) (node (node (lf 88521357615255) (lf 6862972508620426952734) (lf 88521357615255) (lf 88521357615255)) (node (lf 15369609413) (lf 1044959917650018318) (lf 15369609413) (lf 15369609413)) (node (lf 1958059) (lf 120957017735194) (lf 1958059) (lf 1958059)) (lf 3252619))) (node (node (node (lf 1155205) (lf 1135002772535476270) (lf 1155205) (lf 1155205)) (node (lf 1400995) (lf 1135002771931267118) (lf 1400995) (lf 1400995)) (node (lf 114912858267791) (lf 1130522265537675312) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872496543863466164280) (lf 1153025970023153712) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 43433863536651) (lf 138547525812320) (lf 43433863536651) (lf 43433863536651)) (node (lf 3959840787) (lf 138546787385408) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415303) (lf 17181925598) (lf 135804250415303) (lf 135804250415303)) (lf 3178761)) (node (node (lf 14429708439) (lf 126450682822684) (lf 14429708439) (lf 14429708439)) (node (lf 16980091067) (lf 1144039658134208608) (lf 16980091067) (lf 16980091067)) (node (lf 127558718603460) (lf 720660612706942996) (lf 127558718603460) (lf 127558718603460)) (lf 3293509)) (node (node (lf 122606218043535) (lf 918821190502973470) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486466154191170060422) (lf 124805308399638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 792723705108496420) (lf 7449731119) (lf 7449731119)) (lf 3359103))) (node (node (node (lf 204817) (lf 1144016568860000314) (lf 204817) (lf 204817)) (node (lf 12685025421) (lf 918836585008037946) (lf 12685025421) (lf 12685025421)) (node (lf 8781650092016033906830) (lf 140752723607612) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315055288) (lf 1153025970828460092) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7600770206283894702214) (lf 1144050653720461432) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819161239) (lf 9371909871923351961676) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348809) (lf 828750301762093068) (lf 53332287348809) (lf 53332287348809)) (lf 3326223)) (node (node (lf 12416458905) (lf 1035941170838618140) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 1130484879725854732) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 720660612841160726) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178841)) (node (node (lf 2617548835) (lf 927828391100006430) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 1022424877887946778) (lf 14564270279) (lf 14564270279)) (node (lf 17248886993) (lf 855785095008075832) (lf 17248886993) (lf 17248886993)) (lf 4295196679))) (node (node (node (lf 1646737) (lf 136347495432199) (lf 1646737) (lf 1646737)) (node (lf 105015240155303) (lf 1116994970223067194) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586579) (lf 140754334285892) (lf 6107586579) (lf 6107586579)) (node (lf 140754468946140) (lf 140752388145222) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 11879456909) (lf 1116979577059786780) (lf 11879456909) (lf 11879456909)) (node (lf 11511308769138242289688) (lf 1144027563506221134) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1558312547387064346) (lf 999917873928011788) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3178789)) (node (node (lf 102265185853586) (lf 139646433181724) (lf 102265185853586) (lf 102265185853586)) (node (lf 1597507) (lf 124809469067276) (lf 1597507) (lf 1597507)) (node (lf 15638241449) (lf 999902481436082198) (lf 15638241449) (lf 15638241449)) (lf 3375461)) (node (node (lf 10847144904496058220550) (lf 9371972897029367824414) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980291) (lf 16846127264) (lf 13758980291) (lf 13758980291)) (node (lf 679987) (lf 140750240350270) (lf 679987) (lf 679987)) (lf 139646903238684))))))
set_option maxRecDepth 524288 in
private def p29299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac11985850bd1214e301859b0b06179c1f4865a83d7226442981eb057621da0f5c853113207ac2d3859b0bda3e7c43bc87510ee021a429c89903d6169c2cd8ac30bda214c46488cb010e3e7e080826690a719bc630833510a621446048c55820a021a561c89903d619bc5618c61066a214c428878c9587226446488cb0f191c0644c81eb0c0619742c2858318c2315456183771812311c2f1870095873184561866f14a52b0e561833712792266301830b1f3e197a0f5c60303d6197c44c8f9f82c2302244cc60303d619742c185850cbe3e7c3368c090e0232dc28484ef1f4232fa380c5a50b3617b465087010206021c7718051192611645d1842d113122d627c865e916722cc45a80869f573b6c36041eb83d619647d58fac9f67057c7d8c10503b53ebe30584a09f5b166c2f68fad0586182c251841b0a113eb630582c30941306e60d86c29f5730247d4c1031987057c0ed4c1b8f3e1d523c6c2bb010d1c0665085a5008a00fc2128c7f170e102c44541eb9f3e19b4301859b0c7217a42f3865b0466041c1f481631f4a330c159825f04b62e1c60d8037043a3ea42b9878d0f5e1c040f581df18620b4c7728c7110ea0d3c41b4fa9879a0f4c6498c7f00ae01140434fa780a20a7a7d2c8cd119e021a7d1c0fb010d1dbe0b180868d1f13bc26a41818c4211ec27f876f0efa1ca43e4831b0b221a3a0bfc181004e05fa7d0c46b0a253e7e30486030af6197416085409f3b0acc7cdc5c705353e660a3814f095d141618d8f910a093e5e17782e9023205540a04f9587160e1424f4f93867237ca7c8c72b0e761dc2763c66d0c5a172434e47679d8e1d9a7c7c10303b11d6e3d3875a8ea31df43a84f8d82c608cc08380869f171cec395478b8f321e2a7c4c3b90abd3e1e3df87230d13199434485f9062d3e1676587b09da319a41a481711efe0c642ca8ed09f0711ec27e4f818cd205c42804f7f86923a5a7bec1a503a93dee3da87769e1314a47844f798c3e16d43434f7781f2037a7bac3a90a953c763bd8f1c9ee711ac22c46c58d8a01a238ec79f0e391c863b987209ee311ec2574f6f8d7a1a1a3cac5c70bd9165e3ca85969edb170c34d4f6b8b8e0a5a7b4c62f0d353c0e33186210d151ade35b87b28d7b199c3df87c30d7a1adc3d887691e06162c33c4f138cce0fd42d88f129ecf091c2d54f6581b6116a7b1c241064d3d863e087669e3b199c28084ff0b1e3c72346c6650d193d7e03f808303a53d761dc81d69eb716ec346469f8b861a7a7acc37d1eaf1ecc3da87328e9b3b1c3a6477b8cc61efc3e186bd0d6e1ec43b48f568d731ae43bd4ea38cde3a8a7abc50109fe162c2f986729eab0ce46fa4f53849a05e47a8c35d065d0c9e3378326865319bc1ae83289e9f19bc1944f4d890612140194f4b8cde0d7c7474f498cde0d7c3504f478c6e04fc1774f458c6e0bba26cc13f09a7136430384d29e8717142d54f41880a100c0194f3f8cca19cc79ecf0b1e77199430f85b50d11153e294854e9e7314b42e583b90c66158a79bc3fd1dd53cd61b4869c9e6714b4298820c8f271af43c985968cf719ec798c5970f621f043c94f2f9de6098c159820c9e5b1ae43b74f2b8b623ca63328f250ce63c9e3d886bd0ece1efc39c4f2587f216ec33285f10be61a1c76284fc9e471ed43b443ff88020ffc0194ec59d8a1da2790c02f02f93c7e051838d023a00ca3c4c7890f893c762fb86869e3714bc2988032865f19bc1974f198c421a1a78bc7b90e971e643a54f158902135a789c7c30d6e1da43df86bd0f6219cc2f984fc9e2319943444f0f81b6091c1b0829a9e1b18dc09f82ea9e173bfc3df47898f4e1e2213bc23b04ed3c261d4854e9e0f05c46d04f058f161e643ae432786ba0c9a75ecebd0d1d3c0e33384fd0be619da343c6650d0d3c063b38eff8f821ec2389c7990e253bf61ba82f69df701a438f86c58f2e1b12708c38507790a0e02a855305060832705c10303b5045e08b860e83af18d40eb44b3896612ec3074e079c1638441eb8e069c170f641ea8e0a9df301040ad80869def14b42ad85aa9deb14ac29783a09de7089c11282629de32fdc1e48bf89ddf111c1c483ba9ddb111c7484eeb8cde09042d54ee982c60fb47724ee787fa16aa772c0550452021a264c21f06ee0bda261c4c90986183a771c05707c2021a770c11d02f93b7e296866d0c5a183a76ec0fd03a13b6e3d787009db3057c0ec4ed78cc63b4c28083190ece17d476ac6bd0f6219ea769c6630e461ca435e86b90f621dbc27f85010be6162c33d4ed18bfe140a767c24104d2098c196809501fe02e2340c66b0d013b361f580869d971f043914ec99d621472763c7c10ee93b1635b87c29d8704fc0e74ec188c6148275fc1f504c93af6752831a9d77072414281c69d7314ac29f4eb78c6e183a39cc6650b760fe434385f709f91aee35d87389d6b0f9432d4eb382e20c7a758ce930ee93abe33c858d062d3ab60f980869d5707d4754c52b073e1512753c66f064d3a7e18c85f51d3d3a963e187258f6a1c92751c247064d3a86231851c9d3f0c6c2c686749d3b19943b387690d7a1adc3d887c30ce616243434e9b82e208ec27f85ff063d3a6630885b10ce93a5e333817106353a563988e938f821efa0ebc52d0b9a082c2b141d583aa01ec0eb4e9187120f0a747c6310d41) (ReplayFast.packedGroup 6 0xf41cb4201809a0802091c03902450eb602783ac875f013c1d743ab809e0eaa345c6650d151df63da87808eaf1f043c347458f821d5a359c7970d651c3e3cb870e8e071e5c38146d18f2e1b4236dc7970db51cee3cb87448d631e7c358470d8f3e1c32378c79f0de11b963cf86e48dfb1cec37e46fb8e761bea37cc77d0df1165e3cc85968ee71e9c3d247418f4e1e0a397c72f0e811d9639787908e931cbc3b2473d8e5e1d2238cc7730f1d1c463b987188e131dcc38847058ee61c12357c7af0d5d1b263d7873c8d5b1eb435646c78f5a1c22034c6c900d11b0636380688d7f1b0403446b58d7e01a200cc6b500311ace35980188d631ac400c46af8d5e00623e5c3550b7a19940b7823b1d791cae395873b0f963c423b4c35702e20c642ff8665063616542fc85911e221f0c3da87690a053d6e3328f5a862f19a418b431f8cd20c7a18cc66906310c76334831c8ce7198c33946798cc619e274cc6631d311406333850089fb199c27e44ff8cce13fa281c6670a0514e629385388a77149c29d438980ae0e2221cc0570871405602890149fcf19b47f34b878cda2e1a7bbc0511eed2236296888c9ff711ac7fd41eb8cd607aa7cec23d1f391a7e336869e9edb19b47b64f698cda3da2141c2270505384602b8e109e1f174c78750298b763c62776c0571dd93bbe02b8eee841b015410643bf80ae0efa1e1c05707850ef602b83bc8777015c1dd43c180ae0f02748c0571d211a76336869c8d3719b434d46a18cda1a82747c66d1d1d02e601f80b883cb14c40f2438f8a5e0e3a070c05101c1039602880e48ac714b42b1414180a60502071c05101c5037602880dc81bf014406f45418a5615022b0c52d0ac1157e296855e874301141d0432b8cde0caa196c66f0659150e29585428a8b14ac2a246838cd61a0a33fc66b0cfd405e0289016a017198c8054f3380aa3cca77ac0451de9409e0b88ed31d2d1ab63568018a04b037404e9023813e16aa810c3bf0a5e0e2c307501f8c1e047c80c501d8b460934125860f2037121c2448032a033168c2d080a51e353e867d082e88a9b16d42a6501781f610ec80a443988720e261c483bca02b027c06f5013848e0d6c14d501180a2015414c4fdd8a5a082c7ee500f8af6196a806c35d1e8d402e333866516713e2631485c50a5a15dc7c4500980ae134a75ac2bb1fe538be30f8621164534c669882711c5d14fe75a853ea00f18a4277865ea00b16f42da8a46a00738042998dc0a00312042514fff82c2076a7fec15702aa197a27ac4f509ad3fee2e283fd08b50c1e3158585060e19726b5cd11198a061c6844d1b9a3635ac0ca8d989ff3367c6b781951a3d3fde011802502f93fd62e2846b0bd93fce2e284710bd93fc63158309026e0baa7f7c5c50b0611bc2f347238cc61c8a7bdc61504760d547f747b39ef61eca7f7c5bd1dff198c77f4fed896e197a7f5c6150b5a19d633186749fd314b47ee4fe78c4a2e1a7f2cba516ca3f8e0c38bd89fc30ea46454fdf8082010c1684e959d2a0dea33bc6630ced3f762bb862711193f6e12885aa9fb301d403981da9faf353c67781871b493f562bb85c10bd13e1e23d84fe9dff19d477f8f869fa720cc794882e8e9f1e643a74fd1869e0d2c4144ed599c2061c6ca47239daa1c8a1bcc7bd0d760de279ec6631e7a19d225ac4b50c1d3f3e0608b8e9f9b00fc0218fcb85663f2611e82649f8f167c2f64fc58082010c7e1c305059d3ef61088c2c9f773ef40344ca18b8e091c1ad829e970f170c34e48938b3e0992446c5c10ac121de76587308e0318ac38047bf8a5615ec29f479b8f7e1f043ba852083d7169c43b879b008600fc0f58fbb007e01142d28425170e22420f5cca10f3600fc02288770aee07ac2d285ad0c2a3f0c212803f008a19b44468b871125223601f80450cde2e1c446884706963cfa7e1c79b007e010c43b85a71f7532863cd803f008621dc2d38ca11f77178c13247858f321e12650c79b007e01142d28425007e01144308b87994231fc2058b869f5719b4337828506dd324e02480c506b2031a361c79f0d8601a260dcc1b00d126864d08355135532360348fab03d130c630a85ad0a4e0b3c16681e7066214e433a88538f061e9c3db479b8c06214c43b85850b3630c42f6879b1782302213fc27f04192f0656188cb0cbd2e466018bdb1722132c0ca8bc08ebf1d7c376c7ad0dd92e8e3368c8c9197057c465479b8b361694028805708b23eec32c8fc317463f12300c7b50f3618025d1cca1192610b45d14fc58c16014c02b860309ae225465684ab19253f0e0298bd69f6f10b42558894986321dc4298fc30c063edc32f85e30b0a30c41848086986332b4623860b0c06169c2cd805300a2015402b8bd7174630c414c8c9309ae09c425588308ec31d84371c7af0dc53f0e0828c08991b144c6464fc18a1232da7dec6cd0d813ede7de847109de19b47db4fbf8e321dcc36e4fbd8cb216147de4c2b80aa30aa7dec4f9010e3eee02a80530c060bb27dcc10d02613ede2898cbe85fb0bf47dac71d0e2d3eb6029805505dd1e763d3879d0c011d8e3cf87628dab1eb436a4f058c4612b4782854a8d9b1ebc3664fa183820bb27cfc13f05d92b0e0b088cb8206021a44cc05300aa0bb243bc6030e030c1432e41eb8c1207ac2bd81f50a8107ae429859b0e02)) (q (ReplayFast.packedGroup 6 0x407675886868c9b19bc80e44b7a35e055c0a084b70c9946ce2c28fc5010d46c61ba8e72a35f046c326c64d0c1d46b613a81faa357046c30751a9812603d405c915301ba0ff42e990c68dbf1cf436f51a78b9a0a5a8ccd1990d6946960868124a347167421251a1883216aa8cfc24b065946761e38381024645f41c9473f8e0a1cfa8cdc54903f9466637686c7025e07ec0c9919784da03728cac65907da15142c3519387c2156477383bc8def1cf437b445d87020e4a22bc45708b93626027804b1b1146462e486a0a31f020427d518d8916183a8c5c07b09f54626097801503f5461e1f083c0a30b05848bd918380fe076a8c0c59d084d45fe20d84a0a2fb1cbc375517b82c213ea8bcc08303b545de07e8ffea2eb18d42e6820b0ac145ce20985aaa2e3086c01d804b028e1b128b7c14d021a12ac099516d89f6189c307448d891a183a8b5c10d024545a6091800f0151459e2aa8586a2cb0b7430746d38e0a1b4a8b1c10f030e048a8b0c0950171457e050817ca2bb07fc8adc6c70dfd456604580c501561b3436b510b8246442c09851578116031a8aad12d0db1454e04980f501bd1a267498ecb0d11454639987310e4a3a4c344514f8c0a0bb28a6cf1122973a9418b5149812e040405c51099e8244228a3c62b05d145160818ed8a2871b643788130802f1b1403486f30e7a04cc00b83aa96bf00e401b8b5ea283034c06a836e955b2ab45398335164544fe30e84e1095944f67a684a2a277214c29b51398bf20c5a89bc3370672295289ac111025d44ce0758dd2a2630234062512f81da344a896c6f1025d44ae34b8516a253084c10051278c6a158a892c129023d448e2de823b1dfd3eae07c82851f56232a890c2d70c1d447e30d86110c7e1ea43d1878b0d6e152c2c48674a23b406c26a4ecf87b63b3a88dc7730f8944660ef81e8a043015c81051178c2a3cfa88ac66f1d6d444e78586769eeb3dd414d511181ee038a887c5cb0412158a886c12322171b8c37751098b9616aa883c09502f9441604d817ca20716f47884d19832a3462880c21d0d8943fe3088676a1fb0d6c123832ea1f7186434550f98c421a2a87bc20b05dd43d62d88678a1e704640a050f18bee43be2c784fca1db0c1416650eb8f921eec346868b0b1243a62f88672a1c305c41a490e0a1cf07540bf8da4a1cb173c871c63106be1a72870c3350f59437e19f8680a19f18ac86750dd860a401a86ac7711e5a3e2c3e490d4a1b7172c86cc6330772157a86bc17121ab0d5c346868b0b2217e418f50d38b5a19ca868c5bd0d191e5e31885d10f2d433e182865ea19b0c1416550cb847a099a864c23d0535431e11e85aaa18b05c418e50c38902183a860c1f505a1407680e8ea6a17f0fe42df8436a17b0fd47c050bb9d8a140285ccf410b5542de3398f0b0d1542d680e832ca0ef172c83b50b3812600ca0c0c16f0301410e2d890429d3b3a7478e50b183ea1502857c77b0d1542b636186d8a1573e4428050a98c2240f2853c5a904cd10d61fc80c10b7e10d2852c0fd0849428e1fe8514a14301f404081d2a13f01fc1d0509d80fe076284dc5950a05426624084a0855b3ed41565097864205fa84ac1f50a89424e2c58672a1230cfc341508f8d163ac428f508d8cee1ecc28f4c1b983611a2845c3510d15422679687c90d15421e30c861120e542162d686150ce5420e27090818ece3ee283fc09d01c941f61208ea6a0f7092c1268f4ca0f307bc13150778772115283ac62d0b921a6a839ce9d09fa162c2c786731e161a1a838c4e10a3d41be3bb87750d6e3a4c33985890d0d41b674984fd0b1e1a1a835c1d51bfd41a679684fea0cf3c2c33a506581f60a6a1c2c3850775418e81e84631fdb3fb43dd50618cea3e1418c505f8b9218b41ef83ed0abd41763dd8672a0b71f247bc47579e4613f22c0c7570f4114fe2c0853ea0b3091c14f505785e20b2a82ac09b01b9414e32e83ed0cbd414635b87a28cf70fcc33d504f82c613ea826c6130ace18fa825c4ad0eb61daa824c09b01c9411e3608711055541160fa82caa0873c0433a50418d5e1b5a81fc09b01bd1d9e3b3851ea07b16c4339503b873e3ae281ccf010ced40de30890358b623ee47808672a0673e1418d503181f6038a817c74f0ed940b62e78f68a057141c33f5025820a074a7f6c6b90a393ee623d8f9787ea13f233dc66304760cdc33d4f8787f213f27c1c6c10e220ab27bac0f7010d3cd6270863c9e5f173c34d4f058eb612b277ec0f901c5115e2ce84569d9f0e141df4ebd8ace18f2759c1bb02f930c63318c308a0b19a42824eaf8cde3b3a74dc3531d353a7e3318eae9197014481247c18a523c123dacfad1f2d060633481808f5f015479747ad8cc63a7a29fc52b0a7d1e9e3118f748f4b087c77e479f8cd23aca2a6c5290a991e663038fec8f2f19b479a479180963ee213fc05504fd1e3e11988ca8f0f19947c344f58c5213d23c1c6671f051e0604a8ee0863719a418d45378a4e14da2a5c5290a9507b601d81ec83d300ec0f44393807a0e4a1cac03d072902b601b80ac815f00dc05740a9806e02a2055c037015504ce02581328263012c098412f809604ba092c0390249030e02480c2818f012406340c580920312065c0490195032602480c883fb01340fe41ff809a07fa0fdc04d03f5049e01c8126872f) (ReplayFast.packedGroup 6 0x25328b4c6e322d1253e3718126929b14ac2968bf1180a2d945d28bf917ea06342058951129e159c4a6523f82be076c08180fd04cd48f62cc852d0a62083491dc2d3219148e6011806b017148de30684a2a46b024c0704c45a46a31141098c2ca46b088410b8c1ca4370f7c90d47278b2e1c9c18e523382a648c60d481d08ebf068c0cf82ea89cf04c43af84e6a45f1b54061522d844e0bb2915c60d093d48a62998bf4a44f013c0258bcaa44b0554911c6050c1a14b429784d709aa10f41de4cab9982314e655863b18a548861188264a43f11ec27f521d857617b238cc7190d81486e296852f09720efa90cc41b242f0f8c1d0521582d22f62909c6051131481e0209206a4231814296853105d60bb41b3820ca41f1f0c39283189fc30b4c32e48b7820211da44bc6050b321684306852d00a6014402b88b709b6117c44f8fe1112d32966458ca509562f42906c2b30bd1482e0b58a78a41318342505207822a025478d520180fa076a8fdc7711f160c628fac3f90a0147b63528f6c899f173c2888e8e898f131c267860ea27f11ec89f51c78c6a0baa8d8c24b1d4d429608290a4a35f11d480ec0fd084d3a2680e851e922b17742d5464d80a601440e7408f920e023c486864d122a246c3108e8911d60d4434587c90d7246bc48c891103aa387435491faa35f243c2a089151236023c8f8890c9d13245448d808f121a15047448917235e243c8f89200a35f023c48685410d5247d2744c9151222023c486864d0c7213841ae91af1d121aac19f8683121e471c8f64e899d1246c47268e1d240b040c7ff51af8a82245448d808f121a188448884e10c821e8c3d086b71d261a1c2c491af066219d419f8918a35f023c4868915123618843d08e930d0e163c3d18f231e9e243c0b38f4988f6140a48ac64d1227170c7a54465a35e1e82047c465122e18a47a4891b011e24642a0866f21ca430c48a852b1ef2244c3e185ad23ef1adc33944659e92246c04789190a8219bc30c833d23ee159490287c50ee618fc8728465122948163378f49240a246a8fbd2070d6e42a448486190a82439481d8915122647dc7bc52078f8648167bc90e512293d2632685c30c5e3d227b4c6a51ed1023e047891724071aa486f50e38a5a17ea047c33f011e1a02326d0e30c9a480686f8918a3ff17042bb85e6a3fb06ec28c50e38c9a2464354833f21a7023c48b464d8c9a246c33790e3121a439448a8f790f861adc24085410c6e136429590d3122547de2d6856723854396296863321851f5e251842109411936871890d20a21a5c31787d30fae0cf432650e3a1c623ac872891b06ca1444488890f121611ec7c3876b1ec21d6c3ba91f70d4e47ee8388916a3ef11ec7f38ec7122e24541d4913ea1cb150487291f5a3ea2462872d0e5067e47da8fcc62b05d547de8fb8681123147de2a091f5921e47c6310847b20e5410e8218fb8a1cb188487290e311d61a1c3e18f230c421504487847b20e61e1c48c81670d520ca4342833f0d55472619f8664a1cb438c47585410b12163c87291c912361884487891108f641cc48c86a9122e47b623d84fd1ec247a63ba9070a393150428886a5121e242c48c8fbb88f63eea872d0e311d6439448d83650a223b1c48585b71229439687188eb121e16cc872891108f616ec48585b5122a163c3e984fd1e5a3d843e487750d160d1431a9071122e15dc7f48fef1faa3fc432e85e7020e3b92872c62123d11e9e29487a6a1c7064c254890f0a2a145c48885cf08f6150486c891921ca1a9c48b90710eee3c8c35b909309f9436635290e2a0a3170c8714fbb8ce63c047c34f3f8c3a13843eac6730fa3414431e479b8c561362332c5070d0517ee240911489b319bc307446588ca16b42d889131d562422232c9070a8211941b88f3e88cb150433a87b11d263de2207c50d09b1023e34186a51236186448391ed0d16023c8f885410f8a1dcc31f82f1059607d448985af2385023e48d89070aca47c404785af2162244a047c56523da1864488879b08c2119c2318465121617142f582b905761a2c3e387c31e46023c4868fb9121d023e3a585650cca1f543e987d10fae243c1fa91c90a0217ec86c89150ace15b42da89130b2e3ae40478391073a103c04380a902863eea8f9c63705d51e6e30c879b0d1547b61a58905048247b23cdc79b1221160636780a88a9718f42c0854aa3e3141c48451ef9e22164418b51ed868a3a9a8f5c6311ed93da62e18f68a237446c78851e9a1c6246a8f3c3e7074147967c391e39e5a1eec33c51d79e0213fa2a0c54123ae24628f0c5091c31477e47581d502fe05c46d251dd87521f028e9c6a50cfd473633686310c1d15061a185411236416e35286808a8317cc8e991dd122e184c48991cd121e15047cb85751e5a416c48a51dda3ae24648edc6a923b30d0c34051d78c22185448b891323ab15ec85851d39212474c48c91d5122e184c8e68ea912254756354902aa3a7184430a8917122647461cf87bea39f159481d51cd8c2607d448951cb8c6a183a8e4c4fd238f141c1fa8908a38b18c417451c38f8e1f143c290578ee614e431f81e720ad47061cf8545058e12928dfc1f504c546f624084fa8efb1df43d151bb82c24092164c49d059146e6135826703de090c01951b7825a0baa8dac62b060a0baa8d7ce930d0d))) (q (q (ReplayFast.packedGroup 6 0x455e0749156a26703b4899512f81e644ba2a6c61f0a991e460a2879084ff089c13f471581d60aac9178714920b023c482401781ea005a91ac0f52469133e1b584cea32318b48c8438587b60e1221cc3dd087138461ed8e10a663174c06d829ea65f0d7c753532d8566432a987c625261d4cae7658316a65305bc280532786be3f9a86cc5c321b11cae1a5816f0e560c6a992c6310d391dbe7628f108e7f16242c6914c872f08cc3b741ed87a614cc05c8409072e1cfc0f652f587ba10f41e052cb87ce4b2a24ac4950c1d005e04991530ba60372002c017000a000c97a53238096052436141ed842e14cc0f6526d81f203849369022a6431434269464784920a4481145578456155c3238586a63f17142f5531d84464c6e0a786c2a633040420f9160a62f04147ff4ecd846a3b3298ac0a3014216aa989c0a3080d4b8e08092e2a623110c07d84769dcf1714773440d8b620fd42064c5582a63152987c6a71ed94c361fe8ffb261709f4984c0f911954c1e1f9840ca60b05640e85155a52a04448aa518b8daa1bb4062800f025d0a7603f918a852b0a742cf829495db277c2878aeca6071ee43c2853aa603090c05252ff8b82157a97ec5c10bd54bee1d485670f814436086910ca2d705148b5471985f6496409745718e3215c294fc3bb253e0efa97cc11d0c1d4bde04592f6a5bf09d496f52018102480297bc0e901554bd63798132a5e7077c0fd52f1a2e602e2977c3e9010d4bb61ef8086a5d7023494c52e983324a62973c1ab03a54b9622781af22a51d86091876109d14b8e20e80b888cf040423352e1888603ec06f52df8a9208028b6c3df02c212e48b652dd8de604ba96dc6c525b31b9c092516da2da0efa96bc4a9026544f60138025003a00b489e46f782661bdc1d752d58dc60492969c6ef0dc605148d252d1a2aa4992967c161250d4b3601691cb04194b2e29e8586a5930f841df52c787da13ea962c42101714b0e07e80b8a58318bc2859284a57f08dc04352bd82c24aee07b81d8a4b31c8437a510d828a443492c50f3833e43ca95cc57b0bd14ade8d58140a56b0b8c3074fe78d4e3f9a959c3df07754ac604980f501714abe08981bd0281209e8a98361246920964138825010d4ab61f484faa55700740128086a553006c0118086a51706d494551698d9a45a2953c07b00fe46f2952c38707414a8e3148627077d4a8611b8586a53f172c2b04099823a060a04bc097013216aa945c4bd25154a7629e83a0a53709d40615299885a031294bc19504e2030a94ac1952261495601c9254a52700e40a683d524a94a461c0854907594a3e0db9054a51b022c20580aca517055c87952898902136a943c03f01fa021a21dc43b088a16aa942c5cf0d414a0e3088674a05b142c816444986861a0a143c44908a216aa13ec27d050e16aa369c4ab026102be05786d322314a060878122a4ff0f842ac8388a4fb055c25e8140a4f7077c38281e8a4f31c240ff51018076052402583d9220149de262811b028149d633e86aaa4e7113c1dd5271842207b60ef81eca07f113c81f526f890213bc25140058e761b1400283aaa4db027413e80e0a4d70f6c22783849d9b041c766526980520382933c03d07a21b12932c08d0185498e131826901fe02e2930c4ab17a93bce779827f05d5497e04d8f1a824f0d0c34086a9024d497630683910945496e0a29259821a04ba92bc60505de3eb409d9018a48f18140d681a705dd490e9218c7b079e327a7ded2471f7a305a92ac6c50dce048a929c0f501260372928c043007e09a2927c5a304ce481c166494d8d8a18ec38f82fe824f0d0c341894d024e493624c82cca497020c8c14ef581e603ac5cb494d86861a0c4a681271de949261a18664a47f141c1d04ef5893a0b3255ac60505d1253609383430d0218342d1852b0a5a1994251923f17de2fc45fd8bf5029e00f41e8894d04ce098c5f6923906ee087c903832d17b22ad460282310b0e177c1f08bf917ee03cc0278f82956b18ec77a8ab502de295a4a6c5e105721794159894ca47f1c1c0ac8e0b04cd48f60da817ea1a7040c703c15903b5253e0a9914e929b14c4296820d17de2fec5fa8c0517f2381c5f5814f007a088c31d804d059609745b280f10ecb1b1438f82fa8e0f05642b9c0fd03b5049e1a186810c1a168c295852d024e08dc2c385e107da0f9c13182c50945049e2d183430d0616642968531129a049c3d78ef304ba48f42f580fb0126119e20f80b8824f168c1a186830d0248fc5f8894d0b322fac09385e5083e04041318bed22c202e41628bd901262e945c78299031209c486941278b460d0c341923f180a085c026894d007e16642f58bf90466097415d83d717d249240ef8bf50a6607b437f87071db61c0c36387650e5e1b9c0ff85730a922fdc4a7805717ea00ec5f885a30a560cb45ec8127010e0f7c5fd846713022aec1998a8488cf139435f8467072d049e0a1815b174a06240935249893a0b42923c21d042e302a922c03d00763042921c3d707a631d2920c1df19193bd6295852d128224f42b3893e929f141c8b0494d86861a042d1923f04d2099c16285e5129a14c41a185a304d208bc29686830d0248fc13382b3041a179416285071dea0f141f28bf1180a2d945d28bf917d62fec01b818d01e2013410b814d129e1afa4a6c5a1084a) (ReplayFast.packedGroup 6 0x3d5e7ab8feaa8b70ff42358422a73711ec7c351c18aca214e29c885321090e7e2838665205640ec754839f2382177c0f88485273550be2e3823d056650bc1335459821a4952a2bc3f50b2d1da61ab87688913199c2444f678cde3d9aa2ac66b0c1d4d76125935ca5d30234974529781d64a5a9e2c5a3278946660269198a387184c8e154538aea40ea3bec77d20994f4e31693d2a8a311ac22a544f9e461e0aa26c1f304c5150e2ba8542a60f118c9835063960e418c575544b8eee14729edc5c70cd6049c22482b3047a0d0c9ed510b821a442aa24c23b062d50d61998335133918ce3199434a88f214c3395445856617aaa21c6e522d548362e3920ca883171422c50b98b8a42e2a1fceab1301139e0a484e6a877127c250839b287550f629385af0cd216f411d8596a67707bc99d42c983ea0b2484a53d18cd64f42a19c3e509494fd69fa9432a87704ac0435363847a4d8aa1cd0bb286550de2e99436a687250c0b78ab68ed31da47529342852f08f42e382b3052d50de06d8298a86b0ee426d54338b763c42516c5bd145950c611e8298a85f4ac414c542d849e16aaa15c18b19dd28b62dd8a2ca17f030485f5429866e24eaa13c73f26714f462e993d0a84b05bc4f5510583724412a11c2331df14d66029805103891d769ac875ca8430fac23b479384761e4a8dfc23d237d507e3c38ec51e31507698a81828bfb18d42fe52c3812a4b0a8a6c3550b7a08ec8a64f659eca16a414d47938b7e0fcc3c953b787f24eda782cf050f89506e2cf8266a06740cc33b5417a812505c493541982d24e72a0bc335130d50567348e6f0c76394aa09c62f0c1d50462e186a0a81f170c747534f82a24d3aa06c34f22053b0e1b38ec28d5b0afc15e86ad0dfe07a2a05c17121aa13faa04c33906662a2aa03c0fd1985501611e82b326c5500e2e2846b0bd550068448786a7ff089410653a78b7a4e9a9fec3390ced4fee4c393f9a10a26029fbc339124d4fd67628f86a7e70d3c50753f1839a072404d80e0a74f16ec51451138b7a0d3c19c91131e213d9e2e38f66a733171c86344d386960d1c52044898a520fe49cc448789aa134c305860d0912121c02b93a6a7df05ac6d24f579eae0dea992c36b26494fb6318836b170d4fae1a4831aa74f4e9c2d54aed88d64e124efcaed13be142c4f34aed8326144457653e988d64f9e1fe8424a7cb0dac7474ae58b622b929f1c36b27c3143c74753df838a1a5c0e352858a224a129c7d315271d4f760c68cd6a7b7468413353d9868241f29ebc1ab03a94f560b081d8a7a717242af53d1824e431a9e7c46108ad0db631785d106d91ea63d4863c86db143c1b653cd86c63a8a1b6c36d0d414f2e03580329bdb33846f7840b1bd926a61a389a8a79307841324d6b818235aa9e3c57522e93e7e31b8f9ea78b18141ae8f5102f23eb40bb8f1aa787265c3b9904d132117f62e5855e8b27164c2fe8316a78305c40b4897ea77f18ac1828660a7774eec6fd53bd830e33a29ddc3211be50cae123836106554ee6313855e8cf716c42df867aa76f16fc2cb456380aa015c2b153b58b520992387c1fb0e1e1bca9d9c08504194ec619c837aa75f078417653ad83c208329d5c35f26f54ea61ba8dfaa65f09049974433817610ca3cec5290f394e9e124824500654e960b7939ca7470d9c87b53a185820baa9cfc3671e194e761a3823b06354e6e1ff8422a73316dc3c953978a06165418d5395812a060a9c9c63504160bb29c8c1a303a14e3e97c8182a71b05bc4fa479d8c461e722b0c5c90c5a15829c5c33312f94d2611f9348a71317441b48e8ea70f05a40b8897ca70b0ff42134185a5f206129c1c33d26d94e060f78268a6ff06346f94387870e101a9bec241067a0cb29bdc33d20f94de61fc8502a6ef105c2d5537587ea140a9b9c09701714dc6120832ca4c7498c04a8268a6df0d047b1536d86b63a8a790c02b1e414dae1b08ea2a6d336440c58cdc8ae30f5c2b853678452083273dc3a91cf54d960ab8140a34f082c8d350f78c6a43da9b1c267256243229b0c05300a207327bbc2971eee0a7a9afc02b01bd4d7699e832ea6b7162c28153598f16153a9abc3511e053d962e98f64a6ab091c1b0832ea6a70d4434647579e3211ec3ab87c2a0f308fc83c534d83de4d329a8c1550281034e0698456a69f044c0a0534d848a081c0f250619fd61ec47658e930c2a16b4830934b863617e42c88f108a7316b430a8538a69307bc0f2534782d63c729a2d33d233d1c9e11d85b90cd21c9a995c7b10b224caa9a1c1710d1a1a2c2c8858f0bee14129a0c1d722ea4cfe1f083baa67b00a4016817ca67700a411f9262a673419c788472b86661caa8d9c583236544262969108800b012c00250b58cde42d293dc21b24f545b690d916c8ec305343b04719828e1c62057c211015d3a6e3348e9aa63b0f6498e5155832a455296fc21725bd4ba607692e8a59b3ccc9665297811a4a5a99bc1b103a9465611b919498ab014c62a52eb81da4baa94cc0ed25314a461e992908da70524369528d81da4a3299ac1a503a545660749158a6670564812445d879611728d2c1492349466e10b919aa09b186c82652cb84624b2a89ec1292279209e07a8826a55f0544957529d87ce4a7288cc211223140fe0dc903ea45f0c148a347a78b6e1e9a887c635221d)) (q (ReplayFast.packedGroup 6 0x2c042de8621168228f47ae8b189e1316dc7845117a736133c58048bb812a00ca45cc8b927562d2245cc66f117622e45968ae726fa059c87283f5080a4dea844d0890a0122ee59685c3169217045a0861f0b8a2c049bd834526fa059c1fc943891730cf49bd937d048219bc4c2911716924f341b293451e42075455e88b9024e2fc419c8b46917327e451e88bb11724c54773803301ca2c0497c80c10d32348288bc66f21ca445c5a38127284d445e9bd8345284e14b42958b41167616b488b5427a6f64df4596834502ce09043378ee71dd62c041f89438a1cb187c3108b4121ca2c62995c50107ea141c573473f8bfe17dc2f9833506961cfca13932b0ce951e63d88674a86b50d44988339153951de0218041059d3e167c29448a8eb0e8c89f52fb83ee0e8c89346b18b6e4bea02ec6e50d620174091545187fa5142a39c50f06ca5042a38c241067a098a8aec1df22ba4462a37c5670f4d43160b890c50bfe13faa36c47b02e2140aa35cf851fd551a62ff85028a9718741d485b70a95519e19c8f56a8cb386434b8e14a86f1ec47f54f358c3a3cd29f7c3e107791e4e3348792a79f01f406e53b78d5617b29a3c33712894afe2d48422a36f46dc29052b987464f4a8dbc7b3210944e61988feaa26f0cd41a593388a97159c2a5427783ee09da836c5c508a93b167b0906c94ab3b1452a510f84160a5a4bcc56712f1282e2dd85bd1415423e1b782e8946745d4519508d869e4342840c62112dd41de1aa868ca0bb0cdc4c25053877218cc83b910f027a3d02807cf2d21d53e36346868b0b2244e2797c23b276d3b5e19b8ed69e3b090419e83269d37161c2f74a978e061c7a3aec75d09612a561a58abc95270d2c8304a8f9ec23b2c74d4a87866a4e747c2928294fb3c049fe4a73866a423213bc2a104ed29a614b82b3040617a42f683eb0b0d2986362871f05ed29562dd86868edf1dbc3c3473987f21ce20ced1b7033914fe2e186250a7d26de1a8908e9257115442ac3df077d0ad653e8a5510aa2a5c4958a93151e29841fa82b5136e0d4487d8f1d0f8524ae52a8855152e2a3c53082b5136e0d4442b8a950d5224ac0bf81d527dd215e78990eb0d163cb42fb8f9690ab215442b86a71525215e42a8a8f14c20fd415a89b710ae3cb43dd90a90d4a2a5242aca87151e298442a8a931e5e29a4816908314e53cbe15a89b7150e2a3c53083f508c614843bb8f1d9e46215ea32850090ab215c42a8625261e0ad41829053200e197445a85150b0a3ad4043453f8af64ae4807853f0bce3e3432e4185a62a0612547c2b5136e24ac0b5817f03aa367c6d08da50a0e2a547558a8f210a1ec47b093470a0213fc54b83f908f61a5c53492c114e53a1e2708e868ef71dec78e90af0d1a3cb42f8858920b9284e0b58da08eb30fac95f42b5856a2a1a39cc5bb0ead0ad639c82b514e644dc5348511152e188450987588e7344dc53487390eb20ad453990811e5e2a5c3108a1394fa3ee41fa87571e5a16f43e48a130d16036c1a28f9ca64314741d193cea1030ad45398a9309c21d648408a7c9e5f18943518f2ea26f0ad4539875914fa3ee47b087751d811d6689b8e9314c21ce415a8a730a0e40ac8e986a9152e2a4c31086870eb229f28c0c6a527d944de39c8a6120560ad45398f6509c21aa454947678c56198239cca950ece29842d8892b152a44dc33c87390f611d9e54a8767152e0ad45398a7d08f647c4843861526422a4a39cc767152e0ad453986211ec23a4c343858f0e711d9e3b38f6986d6503a3b3ce8915260ad45398a8709c214445348a7d0ece4e6a7b2c7750a3d3a2635393ec8e731e0c53e44318c321a1a15aca870e722a5421882b5152d10c62878f68856b0ad42188a930c321a1c3e486b90a3e1ce454a8e89056a10c454984811eca2984283842b09ba127c7088637027e135a7b2c6190d0e1d363e486b91d8110c67448739152a18a421582b5090213bc53e83f9027e135c1d18e11093e141c530846308621d3476047399d123d94530911d152e460454994370f623d84749873914f950de8429321a3a22a3a8c0d11d152e0ad430c86870f861adc7b28a610c2219cc2d68eab151d3d967b28a97223b170c9f14f659d123cac53e4ec38a420df423082a10bd93a2653484cf152e2a1c09f86370a1a0ad424084d509ba13bc54986191d11103e09f86370a1a174c06d83671d8607347b29181040e080c990911d081e02841d8829b0f1e0baa990c161010e0f7c1f48456a3030d9c7a34f6581b6174c08281031ec91a3e8c084972345121e240868e856b16cc15a8a130b7a4f8c54b42b5a8ce0ad4016c029005a060a202c501068a422215ac2b506da2a5c2dd8a6901b614342d9885510ae18dc1b3813f039a4c841d8848708b616a4202829b15864472243c36d152e16ec534885710aa036c15a813f0a1a0d9c0e69321076218dc2d984710872021c0b08486856b0db454b85bb14d20ad411e8203286d519e1b68a970b7629a406d850d1d854c86286932108ae0fa40b08471010d51960b5892a8eb316d42dd8a690b7a284c3428759210629823acc4a90b66163c1fe846b28ca0e8c89f944f0eb1519622a845901b6145aa31c351126149061089240a3131bc43869188a8c3022c061530981f24c242e280e2a8bf0f94022805101f20e5aa2ec6ab0bd1) (ReplayFast.packedGroup 6 0xefa46fc103246123363028565119e235c27b86608ef314b4298827f28fa484c302825b04ba0b34089934f255e261480c4523981614cc61044af91ae18142b288cf0cc213dc467852b11ae18142b286610b3212bc2f5947d02ae0ae447044af91c6233c29588d70c0a159459f8ac5119a19842308523278a2a4419a84dd0a3a137429587790eee1d6c39286b709de2c7c33b852d0a562d3431188cd278a2a4430285f30bea12bc09682eb068a0d9ca248a428a47118429588d70c0a15944678b3f158a14b45a688cd0cc2137490988e311be17cc2f884ef03662c7c19885230ef21ddc3ad86b7095a0ea4583846b21ea2baa46fc6050aca198432e852b158a2cfc2f284f908c2137446f81d926560cc426e85230eee1adc33b48df88ea11c483148d78aca2364467852b11ae2d3c2b288df0d5632aa46fc52b11ae1594467947d02ae0ae446f88e185763e9246fc59907d21aac2f348d7919e238c302852d0b5a2d4415088df16aa2c3c47082cb06624a0c3de86bb11ae089c174834506f9235e29688df16aa159446788d716a2238c909947d161e166435585e7059e314c083815125dd2c3e296852b04b623845ab86ab18bd28160a981d091bf159c4678b5128fa238c29686ab11c22c3c50288df02a6301a587c5650b32179c2b3852d11ae14ac29793c5027e2a6c593833518be096c60c853318fa0f8c1d08ecf08d632441d48b0e91bf064c7c78c0691af235c2b388de96b33c6c29791b901623ab25a8c56511b31664a2e48cf860a15942cc945d060a238c5a888cf0a5a238446c85650b32179c6178b5918bd30be083860d0a5614bc12d82c3183214cc63e804507c60e841cb917e96b314ac2968b578672404a467c5650b322d442f382330a5614b42988b4d119e32442a48c2f241a0832467c52b119e233408382330c0a182429683dd1f4a0e5c912902096a30c1435548e78a560ce44c848e19592159c56548d991b2159c470437986f23faa471c5650a562d442968b570ace2d64566856b0ad223944748599060a4efc0d9947f0bd648a498b82cf11ce238c5f68bef174a052c17d871f0d8a03bc1308b64a45316642b285eb058e4c5c914547f8aca23a4472852b16a214b45ab856716b22b340d993bf060a096c1679205245151f6302852d0a620bac13f914ea45314ac5a88ef3893613ce9148be883674efc18286050a5a14c416682cb02ba51f4116825d05663bcc15d820d0226021c17484f3255e06cc9a7547d8b3217ac98b932aa8f718142d1826528960acc15c82ed06de4d6c09d81bd2031512e2d182650566511e15c8f328a6f511c29b53ef81ea021a9e3c22b1e654ee6302860d0c1206a40d1901ea6f314b429793ee836706cc80c535b8c0a14b4298820d05d226141b74ef38c0a168c29685311de54cae5f88bef06ee2fb2976d11d24bf3ccc0ea914b8b32168c1b39211034e0a6a88ec60505d20bb40a981a90b32168c1b792bb0531445e16f829a9de73bcc8a7511383a20ba40d482eca1cb1834843c3e50941419e08c925e9eeb16642d18f751e652e7e5cf8c6d04ea30b21d8c5990b42020c23781410762116282ec52d0a62083430285990b4214ac48d858700fe0fac1f0928f08b2259482e80c1130a240a82ecb930bc22e82817c3eb0865404e4cd89910ace265a806c59f0bd13e8e2e390129ee70fa47d14f318c22444a54aca95278a17ea787c03104120ef254ac0750cde3cc454a863721863c367058c06952b04fc1ae8f0d21ee008403c8f0f077a2a5431b85c7202606e49444f319e620d74786836d027e46d43554f319e1a0cfc9b64f0d86ba403478682291e6617ea54ac07306ba3c3409f9355198601cc00d8a9501c20712784c3350cf13af623d90869d07160c2c280869cff3a0c69a842d1cf92d267428e7f085a34e25a3c06d00e24c3c5a384fa9683118c5a04b478c5e120426d4b41965a512a59dcf7905692cb679186b71f2e17cc81e4b198b8a015c02883fd1ee52c0630d8ebc95cf16ec21845c98b9218b42b14abd8aee4ee226dc05300ae136a54ac50d03912a2602b92ec947b0d544fcc5bd1dfd261617481b305d912260fb878b091122e61fc939b205e10da3c4c47b26f1153679d87890a991e761ee83be8913188c7844239965a122445c8a89130a05bc11c8b4721ca3cb49958682891308e41a18b46862b11ec334879d062a12223a8c5270b5a3cc47f54239947a27e411c8751223a2c6251ec8b915122af419a90e51e5a05c47688f8b0f7a19dc33c85f326b51c8e391831c8ea343947969116886714b42958586847308e42d885ad15ce3aac59d423991722a2482e8b4911722a2454a8b49047216d45a085bd147a4f1c59d861520cd08e65a4867111722a2477f82390b2a08ec51e82b328f61ec45a48e931e22188458c8f3b1682171c87287510d5617b423081d704163d741d1829908662c0277fceff28fa17d48a5547d9e2217c477f547b930a22e454483370cf147be763820ca1cb1f2445c8a89157a51ec5a391d906861a945a4834b1e762d0487285f9281a28f49ed820b285d4396a3d8b470cd62af43e491d90d4a2d2445c8a8906962614199872921ca47baa3dc8b915122af419a87bb1fd62cec33c8eab0b622b9aa1ccf2d0f921dc47c5942786963e329e6c52b04923d348e65067a0ce3d6c346868b1ef2)))) (q (q (q (ReplayFast.packedGroup 6 0x14b411b85870d8e0fb40c785e1094623a490382c30b460cb4a1a8c5e831f08dc817877c826b059406681b3026a0c14295852d06f208dc2c3902f058601c40c787790efb16649db43798586317419c8803031f168c903832d286904d60b280cd0b3204d418486c7031e1df41bc823328b91df62cc83e30dff097c2f54379819a04d418486c7031e0cc40b2803f05e218142cc860d0a5614bc1d087d728ba058c15080ff072e3e941bc83451f591b1e295852d046e1b1a292c7d707410ade2cc85eb0caa17b209ac0cd060a04d40c7816504be23620c7c165019a166418282d104ba517209ac0cd026a196491b4135819a08dc09a4165819a14b418483010a4a0b140b292cb026905960b280cd031e0c2429282c103ce0bc40d9852d18ba0cd447382b5056e2a6a09ac60d0a5614b409a858682cb168c066818f061214941608267265a0b1418181b30a5a23a454e8a4b0f1a0d1c0b283330efa4b2c37f477d977631b416a836f17aa064c88646ff819a149416085a304ce0c0c474878d058a183409a41658c1a14b40b28c5c8d8f0f9c2c34525819a0c24180860d0b4614ac2968269058614942d182650566063c13480cd0586512c0d98c17185a3ef45dd911903be1bfc37686c703f61df416a8b9f18da0d341a389bd248e30123bec60505de2f541b7819324b50c2618280cc856f1df429c418f819a06cc302818f06b64db47d682c3056e330c06681b30c1a14ac2968c05046e0c24292c5250b0d0c2618491b2856f1664295852d00fe0adc7d180f701f630142f686552541230618292a08ad314c429780732795063e2b48331031d15a606685a30ad223041334569836630142d1856904cd063e06685a3031e23041fd82c104cd23060af86050b4608cc7c78f3306ba3d4437dc19f05dd0fee2d18264831f0cf45f840cd8b4603344608265019a0fec0c7452587ce04d21fdd213240e0b3a0c7c52517b22ff406682cf20161494460818f019a0b2c19881b30a56048424e924511ae1bec4ce899110a60cf4498817102ea240c29589911fd61ec4765852d132e20045f78bed055a0dd45f98367123616e411d94490ea20fec35646fb814e033416583310a5605bc0c886fb0f7a0cf454e8feb1521235e2958121014e0334165833116662ce44bf8feb0f761be40c8418f8a4a06cc0c7914f11be274446b921091bf063c30282eb128a033416788850a4a484c0d988df14b651ec0b4920717b1063e4a280cd059e149446092130b46063c4e888e317b2481c132418f910a484c06682cf02263c6c4a28121159a14ac56286150b5a230416583310b463d4c52d8265014e19d43dd86f9031e05bc55c49ff84560832471c16b1571237e302852d0a620bac8a7835b041a235e1158c04919f3f8c5d248cd87924952460c525036630142b4c5e1180d149629685310a4a15a411382b304191dfe0cf81d08ef3178462f45698a4a51f40a9860511be0ba2292c5250c0a15a4175815303aa3f640ed93c500fe01f4467456985be075490092108a4b181417482ed035207521d8c07f00fa10ca156c21b043e3032066c0cd03ce010c90981b30c0a14ac15682cd0a4a0a84a3e822d02a2044c3c68f1b05660aec79982e90ef204fc1b790b5260a026c1d885690efe2b144738bf08eff059c29c877f1ec2230455c91f5155123066028bf1067241722b4ca4b140e3f3c5884525855a03340f392130366168c46c8231249e0cb429292ed265514962958ac5159a296c29c87410f6e4d1c7f542ad84b603340d981f3067a4bb460281f3058e1834296843302cb4b2c09ac3ed0945033602186050a5a14c429286610cbe16142f080cd019e0b1c19e8261026a44740ea914b041904d60d992130a56059409b81351e360ab404d88c0855b16642d085a3014a4d6c88b8298819f04ac16640cd8c0a149432f86610bc214c42c28583055a010c909852d1d060334175914f2422083414680cf059a04a45ac40cf84c2075408440cd8c0a1494330804324263a0c32f85e10b0a160c1568569058e0cf413088cd1e36233c08480cd019e3ccc84748cfa426447416f8f74919b06cc295811902760754460c8c118622644548921513fd23060ea8fe5133915a602182cd02262d62292c2ad2426166429285eb28fa055c27b878c8a4b010c90986050b32160c2c28653243a17b40438ffd28f90ab62578525055912be30286610bbe197a156c1b3180a177c60341b38c0a14b42b288e3119e235c31c86610cba137425788cd08c2179452182ad03662d142928bef17da0ddc7f68fea8a4b010c1f492130c0a04140b08087044a444a0d9c6390aca1814330865d0bca0ab40f3804308c218542d684dd242615ac2b481b306620b1c1308feb0f721eec3c286b90a7600f498b8bef17da2e945b2814b01de0bec38f86c50a4a2302156c52d159215ac02192130a5a14c40f982ad229e4844106826d23760be65f78bed05f23ed415342ad87d2055c62a808717de2fb407382ad05f12bae02185a304ce07cc0808086948718142b288cf11ae198446684af059e4c5c779441d883a0e82470c60d0949233625788d70c0a15944678661242616642f5947d02ae23343c688e109360b3a3c6c043045a1e32470c5990aca17ac909852d0a622384113820d056e51dc04348e1a8fa181417488df09e51306296852f0982) (ReplayFast.packedGroup 6 0x2fdc5fd8aeb174a14ac2978b65031a2fc45fe8b11074210246038bf9085a0f545d2814d01da00e4024852b0a5a2d142f08c1b17da083c10f85870caa2fba5a2cbf9085a0f540768049180a2fe42cc85eb1836096c10e8be896230e6c6038b0f8cfa1422575c065093a2bac5878b1117f92c9e5fc8bfb017616642d0805300ae290c5df84591f6e2fda588c49d0b4214ac2978159034a2c441d08edd084d2c460ac81a521392c3e24e8cae95d71274575870318012bae5fe8a9782b206948124a438c0a1834029805709ad253e02890b28e2b09cc38a48bb82ba4ab23cec1131e3501965fa8c7900ca2eac02081591efa07540ed81af036201fc03e806b01fa040c7ba92568ebf06bc0ea4711824e1422381c1591f611bee0f38a42874b14b4297879c8153069c95d406597ea01945b980fd036501961d280a9030e2f7c5fa806503460752032c065074a02a437d818717be2fd455a860524be1d7c85046fb97ea130608181b2874b01946248121043e086c61a8b07182102a637d8c7500ca31240a580a91792043409183a501e651f461a43a5821a012c63a80651892052c01c852d0a5e1b8437386ed0d8a0f141e48c7325ae0efa054c065024202a4167410f8a6214bc01f88ba81531bec63a8703007213040328c4902961c445ca80490d7e1b341d286e700a614c429780430246042c007810f00662f7c04a80a916e51c461d286e700a60194624814b0e223044021906725022f7a388c3a50dce1bec63a870309820194624814b0072048c004801519191c0e0328c4901ce03cc07680f1186a2e545b98bf5129e024c0d38c21050203721d2c6fb18ea1c0c38880f301da0e9461a8b951842239e11388c185023cca388c6fb18ea13040328c49029600e42cc86c5009e01340248c7318422e54388808507c23ccc14085ea8e2300e437d8c7509820194624814b0d8a01245ca804f18e614b429783bd089e31e2260c3c507aa0f242608c768df72fd408281b280cb01945fa430f811602a2032cfb300c90aa6142928e80cb2fd466182a918420c3c0328edb074a1b3430280fd01ee2dcc5ca808b0152061c5ef86fb03a90c3e090830f00e601ac07e80f727720752187c15f055230843888c350426019476d83a5009a0c3c01c939103a22f7c0d481ad17922e540a290ad252d1c467d48bf4874b31d407980f1186a2dcc12e911918210aa61878c7504523ccc15480f301da30d41408b94861f0f1418742a985520b645e4814504523ccc1698c63152e00e42cc85a30d8a1bcc59383a4855308a4799826d05a6318c16c8bc911821bd437987110db60aa461a8281172a066ca3080c916e610ac216825d18e630449bc821d18f50aa61148f3304da0b4c631821918220b0462c8373055123061698c6305b22f241148f330b32168c593925b186a0a6c0cb8219044231e45fa8bdf182231ec07b903f008631cc774916f18ed01962cc85a30dde019411482d905a62c9c7998bc918c60e9692d8b4f0536065c63c8bf517be03dc99a430f8a5614b463a83d5248631dc32c92a080cb30841d28c7905aa318c385860d0c1214ac296852f061e01940a68bf518ee45b40d5927d18e6009c4608c7b0cb20fb495048c1a5be15245ca820101ee465a187c2d518c61c2c01c88c115d62c4463d88e7163e2d140ef8c1100860b049bd8c59061e2e5407580e9161d0c3e029852d0a5e419c5ef830f056a1524639844f169b132c1e14b45a35a07fc0fd8b950a9209b40df80e3089e31ca588c8c105aa318c0aa8053009a1c2c11b8b451822077c8d681fb172a09b413781bf01ba30d400d809325522dcc1e28b110d7d2d1611b8043060a021c81783c518ea1afc07880f3161f2dcc12e8c3495d7084c10b8c3515d631ea460c15500a601fc4608211042630443c68c349183039c03f804d0a5614b435f88e7118231ea1d2cc21009a1c2c37780390c0a18242968bc9028a043492d813309522d1461a8213169e2d3403f80e7161e408435f8b9518e609c41d29128969f0514086813309521814304852d0106058c8108c7722de31ca587c6050c1214b403f80e701f6408458786be969b064c0ec8bf4968b064c8a28bf4964f08cc1698f3305b20a046318bc9172a066c92d4b1f809a085c35f4a97809a012c61082d91791253e0fb894f02060bc4302911283d30bec54b81e8929f0bc44a74b1181e203a463a8b9500a23b32587cc75079231ca473c3c511ce0f34260c4c118e52c1e12d82cc95d7178463e4acd8b32168c88b93c6959708ac81748df91be01542cc85a306c23e9c46f4ac9977e06545c74ac5a7824e344814aa9978a2f542a48bca95232a446404a4b94962fda54dc52b0a5e4862548cc9f0a923092525cbeb0a923012521c5ad0c2a4c0c84248e787a60f6463b48e398e614cc60948df82f24d5246cc5a324a2166404382bb0bd62bac13148d7998231f42998c1889e713cc602417982ee05e478d477da86a296c9a38acc8ef306b476c42b78caa08dc3028bc1056d033609380cc86f308dc8174309846a10ca0d9ccc303b6054c0ea80812421063e2d0852b0a5e48fc21383a082cb19f45fe41358a5614b411a85870bc2020c78640cd819a0c1409a8acd0a562b1430a85ad0a5a2b2406682f1159641348fb87a2826b0c2435581350366330209ac309026a0594066860d0a56)) (q (ReplayFast.packedGroup 6 0x2e0c1e688cf16da03ac11086d30dba054c3bf46dd883a2d8436e8b5d152f0514a2c46dd883a2d841f183a30b32168424d8b79244612ac4ab8a9708bd1b4e07583e3083a01145b186dd16c2065494a86d90dca1bc436946dd96c6023411080eb079a041402480bb00a631540a990190216044c5ae925502962dbc772822f16d62da413881df018e466c38486dc919f10745c183e3017601145ab8b63011a233c593805f018a1b6437286f10da62d8402990190f1e044c5b7814b16b92c9e20e8105008a2c9c136944716d6152413a8b7124662d8c46780bb0c0a1834304852d16fe06c440e8f8f02b2407a5abc41d16b206945bf4b27883a02ec0228b63119e023406586d90dca1bc43698b6100a64064085811302462d72467c105033206545b8923316c11b5e1d186d701d203ac467841d0bc62db236bc52b0a5e0f9c1d0840907461b5c36786d925ee233c54d8105083a178c5b68b2701922d3e0c98568964f09b413893c716d5233e295852f07ce0e8405d85990b42233a36bc52b0a5e0f9c1d08409074602ec2cc85a10dae064c8ac8b27119f11645bb842114ca1f9494382350456233c61c827118492c9e20e85df17091b4e8b5811116ba1b4c5ab46d7874602ec5a78b270dae022c4678b59953604142b446d781760e8c5938b4f0a5614bc1f383a10812181429680c70dae1b3405588cf020a177c76c81d9010222d42c34b5789362de2467c52b0a5e0f9c1d085990b42168c22c8b7708421f94532890b119e4a1a593c3e7008a2c9a5a7c3e7008a09b49e38b4f184a09c45938c38969f09b49e3841d0bc62d3c01b8b6b04e22db25a7cb4f020a09b49e38049183a2d4460f821f15fa4f546134b51820a3b625a7c105009209c42f18b4f1db230ca5a7c21515fa4f5461e4afd87964c6a365c52b0a5e2fe41f18a9b083a0e845b28409006e022c07480ab0d9e1b2c36a80c704da2bf49e38beb04e2178c5f64afd8dca012460283cd15f62fec24d8ba522d62efc57e8bef0296088c3614afd85b22fac13a82d517e52bee1e6870d0092183426e931d09422fbc1628be9043a4c8c5df82d505b22fcc96f8bea84d30e8c00280bb0b321684230845904d201945fe8497074614ac297895d15fa2bec2b283e7247e14de29b896295fb2fec1d186050c1a2efc26b84ab12ad2bee296895f0a5625743028c051496159c4b082d90cc109a6032826915f303f45778a6503b51bee210853ba4960e82134c065000a16841d185990176118422c82690a76125c7be86050c1a13445aa8ca512ad14ee29585a10a5e109c53283a100fe4cd46574269874602ec23085a10b3211643f28065008a4064094852b12ba049c4b186150b5a1f9403280450c0a18342d18609203e054c13483310cea1ee43c2853b03ce382c1324269824e258c295895d0b461bec1344af18c1a14ac29790870741233e11582988dff03f4982456994ca0742002c065000a15a45ec88cf0dfe2ff2575c5ad0c2a3cf237fc41d0b32125c24e8525174a062437f8bf0919f2d944678895893a2ff22b4c00500ca2254575849d00ca02ec2d085a3014a0114302860d0c122bc408f901f0ad22bd603681da95e302ec0228053203204ec0ea4aeb94ca460c2d0852b0a5e0e8421381051ffe183425085a10a5614bc1d08703084d2996022860d0a5614bc041808100da01ec0b0943b0741225605d80650b321684295852d0a5e03f420e88951c220f6c767845b0742143490d842115ea074a44ac06515d60014578806501fa14ac2978895084245e41d0489581fa3ffc2d0841d0b3202ec22c889501fa29940ed8af5808a1834040806d28752996295852f07420f9c9be8be115ea18143068a6502de05ac26b81ab135929966518af502de05ac53289ad095606ac5e74af5996614ac2968af915f6159c9df8afc95e32bc40324af39ffe4822578ccaf15df108438848958a5614bc5778895083a108464c4aef8a5a10ac708842d15d72bac2108c8895d714ac29788958742020c2b9441d8a5614bc1f1841c800b2bac0028b51112a01945a78cae912b01942d0860d0a5614bc44a90e50742128498b8426912b02ec03285990b4214b454d845b1c222254550cc9b085a322a44ac065092e14b4708860d0c0a13445aa8ca50a562bbc5788cbd1542159c57986a7112a0332550c065092e1834302852d1c2213442958aef0a5e32e41f3923f15ea14de30a8536912b14b4578852b15de0194022852f112a2bcc30985670a6e2bd4925923e8a6f16b429b48958a5a2bc42da861f0a562bbc44a86a903aa2a8457a81790b5a185489b8a6496ab054c8794b51800a30025a7c52b0a5e0254210909f25892d1654d8bfc800b2bac032860d000a2a6c2508bfd034a46ea002cf7d00092c9e3028235061217845e0806d1f1d001657580650a5614bc5d28bf901da00141f2921b25160e847788bf7177e10242168145021a2c443aa846896231b94092400597f203b45758ba5017601942cc85a10c1a14ac296852f17f60534002842b08b20f6c76783a10952132c285850d0fae2efc066817f16ca04340c6808b17e20c845f98c930336450a002cbf917f60f545758ba5029a2c9c07680650c0a1834295852d1c222fdc2168b11021e046426b8bbf09562bbc5788525180a15ac00245258c1a14ac29783e70a492c4629680651c22) (ReplayFast.packedGroup 6 0x238c2a48522883b0e041d543db8e1e04ba17cc0f905510ade2578432845316642d1852d0a6208a41068ee505a6041c832421d80a61e720a1c5990b4248d406e81c308a9042e302852d0a62083414682ea80cb32a49308c8e800b01940858005028629940fdc0f703b5050e0858005028607ec0328605092e03dc66186610b3214ac297924b247e1aac0ea81ad035e1a82002c065000a042c0a182f9043a14ac29781d50df60014032810b056e2e245ad8187171a06945cd42f9843a2a6c15b8b8903aa064c17c8153221a2e2a17cc5990ad5087615b821d15e50ade24e8e07043b14ac297807f0a6d050e08580650a5614bc1f383a1028612741ed8e0683430444273414380ca00140fd810b028606842f082f9008a18142cc85a30a4a087414d93c705d108760ea81a903464ee420e8af483430f9c17c852f0a560e8429684970ca60f6c2c3822b0ad22ad40d88b9a828701941f3852b0a5e0e8408580450b4203dc10e84210286125c0b08427079a07620a1c06503f6042c10e83e70842149407b80510bc201142d18265046207540438193034e06840d78143056e32945bf8bd117ca2edc0c3910a884301441f3852b0a5e0e8402285a10a62127427a421d8bbe07ea085c1fb000a01945c7821d0bc20be45a2810a85f31954363410b80ca07ec0028b8f08422e945f7814b17f200e4295852f043a0f9c1d0840917da03cc10f810b086618e43298bfb0a4a0f545b282f917d6013435f86cd0dc602b4007812485f32fbc5f6821f278e09b414682f906ea2fca085cbef17f22e940a5852f0a560f9c1d08051008a1684298822b04622fac5f4853b17f6125c21380930066042c092927b0dd114ee0268bed01e62e9401c83d524811086295852f043a0f9c1d08051008a1684298849d084213d62138093025200ca210c5df043b2d1444a8c0517f20f5c5d284f516ca03c436e821d029605345f7945f17f508762108be911ce2fac0ef804d180a087401d80450d7e1b8c29d916317b114ee4738beb01f20144298852f0136419c0198bbf0216466227ac09301ea4b145fe44cb91ce1814177442197fa10845a286dd093a2c1a210cc05168a2fe411782c505822e942658bfb029a482427a8421256113d601c8bf107ae168c5b2826701e206348b48b1f11822faa265c051008a1684295852f07ca125c0b183a127de109a0fdc005180e01940228605099613d40c783e703f514de1ed83a089eb019454d8cb48997126c24b8af107b62e642b481af195d0f6e2d091ae879b14c42978051012600cc30681a70342047a15bc0f70c0a18342968ecf09aa069c50241fb83f6197c0af82b7061301ac0ed41fb8b320c242f6418f8b32179a002c065000a063c0fd80650b4214ac29783cd07b6056424e924b074215cc21343db87b6075220ec6050c1a182403580fd203d0f6e296842b1c222a840d281b10c1a18140d580bb008a18241ed8fad203d0f6e30683db15de12821edc4970b4214ac29783e5074245dc21343cd80ca1c0c54d810515e509a60a2910a83f714b42158e110c0a1834295852f17ee10b45fc8c0107c62a6c20e83a116ca102401b80e925ee1b3c372876304d2126c5fd83cb03f62efc26b84ab264605244b6820f09d215b431c8433180907ee3868b6501d200dc02480bb15f630142f18acd17da2fac138821303f62bf40ef8bef058a2fa2134c6050b3218345d284a122d62efc0ab84bd251613ec5ec91630a2614540a581c117de195c34e418f800a0194134818f17ee0f34295852f07b60e842968ecf1c2202ec2cc85a108b6132c5df84f508422ff227ac4090b422d9421392f7093a1b3ca218ba4879b14ac29783cd17ed063e032852b0a5e063c1f18a9b020a10741d0840909ea2dd45a7915889eb14ac29783cd87c60e84296846b1c21063e05d8065008a18142cc85a10c1a1824296853b031e015c7088ecf079a116c90d84cb0a4a1b4a0c7c0bb0b321684295845912ba16842cc80bb08b214ac032853b07ce0114302860d0a5a1f943618587056e063c0a98161116a13d435389570a2632920c7c06507ce1f942b29287031e14da361c0bb0b32168c11a822b186e308c14c8271121514ee2cc853b02b215ae70585ea8a772be405d86d7175a323c295852f0a762dd401c86cb07ae16842cc80bb08b203b4024852b0a5a102421392f7092e257c4ae86cf190a15ac0a686c28daf011430285990b421834304852b0a5a14bc02b8e1107b63b3c22d83a12436132c3eb86d39efa407a365c0bb0b321684306852b0a5a14bc6408e1107b63b3c22d83a12436132c2048bcd079a2ec43eb916b16ee1b9c36892f6879b16642d0852d1c22116c767850d0a5614bc1ed83a1093a40742b44269800a02ec03280450c0a16642d0852b0a5a0e8c13486cb0dae1b4c22c8c9f079a126c4af895d0fca159c4b086610bd6492c3c743cd8dae1b4c2d083a30b3202ec22c85a30a5a2ec43bf8c67079a2c9c5488c25053e09d45154b2785b22f340cd910c879b319c5d88039193e0f3405d80491896088c0a588cf18723bd41398375208d233e58382ce8eff16842cc80bb08b214b429886dd04fe2a444af46dd8b3217aa369c60d0a5614bc1f18a9b020a0e8420486d322b2064c36e93d509411b760ac86d30a5614bc1f183a1081245640c990248da7107408280490176))) (q (q (ReplayFast.packedGroup 6 0x161c7638fdf06620d147e6883f007e01142f18425067a0fc43fc885b116208ec0b790ab0635007e2b9829111920aa44728fc511b615844698567007e01149f4807900420ef400f80771f9a083444e801b00e6038429384090f9a20fc020803500863f7c73b8e291a763a046838d5d1c6a0cc419e8535017e0e0421781f9015e216c35681870e4d1b4e01f80450ae60a449f4804305423f3441f888128e209942d484251fb21fe437d885b068e006c03980e111920aa4472801f00ee236c37b86d3041a234c2b38d2304e2372237dc5730ff2227400d80731f9a038441f8041007e0074410817b1ad51bde020803f003a006c03b80790bbe161c6ff8cef1a9e41d40c38eb31b491ba62d484248daf0a4443a42899f9a20ac2e1834506a61a84406850f0a220a2443246d38c5a170c01080790abe4f8c26783ba8d9f3fa42bb862b0d4e3f847f345619d8e158416994768d9719f46f146c38b8617a227ac5270a52232427a88d28b03061c6d342a99fbe0d0c1548581067a216a2c0c3310b0216f4154835504764544a3b86c311011b1e74a940c8d870bc41bd458185523f3441f857386863f7a2b5c6a90d0115761aa855c8ad309047a842a98082010c1548543867a0b42154c045212a0aa42d88fcd0a8615a44148851108a16f41a78615267218647e288588ad3011484a82a90b623f342b488751ef620aa2b4c045212a0aa42d88fcd1fa2157441b87d320c205bc419454386623f7a292c5c115790aa67e68043008a15141548861105a222c1a786150b5a3f7c198833d2246211a154c043008a15147ef8fcd06620cf4292858d0b1216b443a883710a21fb41a786890f623f149fe86110551149601f804527d23f34292854304763f4a2aec23b13f1150e51e8fcd007e0114415882d1fa24fa477f85bb105d14964248f2910990aa601f80450552223a27ac043008a150a279cecb1d260d5c7c644e7848e0d6c8d344cb9daa350a228c04b152d10fe31385770cb510e630a903c879b2b9c78590a887671d3457343a59d423ac45734389848e43f47ae820b0c6a4cc43da42a9a7d20aa446d80431d52231c44d85ad1e5222ba154c0750082011403c8507094e46f42524291808601142a2428990d23eec43642878a2a4e22102c4fb094507f67c08595218907b60ca8d7083a7181c25241438d4e1e5a06ecd970d2e368202ecd971a3235a202dd1fb09fd01666a493bd1b3d011e3088f3e801b1aa433f400b80aa01442d4859d053d002607d843f08ed001e0248d0f009a35dc6c48bd317a2001c03f800905120a4406a80dd0b55002600580491a1e001c07d80f900fa01fc0268d771b122f4c5e882871e1e08342ad800880170124687800701f203ec03e804d1aee36242cf81e3041a00262ac85ea800f01346bb8d8917a601246878bd10286074c14381e3040a07f42ac81ed08a2232c21f85eb000e360c0d68d70800f01346bb8d890aba011c1a280091a7a094c1288cd5000e35fa004cef905d5001e02c800d00160024003805b031a01742c04205809a35dc10281fd9b1201346bb814317a6012468781d317a20a1c0f18451087e0834113822b0bd507b604283b30419074e070802b0052027404f8ef727660ef20a1c0491a1e01346bb8d8917a62f44144828105220a1c2d5927f0bd645d421c410f82ee4d5206ed27f22ea0e22049c08114460d2450b408186ae0d445044063891e183a00ccf790b7a0ad47ae8904802b024c00c8bbf002a00fc07386051986076c0ea8fff010602040ac8433056e0f3432f85e100c5024e00c801501ce00145ea80dd179a03b40798b8b178e024c473825d178a07b45e140dd802a037420f871081bb00645df80e71ffe14da05ec2a90009006605e801901ce00141c8860d1ffe128a05ec1430031018e77a8b9301da30e200cc01501ce0014302860d021e018c0878bd9022203745ec8015007e039c02f8b8f01d602345f6825d0bc62fa405e801900ae0e941ee84e70a4902f6298852b04ba00141c885e309e62f6402f8ac90a5a511c13f90fd038a26d447d816f13d900660028bf70702301402d8061007a2fac52581df00321abc39e870b252202f40fe410f802a00141c8852b0a5a074c5fc84cb021e017c02a8057171e03ac5f6825d0bc613cc52588c48997001400a81d317f24c6408a82a8875f001498c82a9872223820e9c0e701da03cc5c78bed0552132a06ec60d2249018e5fc80ed01e62e3c5f6809311ce017c12e8beb023e2fa40f680dd1809017e01f85310a5e253a00ac4f50ad2005407780e917262fb4073852302b2074c0d78c40802b51f427a80e901ce00544738cc3171d0056a3e85730bc615a429283a509ea03a402f806300c2039c002856b0d862fec5f58a4b17ee0e0425583af0dee1d1c00a92788d873b642f29247174115aea3e84f501d2039c3028bbf0ad62e2a292c6050c1a149426b457389ea03bc07480f101ce2fe45cb8c3928fa239c302856b8ef20bba2b4c4f50ad203c45fc80ef240a30e22b4c0e71ffe13d40778bed0a7717946034537800a0e44915452587ba488a291d25d000913d65bf8b6509ea1d7c5ad44f589ea2d9407380eb16da076c0af88ce89eb2d940a1c15901ce076a06ec2ef046a024c01f86050c1a14b4297828501ba050c0e192c91dc6057426a44e7872e51f2210c0050722) (ReplayFast.packedGroup 6 0xad4428805a8b671e7c18c867d06621f2439b868b0d1a17dc2c785b309fa3d843ba8ec2909315dc7ea91ff0ac6197432d83e902c6007a18cc31f0ad61e7a02dc7c90e520c642ff805a8b2317fc18c431f90921f242c8884721a20c7a423c83f21f614b434685bd109617ec518483fa1f63cec8688a448b231e7c42487c921f63cec136831f0b222c8415a883f0bf60d6c33e8c6e8b231f2487d879f109209b418f88470a5a171c39b8f5b0d161a342fb858f09fa3d843ba85910cfa3b0c55785fb14ad211e1988f5b0b234db4423431f8f9243ec79d87291eb61a2c34685f90b220c7c0b788591325210e345862110851e7e3e490f90f9243ec3cf87bb10873cec7ad868b0d1a17c42c485bd0ce6210a3cfc7c90f761e7c424868b0d1a17c42c4867310b521263e490f88f3f1f2487c87c90d1a1f243dd85890f3e43a4345479f8f923cec591868b0f923cec80288d50b762c2c2078a010b2243ec39485f90f3e21242fd90fd06b631a47be8bf290b716f42bb8a331f123f74516485992c225bc7ae89169087210c5a94851856a05bc49f484d945a1a32425c5bd141628347c48a1490933cec15a8fdd1531211e2b5884594ea3d745354843964a29247ae8b0c907f0ad49b68a4480b74d2c02d483d829e298241cc16f0a69206e240813c8ff308949d646338cd617042d544d1866a3b4c9ce445f8cd63f021dcc75f0c1d04f686d8f39045608241dc86350b96158c3fc84d10c6604f40ab87631036117a41bc367027e43da333c66728ad20ce3af838e905f0fd43ab482d8c4a197a415c33506963c443e187250d6e19dc2fa8e9e905317fc18e48219e024e6a3d2c241067a4df40fa8eab24c508a60cb81470e4e49643d2401b803608a210ec01b0439206e00d8f72901b006c46f4179803605e2404c01b2771201600d93cc8fff006c54447f98036414a29fc01b0a7d1fce00d90b8873f006c1cf47ed80364f123ecc01b18a90e5e00d83968fa7006c83d47cd803644223dac01b20351e7600d901e8f1f006c80c477f80363c7a3bcc01b15851dbe00d878e8ec7006c7a043ff80360ffa3afc01b1e991d6600d8f1a8ea3006c772474d80363ba23a3c01b1d5d00ce00d8032810f006c043473d8cde05fa390c01b23711b5e2de86d683ff1c840ff473b8cda504a207c01b081d1cd63cb91ee8e6334940cd8d728e4f051c097470f8c5e51ca385c16f1dad1ab601d86ac8df7013c57e46f78cc61d422a5c6130a951b5e310876e86b3199c797408186b2020215bc3eb056d1b4e07b87788d87054c97342118422457220ec3c708390e261ad83888d830844979464b8d4a1b0a2f1c0e928c10e562408394800f012c0034573a62a3aca2b0c5c52619150e9d48dd4846b006c1f68235158514d619b90328a670da42e890c882370bbc174811b26a113d66c681951a6d114e0b890d51f010ef624084ef09410eae2058e00872b015c02984ef0c52135a0ecc06d00d6076218bc453089616aa154c1c10281038e0aa927722c9027680b80e301be02742e385aa8523006c3ac42898c6e430a009c6db0e76031400983aa84ff0e041e3839483ff00dc07886c083bf077c938856703fd07e601b80e90d6904c631b84d109ae04fc28c40e1875244fa05fc0db0ba60d8482c40af8c964be203cc369221d00ae015802f030501de19e82ca80eb37fc1ba8de880e70f441c940458292051c72a4043848602d41324041829204c201fc7291f163cb43de8503006b162c33c40219ec23b2c768401f8036041c76683970cb90076175827f05d9006ea3b82a9003622140108845003e007430a85ad0c6200fc2fc8289006900fe7ef8331003e007430a85ad0cea1edc3b98fc505e2006c43e82a9110a007c00e861510e24134320887909c23b7c2408868806b3f7c198801b004221147e6882b0476007c00e946b062d007636b801b803a007c0108fcd003620a419a947705e20a447ab8836803b3f3400d8043008a00742a28836803b007c00d8fcd004220a47e2883d28ee0bc401f8349100a133c41783350b5a3fac3db8773209a20e476f847923ca20ca00dc03f0042007c02285c30036425442885ad0c2a00741a68809099e4f8c424884d1f76212a00ec01b0042011484a8851003e00d43ec401b803e010401f8fc5008a42541a3833528ee0bc405787ed0036206c9d888772831006e3f685c3004201d4039801d003601dc03c836b27c6060c45684fb116622840b784e11b6102bea3b82f1003e0cd47ab40419f8a011484a8347118e1fcca3b82f128ce007a01fc2a91f9a210c010885f068e007c03a807300ee01e41488fa50ffe00d6a3b82f128cd008602080430a85007e02080430a8615cc42d85731f9a20fc7ef888128ee0cc41a382f106f615cc7e288db003e3f3441f8881068e0a444648613112216bc27a88bd28ee0bc47ef833104761cd439987310ee61c943c9904d062e227446985f90c7e19042b284e121b6229200fc57300ea007400d8043008a0a44464801f1fbe00842f0833d1c161fe442d88b1030605bc6cc8d8f0a66368a010c57305223f1436988c9008601140108fd91b7e37442998dd88043007c01f80450086177c9da8424803f15cc15488e51f8a1b4c01f804527d2227400d80731f9a038441f801f1a5603049f68820803f15cc15488e505223f1403c8077003e)) (q (ReplayFast.packedGroup 6 0x37546f983771bc52bc66628cd722aa3342577ceeb271d237e6a3818d19c9132e26588df27ba34fa564cac906660ce44dd4ac993560cdc4e74085810a463a561cce90316367a55ecd6f1bf6065c6cf489da436227255acce50316366a552c2530b552a862d18266953704540c14a999a924dfc6744a9786ca0732548cdf71a9a06346764a898cda4e3a1e0c3df078129d612a85aa94d708f483f4645812a0262321c6430be21912532cdd706ea37f2530c35f05d520ce41980329493194c9634a4581fe1e3a4a7c039007a00dc66748db809a012c6b040ef948a03cc0778ce48eb3494c2889234823f047c3ac47798096253a201c45708060efa02ec05d11b634440cd8d5e86131de4079830883f307e436a9156929f01340248d0c8e631cc46ff40c78446031a48bc94f122d21f6028887c948f01540434a4599ba03c46e94a339a2603a466e4a2b945603c40768cc4945733940748d1c929b369469281951ae515262a48a2a9133014407a80868ef344cc8978d28845b08b411982ce881b3c5c20647518b4a109a2e6cfeb0c2a44ea2b1c0d5021113a62e6856285330924811829885fb0bf415243d983de1d7a184c0eb1a390ba607580ef198908a60868132844f0e141dd838b0949031e1ec894c811704441144007800e300a034c15709f5001e9258cbf0cd619b4355859b1466089c17485eb0b0a15dc32a8639193a182c2d28ca7188631441ea80f3043e053c045815302b2001c5e98bb9094600e4767806908aa2e8c3a484ab09d1022e6218c51043e03cc33685a50b3619bc1848087250e03dc5c0845b173a00dc04583c100921ad45d186d5085a4a64063819304da09cc1b78c6a85d319b430185a50b3619ac08186ab0bc219840af87510ede3fa4029805100ae116c5d18c2b194e32ec5e985490956228a113ccbf02c20ba41138f8f14610ba6336866b09ee1aaa113ccbf1466180c8bd8657044e22643bc8a30844f32fc32b8c510ca632ec11181931466180c5228b55034e06a45f38b9d18d60234174822718860dd438a4a45997e195c301922d146128f630182ea9467075409f8cbf0c06182c26a9205146319b42cd866b0d56194c2f54a2da40a17aa50bc66d0a2d282e34b86aa940b168421246df885a4bac36f841c93f3339c0c58d9c92bf33ac6d0818b1be925764ae8e370432388a4aec21b043e387a4a7c2170446370a48bcdc9042a379a13fd17d04fd239e08a941c8abf0f742af48e5a4b20bda471d0bb0861238668b8d95032a359a46fc1890316333246dc05d0332065c685401184e20042469c91d11de05c449c41ed9b4207b469048d1835a4442464c14922a91a6e34d81b10d39231e695842d1c8516062c08cf6918b24dc7dc893891830e6401948bd8b6e477245cc3ff084922ce23d904b273522c60b88f611d96426c74b445387ea114a29fc6a70a7d212629691ca8c4f189c42448af82be041414848ad8cfa3692452c115220d228635291d883430f540d0489d8b42166422c43ad885a4ba436f83ac9137012c8c580c500021ad244ac0f7035e49cc227935e8a7b0a249a743e7850249b2141c1e1050601541f3853d285a0ffc952421386723b143d8821291231864845488f9f320dea445cac5137922160e281c901b6144a440c8791b7921f607c808690f321e447c9425136521e643c920b124d21e60b4817112e921de6808db9030e355a326c64d039e072407b808690eb0154115808690e320a43e18f7890db06346a5486999c637ac0c68d44890f18a42434865875222e2430c03d007600dc678485f82de507a1edc16f07b5216e95492ab03050a2e14590170b5520a63928f2302de4ca427f8595105121662c585f309f91b1e1a786c686af0d5c0b8877a90a307546cb484d84760d5418d484b8c1e127c1c88004878714bc1e18c64908f04540be47418c261d0482b435b8f623c22123c5cd048e0d6c10590fd07123ddc04d829e908b08c411b82ce908716c48f18fb8907f035415894308f3f0d1479d431f84160c7a39bd43309411bf631b86351d9d185e2e186a50bcd172e08082570b67025c978458f806e03bc36244e781ee40fa0a0d2c1250a0502207c7d31ea10f6e834805a842719e433b85890be23dba061c05b0d161a3479690f08023084c8c486d90186003c00883da876f06c47c7431f8b96449c1db80db06ce0a7c1248245006604ec9d1431986aa440a0cec22d0595016e875805a80130f74004405b833a0c6402d87c90b65067618f84e700b61f2479d873711aa291c15a8ac71eb61a2c3468b0b0bee185c717858f081e4db487e835b14020cc40b3850306f61dc417886fd033916ce345868d0c42216a273c7c91eb6139c18c805b0f923cec5858fdd1099139e18f84e70632016c3e485b30aee43e451945b389ce016c3e48e2f0d15139e18c805b0f923cec3948f8911aa0c7c523840f21ae280218fc7c921a10c6602d87c921f61eec421405b80b61a0c3e4872906623e3434586211eb6016c00690fb1e760c64468883f16122c8415a90fd081e07549dd43198f921ca41988f8d0d1a16f47ad805b001a43ec18c8aa5143e0e2452b43198f921a2c39483311f1a18847ad805b001a43ec39b837d05420c64273884486331f24423405b8f3e0c7c18c867d00b6189c2e0884880b716cc3cf83190cfa0cc486f87c91e76) (q (ReplayFast.packedGroup 6 0x2543228183094a4be49718a308b3b195c92640a1867a167408a82c70306028404a82648b3b029470a86490cae13e4245859d0a123f0c4c28b4503e601545048a30968b2f447e19213140a07cc504486d95562b04559818114a116761308fc2878321b467540a5a30a029432c8657240a4c5c2f740a5a40a461405281a9034606c40b081931ffe4c5c8bb83c10b3a2d142cd85990c56018c5a4918d00192d262848d5710ee44346c54b458bd629242f6459d968a46ba1e0cbc114922f52052d317240a3ffc07b829d17ca100c05285ef0aee0f042ce40a5a40a3ffc07b829d17ca01ac03e807f22ee05845a48a4916122f543248a310c9a029409d878f00c62f447e1922f03c21d7a1bac375043e1c525a4cb5523f124ae5288ac106aa286a3cdc75f0f3516767268b49173a2a8a2adc59d0bcd116e22b83df125600ac94f88550ab62dc422d4bf78b4a116a5fac3a911652fce5208ac1068e2a325f4cb3102de2a323e5c8ab118620d43e5884e97cf39c46c68e591c96022c6dd4be583563ffc8fc829c956f2adc6fe4aaf89c6137c5574a05800a0e445024be19542183a5efc22f05cd212e306884a90d721fc270886a97930b14135457f8c0a19822bec57f0afa021a38ac08d03321c52201c40317924c7a5eac59d0bd5100e2e2845b263e15dc2014bd38aee27fa5e8c62b0c1d193e327860e979b506c2f54b098b3e17aa1b8c3711bd62c246ee4bc987c2115a5b0ca2f147e3af451a4ae58b5a2b92577c1ef05952b1e30e8b1c9137427c8b046b582922b1a001d18b11361ad436c800322592b1e0a78d64956f36840cb8d709563506c57740c7829e031a556c1471ad92a9e42483be953b184479a44658c32119431f4a77a3ce485c2f540c38a6e030a538c46f08e24aaa531cd6f1c0612ac70640c38d06030a52dcbc727ed29368ea898094430b4c3b34045808a35ba506cb611bad282623a8473010d254e0dd81b523690f6e5048a21066e241a1b9c23f00650dc61ed837306e2372a1edcddf06ee373a061c0c31c2a145c12083d9865a06ec83e439b8a263a3212bd37d03764dea061cdf301860f645e48e190d562a0452c8a9d14ee38545ff851304ae298c7dc8f2d141a016a12bd45b1dce2bb41cc839b04ae090c52d82d087b32f240618df307b24e2c55b43d987b2293455843d98efa11eca0583d912864d0c4e783db283e0d542da85bb14422b1c18f8aa687b311ec310833306964fd402d89631e5a3ee44a98aed28b602d41cc839b14b612841ec82d094b704a40958033171641e2526c33312e1030e5e48df3179a293470c86ab018629b4541862123aa29ec30a85ad216e28361b883051bc5030e5e68a4d1c321aac3be8a5b23aa29c484287b11d26030c7bc834f155a3f745064a5b9f2647c430a8a57a3aa24a2526ca5b149e29348f8861514a63af48ea8a56979b2f3419a8df2979b37cc19b8945066e24e470c8bcd0d552f3e2bb93be979b0cdc49b833723e218548ea893c97932f246f94bcba3a226025e4d41714a250a455f4bc7866a0ccc4c34bc386722f0a5e2caab15662b0475e8abe97870cd44934bc18b3a17b25dcc5e91fe621d25cac5c508d62e547fa410988ea04225dbc509092e4fa25d8c27309323852142c285206217b20c3cdbd1a0a061c6ad48c1816a23025d6d1730bd92d8e2cd85a7244217a2139cd4b19d6061c6d0426f96c609bc1398cc696c72d8c6644ba38b822e8a5d5c5431bc52e8e5cb8e9a813b03ec04e4ba18b8617b25cfcd9f1c06347c70086df1c112e7673983751cb52e6e1f683e90bd52e661f49310972f0fb41f485ee878f00141e983c7191d2e5698584589727014402b8456971b0d446fe4b8b85720aec0434b899f2251224cfc34b069e267a42cc67910b219da5c2c1cd0642071a068c5c701a2432201ac73f0696030ca1c87c309fa1adc01a4b838aee17aa5c0cff50ca6500a5bfc34728912de68d185ec86b33fac2d683590f712dde02981c696eb3c947938676905320a41a58b738f86030a13ed01504f92dc62d2938e96df34c413782731a4d2da63788790875b0f241d645818b023542530c5a50849004e3c880130de508a68b586e10dda08a2404c16302ae2982402c1ad1011091612288048b9b16b42e643c38a5a0f0a051c0a303052a4e19a8a92913b22745b44229828a08a2530c63114c118ce296863296db1714a28401f87d2007a534c5c714d1077e10b81de83d3086c0f441e584c20792049c4d902fd0206049808106a60d3452d4b6b8692518a585c0f719850a960278b0a819309cc07580c91f7e0a9203ac0751bb52da62d0859908b52d8e1388cf296c337941bb8df494cb29946f24b5da2a6494c95883fd27a124ae297852d0b42166449542e383960ac617181c6855f0ac4157808696b7014c0e387ce95f7352457d8df287570eac674440f881e136254dc09515352d6613082ce946703b40798d2a85d30ba45194b579b7635640c38d0296a71e5c1064b4f84b216aa213c427168b125c2124b27830e062467d4b25847e0992008c0eb002113d627a8dba850b0a1477e4ac3958637ca591cda51ae6065c6ff4b2180e201b427d4b1f9b22344c0ca8d628023051c0084b0d83c6451a585c04b1b0d2c261ba8dcc91830ffc460883295fb022c71d411f8c1a047a57dc1891b3d2be683c803295e7) (ReplayFast.packedGroup 6 0x1ac45f2857b0472184424b8a3b0b6a189c26993388c4f16c42d68a271d5628e224bc611066e15741aa84968af70cdc03a91b5245e433c9df830509a6014c09b857b23662f4c2f08b0d03c2099405b862703011ac603a8bcf047215a41aa8b608ad308e4308833716c2157424bc23b0b6216b4207c83906572b847558b28814308e4308883916610216426816f165d01d60428969014201d44ba82390c3a13747b4851112b60cac5fa89828657028403a832b20be202427d432b80ea4604042807512d2028411c84dd130e18441b58f69065614444ad897508f624ec2b490431296103c5638982881f16dc1d486b10f82473c4c0432f8c62055e3f6840e810b02148c08074814b18c49c7408580ea1e1c042836504820cba042c07506d601d426780a100ea170c7b48631010a3e7415981bf1736292427d4085814a028403a8787158e18c47b48b490b8619b414e8b21010a125c0ab8b8109f62e6c12f825317e24dcc03191a115f5125e0e29269092d2e060df813b0f1e018c8c68058958f18c482f84fb02ae29260b182ea8f0f1e1c9d580748f0f01d41b5832b80ea02842e1802b005a0a7404293e5099e18c40dc928b25663e741958497841a0bba195d12725fe1d341754075814208e403a898912d2125c3c3897512762b1c19f868306562922563c98908f6249c1a590fb0f863c8c157c3430d0643bc1574787892e01d44b48989014208e40b3893b12ea1e1c4938a5b867e42449b58a49855e225e2de89108f0f0d2c87d87c31e461e1a2b4d37d14b5125e03a80a10472261c4b4898905c73af44ba407581420a74052807505c6125c33586810d06199424c85690996144c05c85c5024e025a24bc2e300ea02840528ac685c70294050807505c60d0c12f889685c701d405080a5092e0b8c5c085c5173613ec0ae8b9d1fad0b8e24b866b053a049c12c82e30a0e3b9c52442e3a5624dcc2e2851305c6463470a4497810a225c3558b9709f6057424b8e1915cb107c2844ac78d5637e49be8b48912f1aac7eb84991c3114a6294867a892f1aac7eb8e190bda098424b85451745116e30887d121fd115e30c8ac680eb115c03a8f6288af01d4050829d014a225c34086830cca12648b0879f08b617942f08ae5037606dc22b4ae5912e028403a868308b60a7433291610932029443482b309a5116e0508897014a01d43418499053a19948b0879f0b8a2e6c27d81630599115e015845708b618d442a4075868601d2269c4d317e501d60508239014a225c3558321178a01d412f8ae5176e386203acb97209e01d25c0c5131761225e05080a5112e2d563558e189493144c70a4897912e02945248b491bf129260508509112e029424b8085212a29249f48ae58a263872524c25f263224ae5d185ec912f0284355479f8a260f02313cae50ab915a624c867d112e132a282cbe9163a2d2c59890ff08f6475a256c23b068e1412050ce8901410abe2838975105e252a050c2af16aa02842b48926814313dc27c82af0fd62e2c4c489690c42028426e851312ea24ac2e2847b12963ee43b58f2d0eb61f2425683190746244429280db21921e7c4c142af8c4e29245aa80a1001a13dc27c8ac1163a141c2898b3115d211ec7cb87711f1615a44618a8d17d20ccc9ce82af14811f2e3248e188c4f189c5aa85688c4f292405085130d5217143138be50d523fbc2b58331001a13e42838b8105661f2c5c54b819d6a3fbc2e285ed0bd22ee45cc91b328621f2a524c0a10a2602944958a4912564782524c0a516aa02842898a4909f2194c27b85c517022b0c5498b8b0bd611c48a4944d010d2e060528b550142144c52486490cae2e045ff8bfd00c52e065ac805894931424495c4f909ee29245c044d39256134c9f94c058b8e0acc2f64be58c42187c58b485f95662aac42f8a50973b016433e84ca972729bc52f8fb914f106065078a35030228ba157c367055d2d163e186bd0d6e2d12157c0db055d2dde94591b496e30cdc55f468d8696483c3464b5581424a2c0dd91b49693502455f833714a10abe2e982af21912d167f58b2890e70cc434140a1a61e0294050887309f213dc5a4487382ce21cc4b4897513121fac49d80a109f213dc1578a65122121ce43980a1014a15ac006825f09322d141394b4985722e2c43e8b76968b21cc006848b014202943158c010d5219ac26c938f0bae1c02532c34f0dad225e335850709164ac40938896949b097c07f866522c121ce05080a509f213dc4398a4d14ca3862549cb19247129965248508949b13dc27c85e517262e2a524cb19171521ce27b84f901420acc5c588bf10e6227c46188ab067218849d38f6e946312641e0459d83de0b3a1e0c3c11be912968818ea510990286052859d094a029427c84dd0cae29240508989127625a44c3897514ca188423d83450d161f14789875b129612b4a0183a312b614941d489828143192427c8a49014a02844c28e1509161264139841f146217ac2cc860e930b142470a489783964ad40e341799fd62602050c0a50b3a029470e86490cae02844c387eb127626240b380a5112e249c337817914ca0c8403182cc912f2a4c52640a1814a02842cec6a91c39028605084a5814a3872050c6490cae0294050859d094a19bc1668063112e05e2252c02b094a04540c18023012a1c82252ca99017a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc41440479e6a011c3d1858b289d12262b283a327a60ad222bc3f911c510de23d842f9d8a47a2207cec51ec9036e06d83f786ce3e721e1c031077d0d8619c90fe86b3403c8fa432f94aa47d2157c5bb06660fe40b782ae863f17149b992b117ed0c560e681cb02764e520cfc1a3033e47e215fc635057d084e310847b04250afe274831e855f50e4a34868c82db1cfc1a5803f0f5a3c040b6429f95ce09e678590fe848b1864881410f86664e9206bc62b219e018c87640a19d960d1c2c98792810b149c1ac400b8016133c005810f00ea256c4b4800b124e02144c1918106d63f9c11c89870c2224ec5e389752086252c05085ad287d02861fc847b0c224a0c3db87b11ec20c5428140858016460403a800b130e0dac03a800b127625a47f3823912ea40dc4a59453130216b44108f0880eb01d48c0800a80eb028403a8b43010a002c1b28b1b165e11ec2e184cf0c623a3c58180d707f2059c0da850309120bba042cb4900ea02845a1800b15162cbc0b78b1b0c4622fc2e1836b099e3f9c581808509a608e41fc83a90b6e1db43a7878b086e153ca3780bb03ee2cf4122829e80eb002c318807482af4fa47678b6c80eb002c03a810f86ca4dea06bcfad02ad01d60058b49057e1844267827900ea29bc1958b1280eb043c0058b4901420afc30884cf04f20dac2e18e8f0cda01d41b0832b01ae0abc17882eb037e3e7206bc5090636035a195ca7d085d043e0058b4901420afc30884cf04f20dac336832b0c3a0d8408782f105d6471409681f7065e2cac57b8a35075216dc1a3875d078611e4307436194f2299c23d8a7d1f0d043e308810f055e0cbe0b7840f09a2189a157cb2b15ee0ea488f85670aca0d82087d3fd0f623d840878497055e2cac2948ae0865729bc5898a2f02de134213ccab3207209e215fce890471028600580a10c5a14b433684cf0c1e120c15f934116920212050c00b0c5a14b405084d9057f3d4c1b285c90c5a0cba13ccaab27362a8a050c00b1d1208e45a480a082db16449cb40a18c5a14b42e1866d0326133c30784790c22028424193410cee18443dc87b70f621ef43ad8f611d961aec21784971626229c4548ab315ee0d1c5bf861d273a223c2c982bd057e05b433d82790b5a0caa13cc5bf0476198c2cb83f70d5e1bbc09784b125f609e2217c16f081e162c28040a194de29e4050842e865f0cbc22b875e891312243b64457a32208240da82ee885f3eec533440f8cea1ec47b0816f0a0213fc2ca85ff0e4509e633a87b11d961edc3ad87b90e2608ec41c82790b2651245898af70b2e17e421784b086c340ec59442af95ee06de0b7921e810b2c6c5458b2f147e2afc581816f08f60fe4256400b810a26244b4800b14b602144b489890016249c4ba862112760d2c34587c31e4611ec157400b810a25d40db896913120d8419e840f0016225a207d37d02ce507a0dbc085124e261c4b4898912ea24ec5e3834b28723c0c7dc87c312961adc0bcceab02f103461aa84a4810b0214068833f0cca06da068c0d11696033458e808526fa1e940b38b3f16622b042d68615067219d43d88f611e924e6c1f88b050b8a3baa0dbc08526de0344461808500ea14249be937b067a068c06140d1810a115c8e48457010a01d4207937b04ae1e949be834502ce06dc3458ffb0f863c8c35b80d109a60ce45a244d396362cbc3c48b0288af02149b7808506c301d4284937b26fa0cf41a2836102ce068c061889f11561b5c41a440f8c322f945e78238821f11ec9cd8f9715a1002e406810f06c23d9c8d8800b07fd0fce9b382ee83030d0419440d19576421455f4085810a49240688a8d14a229bc3108b931e5a1f24a068a0f109e3de481482b5063e299a068c08500ea060458e8be9166211ec560924906662cc4066866b15d24dd43b88f8b273a290406880d6830302140c0833110e60ccc332885f01a216f450d4181810a49240428449010a103c11c80d108ae19ac269818110da16f411d940d0e561f1c3e288ab15c2049c1a18207165250f42d783f107e61d0457b85671e862cac121823f0a0b1d7c4244207a12a127486040d786ce4e6414b8f9d0016081c06b80db0ebe0e1c24f40d18b8e0d9c1598f9d26c6034406d867d0bda50849064497946a28bc514816f0f11103e04280750d52433a18dc605109502165a4831b010a2a345458367221e103c15a431b810a2d245078a8d14de18845458a5106365032207cf7906371af453c40a18b6216b452f9453150902160508b1b010a0d9c5a5831b221e2afc355834b18de31c47ce8a6905663aac9cc81f525624ed218dc367117e01d486793bf1fe215ea042cb4b1692021209bc5c10c6a15e42f583dd25fd021651f83550c42440c3e187250109028609b8345081e0d9c520823b01420cdc24b87b11d962fa418d44979fd62cfc8e890f515d104de2078337092e103c4618075158246d486793bf026e17848d98be9166213440688a40892f141411c440f8ad2125c1b38be5068a0cdc2078a3514761af47bc4569892e01d41a283670ad23fa42bb8a20892f125c358823908ae1e1c2c685890b6216b45e2872b06551e1e11c8457221e18443c385b5226e2f123c3cb1723e22caa358c49700ea46d486793bf00a604dc2bdd1b30bc20342207c3370aba453411d85b10b5a17d42074497866e) (ReplayFast.packedGroup 6 0x301c0b286aa898b181490884c384560bb225fcbef028e2efa1bcc3790bd912f63f98512892318dc30784c505d51176a20855525922c22225c16b02d2293a223d1a522fa117220dc9cd138613844e3441788961714221930b0bd91056144851687cf189c31686370b8e0fca1e2c1bb212d0ee661f821f189d0aae2eb85aa854b12cc27d42598b8a144a0f1c1e3006507962cf85a711cd045e26690c280d3087c1558fb505ed011625e806880870d0c0218a0b0d56170c3368691008a07540d581170b560794128d40705d507960f282c721a609920f2c1e504b620820f2d3a12769045e252823f04860ee2022c34300861aac33685c3008a045c12c8250822f01141a180430d56170c19e8691151219b450581e50b5614241fe8401022e4d6430784930ebe07bc9a4859d164a0f9c16c93de83cb01141a180430d56170c19e8691151219b4505823f0486142408b93590771045e30790c309224fa428a40458686010c35585c3067a1a44544866d1416106c12f826104b216cc5a780970bd6111c1618063022e183c1c684150a224d6420b8407025602dc0f2919310ea0f1425f81bf1baa25745d580450dae0a947c180f31c1112fe6fd8dd512ba2eac68f87151b3d111e1a180430d56170c348841b04b219b45a7825f0b6617ac04b833d1512282c223851126b2105c5ac860f071a101c05b84bf038a1db43a684e8897f46ac16c81e4888f0d0c02186ab0b860cf43488a890836097c6ea866d04b216cc7048b4f141646a45ac80e30c1e017422390a326ee12a42618b9e888f0e348d480f3012e4dcc20392a70856111c25f8d4914c6380c68f80131add106e1a180430d56170c19e8691151219b4505805905860b1c0318de3083609942d585e10bca0acc427850f0a224d649368e17025612545158223171621841f78e911c12383468f8547029e18ec02490030ae1213e20a805888370d0c02186ab0cda1a442e1833d1512016430782c3141608fc121841526b21d7a20ac53d05d509468d085088087010c12f825904a219b451f8a0e84a3010c12884150686010c12f841b18120a2220dc509016a213c289441580863864128c0fd0213501c0ed815916b1010e021825b149228a408484110086094412d8a2902120cf41a18fd70a1219b42e182bb122a179c20a82ce8087042445f8a290212010c208c4932399010e51481090cda0cf41a185c317421424208841b14ea010c7eb4a499c163ea40ac82ce909704544254a298212386445fd3ed03a9212e33685c32839153e2a785088ebb12cc80040438086060c89e92f909764ab40b182ce8a530dbc17094308213042412d8529117e434c1a1810904b614a445f875d1812212c5144915922a104428448bf9fae20867d482ce8ebb3864705815916ad14a6084825106863df4524850918123b9c51444158b56507420a8025227a0fb41cb4109868604244108a51035606bc0d88f9d0a522d5c28488bf0eba17042f648bfa4020414661889385ce167445f4529858e224c2944a5182120d0c70c8fd7058e09942d385091fea28a6144851290430d0c0ea8a291c3104261a18f7d148206e4524850902123fd428988210b360a22410c481067a17b420d8a51094644f4163882094a317b423984bb09e24e3c5b1885a94933df470c4a41867a05fa51fc5c3175928ee30c8f3094734da46e645f98bf2377251ac147029e35b2034cb9b00d128be6c98d15032a3592514c5191fea1422513cb6517e206345d243f387e60baa014c0290046009c12187f2944305bc4e24a1ba2921a32507c5c326e6040490e49f98d561e4a20bcb4f012e105a46fc16f1371230e3af91208f2737e43c98d4e916f107c45b48bfa38e0832455c5ed0bde17042c348a98d6a2ab46f0455596121554a2048a79182142242fc85f1371227e0819304912f27e46f84873a7d20ff47678b949097212c28447c18f8237e2436c5c30b8a146239fc63705d913d627a873e88db11b49c2849d27cd217e0b789f089d302f4274484f9d6a3fd405c484d81fe285c9b990a31549212e9f4849d15d920d624092890ffe1352414c61922361902410c043030520366a0818d19b5202697c93948d971ed43658f468fdb49fca1847c1a85636923decf0f0d610dd67298e3d1b5e34bc1ba8e5e8f5b4c643c44793831236923c4cdf919de06346a74787893a045405184248dbf1b7c722477196de38fc71582751a551d767e3875c8dbf390c6958e410dbe369a3b6c29724691d762f78b792596099239fcd8d1c66396472580111a6d1cae15992348e4719ac07f812726e51b5e01e803b1c4d1b2e0f193c88d6315644ff468d8cd61a3220bc417070d1abe12082668d1b17642d9c1010b6519ee7288da9031633e2331c57d207518b629685c10c4d17e63168cde89a337146b385f909a118b60c58d928c4f18dc54a938e88472f5421241e588524afc0f283ff084512fe1ea83c91cf1000e0248002896b12fc25a45f98022345a243c13f090d134e46f84d28b2f2ad42694569824e15a22cac23f0f69164e68b8deb04ea37122c8c49909a915ee8d8802c8ad30904a0d90a70b55073e0a981ce8a9f1274212425384a64682294c70302b2382c2f641b38b4200140d98391214913a69bb84a689a7382433e8dee89a31b2c6ee44b18b8e5012256c6ab1fe912960358af4892f)) (q (ReplayFast.packedGroup 6 0x14bc5878517148600cc05991b2814b20143504097829e2fba03dc2ad1865010e5f88bd903122e9201bcbf116ca062c5ec402d803a000401b804300f600b40e08f4e80f706d410290508087007401b85c30cda0004029923d0086473404b875f20f24d2416c81c4805b19b40164043814a132a01bc001003a05540e081b51e9e054401b800102aa010c09f8001003a05540da807b02ca124c8b281c480f72bec07f85db0d0227e2021c00100f6045c021407b8002055409f800103c600dc0aa81bf036a070400e816509264594307884906e20b9414b81e50d0201ec28985c526e617ac03f807d040e161a0f2c6ab06ea1dc41ed41e38002055401b813f003a00040aa8053059a459409d85130906171404b8af8806f054401b800102aa04fc00e800102aa06d456184cb0926044c02991650596144c034c1ef049e1fca01bc00102aa06d400e81c1037e04fc1748a391586132c24c8897092601d48b2860f06e217e4172886b029e087c0348aaf04de00dc41e402d8a7a038c1664001800200b40f2822d26fa078a116c001005a07942e1866d0a22094407f872b04590946000802d003a416c0f282510cda094c028875920f24e6420c83ff02522bea129c02d000207949ef93ec84a34ac4284822da7be38620f1c001005a170c33681e3051221320f1c02d0cda00048d4822d0612079400e905b0b8647343188289090a120c28a842b15262e8434b805d05de2b241288ee7012e078a128d3730a120a746be8d2d1b562324733422d805a19b42e1800102024dcc23582890a29079600e81e520a21a5c9bd42058cda1a4434b92f903f107962e1866d15362024168869104ba172c2f6402d82a200b20e2c25d059500b6144802d0002079412c80fe805b0a240168043803a19942568512805b0a24016815500024ac40e280432472007428985c5012e41e4461404383ca00041028493003a212416580430a2617149b985eb00fe01f410bc1f50b0d010e02184410a25081600e82cc83cb00b4000828902cb007457d81650186126c14e85130b8a516c9b941659526144a07fc0ff04a64dca0aac41502a319ac3558c0880f71764021c101083e4dca016c02d04ae000401688a5003a0b4412e82cd0cde025477080432632145c436875d21c60542016c001003a2a6c168825d000205fc0aa8a9b00564e5408e802d263201ec335859b276d01ee0dd8095003a059433280b9218201fc03d889b07ce08120b2c5090d563fd43eb84b30a25055600e81548087128439b816305490006021801d09960004052c4111585000600e80430f821aac56180010bca165c2f084cb0932225c3358ac3099604ac24e84930512515428b85130856059405281c5046621f422783ee82cb0f5456184cb01460b840e186b5122e236c5158af1006e306c6f6840b031636620a8d2cb0bd5000600e80431586132c20880430002054400e8bc90995054600e87c10d5619ac052c2eb0c0e47cc16582e71092145c0f08225110a0832000c01d0086029400e80431586132c3e086ab0cd60004051c49322410006021801d0f821aac33584150512070c0c98043003a17e456187c10d56132c24c8a35112e144c03a842b05d217e43358a391586132c24e84930c1e0b840518aaf0001029634b87c081470ddc2684043808605449bd866d0b860292021c151042e0594021937b003a04540c18023014608b4128854f0cd607948ec4251857204ac504422d8a121a0433581e58bb65072021c01d02a2085c0b2937b022a44142bd81e503063e6c011818d02b60c0402185090cd60a2425e418d85d60b2c173863527fd05960a8801d045a06e412887890d56179426985e115220f5c33585db0af60f9c3cf937b08560b441668a9102ce4e3c16d863510d20acc0fa942d07e205940c682f706660ad450a856714210bde5118a1f143228742da88e2831b203413a8d09031a33120b2c7790b26350c6b3814502c9094600e8151045a06e412b90a704ce09ac0f982430056169c0c182cd1562169c2bd830307ce1e7c538845c845b00740fc817f0a2e047488a4217803a055454c821704ae212a10bc01d153204540a881f982fe457c753415182a204540dd873d10da15ca0aac68316a905460dd801d02fe21b49a28ff7059a0b440aa815082cb371468b8ce1042e07e20aac1bb0e7a50b43bf912082a306ec0bf8325003a099a000c21f05ee1c6c36a871f0ef220f4933858f0002346c0628cca808704540c187870046282200ec01d27ae007499b80430c0a0944021801d1efa0544302933705860baa0a8c6050c1a18240ea84a5035e1e7200ec01d024e010a00ec16504be010c0b2825b003a2ff40aa815100a616845c5854f08e614220aacbfd00a6175c11682cf0a1205545044165803a010c022853702ca0de405ac21d016a14221bcc01d0086011429141658086133400e81b5148101162cc8044803b010c093801d058605940218379017a15c4313c25f0baf00141c885a1084a14222b8c0430c0a17945c383c504be3f921bcc01d05860b0402180050722166429683790bd646542914379808600741bc82c30582168c13280bd083e2c3a1bcc59906f217a200ec1650086181400e86a514160baa274c07100de10ca266c5a304ca0b1c7f2401d808618142968531003a010c2cc85e90bda2b2c8a741658086) (ReplayFast.packedGroup 6 0x3bf400280f904f9019616f943106dd017e30c9080809337f46d081991a41011600292b4807b0d3c1aa891c806f0cd40b64035816e11b200fc3350069006e303811a802b01445ad40058036005498b8004802b005400d80490009005600d8005002a3ffa002c00517f9006e29b8005803600140358cc32425006e0938005003e006c274805700aa014c302860d0a5a136c5908ca51496228a00fc03d000a008c00f8467006d00f6002801b0a5614b43fe87f50fde1fc401e8611210a186c2b384dd0fa100de002806d00d601bc038801b0b46007401b80ff10b500f6521801b09d2015c029852b0a5a1f9c3fa87ef0fe2159c032401f803e006c002860514163eb200fc01b000a13a40c74005807a0014869801e807b001400f8703008a1b72002c01f0982049c00285a304ce166457285eb003e001404482cc800b049c00f8005003618142cc803d008a01ec93a80a503a90116022801e807b166457280450bd5007e0028c00802b006c1d84005802a001408186c31f5251f2002c0b3024e02ac02f80150b420014165825d0a9d001600f818f015600f402f801500360b140ad823314161aac05a8113000a508c43e8a44816b168c302852d0a621ebc1774005800a0e44302852d0a5e12640898141169a0fba055c0ab016714ec00a4097820e025a055c127002a017c168825d0bad017e00a801b003a007c05582c300be126412d85e5003600141c8852b1956235c4c640ab802a017c12d82cf002a041c291809787d20e5a02fc01f0b32017c33e85e680bf189c00a401f802a006c09a4015824e0054302801f02b2017c08290250d86330c04b405f80be1b7204bc1b105d5022600d852b0a5a330c03f92a080bf007c022c01b00bd00f690385d6803f00f400a8045007a301c00d8a0b002a181400f8aa0808b168c1628262807b301c00a801b14160b0c16386050b46099400fc0b505d5005609380150a4616645cd801f262e17aa00fc01b108a10ca00ac015059a148c00a80970b32058c5cd801f045e236200fc5a304c5005629180970c0a02cc00a928b078a0baa00ac523012e02cc90d83c700360074002803d0c0a16643068609059e17ac0228261002a12fc913811f0f3a02245cc801f08121afc36680ab16c902ce00d807b0b32168c0b182c114161aac5cd85eb09f64b0445b8264812f006c29183ed086608ac296852b008a4a848a7405fa4964804219404395922404476833511dd007e107810b1889006e00f84a50035007e021801b240a007c021801b0b4645dc13340438a6e007c2b5801b0366142200fc01b00864c5c00f4043803e010c00d80498b3228b2021c01f0036166432982350bd9007e00d8605003e010c7d486608087007c30280430bc2197a021c01b1f52007e00d85a30a461c1c163826480370c14909801f060a006c02184f7059a0b2c0ae878c80673de449f401f8036010c26e8033180e017c34184ef003e1184024405f803615ac0218c07000a0e4424c926f003e118402f407b8b3217a200dcbfd00861264603804300361184277867d00bf1374019804980921a9c066404d8f663faa024c52b009214b47bc898b130625b44ca851d0c42185483740498f861f2435b86b90a3a4fea00dc01b119e007e2cc85eb0086194c603401b80861964296852f009213bc42a83c707d20b040b1801b1f7a195c01986050a56013400f80530fe21fbc00a8aa9084211445dd404d8086195c32c804d05820fea026c59904be17a2024c0430cb2195c0c740438092010c182857f022e0ada021c3050afe181432f85e1060a0124995804317de087c5f640438166010c18280970afe18e4002803d17de2fb417f82fd0e3e09b436293c7009a2faa024c305095e1814182865f0afe17842918305058e01ec0598043012e18e4002803d0b460994094805f171e0124362871f05f62fba05ec51506ca144a059cbf901e62fb203dc07b055a08646074097812e2fea021c005079e0f4464a40338166010c0199205029e2a82059c043017a1c0c05e814f008600cc0598fff0cae075403580f70252067c3c740bd82ca055405e416580864c5c0194155829e00141c885a102a9053e02191770065010e0198165029e06d451383af008506d605e8c01036a3f941e28b77006506d6296852f006613bc42a814f0a62119c0118027024e229a0a7c033029e059624c8bfc82ab109458780b2829f300401984ef02aa00cc3028599036a289c7f28165078a06e40a741b582aa00cc3028599036a06e40dd889d0a261a7432b8b59059906d601980430166195c5ac4155980200cc277815482cb00141c885a1144e2ff42128b0e82ab02cc35385168167063c01986530166126465a414f913a1a7428940b38066194c32c8599059e2c1c2f640338a4600cc38180050722168430480b3084a1c4418d40b380661c1c29140339802148c302803301660c1432f85370d5214242578a04822f08c416540ff87b23fda059c115220e095c54d4033860a12bc182803317fa181432f80370cfa175a019c6090636049c30283050afe148c01980b305960974094805f098a2b347d040b38b460cb42b2852b17b20b2c0f3825d265602cc0b48a5910a6294a059cac917e100ce01983050afe148c09584c500a6087405891b280670c14302865f0d4e148c094812b060a15fc302865f0a62))) (q (q (ReplayFast.packedGroup 6 0x4440098e4700821bbc2058e45034206bc69586f30db6023451980c508c610ac9758e430d9213049258e411c8e0eec1bf8072881739340c981a51b4e004c25f8e46802739340d281b11c7e06bc69584d10326058426c8013020a021c5238e2b052a1332009c1931c9a06940d784d91b4e13146bc84d11c8a004c02b84b9259e3bbc67b84b71c82102c21380cc896f12e4260849b0db22da46a840139c9a06bc7228a33098a35e40d28d2b0326390c36f84d30792004c25b44d987d20f941ef86de899b09d47a38830897f13146bc811100821bbc371816724961c0c26684be89a7231c0d78e4c89a348046ed44cd988e16042338e4a898f4b543a144c583aa06ac72640a982a602a20d3c1a705b1130693583851a5628cc2159294897f45ac6a844bd887a0e1225bc49b1aa112d60fa8a6888cf119c01488b6896704348b892d8895f04e431b84f109a912b61fe85c505ee3fd219bc337066a1f82250c6a723fe3fbc336902086f73ff417742f585ea0dea24ad2d30f211246029900888e7024c31283b18c52145a13ec48104f90d96287800a85e711ac8ff42af9d963a4c19a9426853f3aac4a54177887605dc287829f16962cc456083350656262214fc50d053e2bdc5818aa30156256a150cbbd04d22f5a14fc6390a1e0a24355829f003a31841998b70853f261c49d8335053d05de286850f0c2210ec5818b2f16962afc1578986819b033456d817715be0a840a18a2482ef05dc1798f1d14b90bce54f894702ee033456d833306ca0d9c917820b15b221c4569417793a6075454f80cd15b6251c0bb8a5d06661da4569417782ee480c28441778d0a056e28b8e14819b251c0ad8adf076205dc0ea8a9f15be274c1a888910f863c8c337861915a6145c0b58a13019a2e34844832507e20bca0bbc15b15be0ec43378619153e251c44484730a120cfc9b58a25281a1f0c791824126fa1d1c0b3817703de2b4c12991f5159d11ce8488a9f0c722b7435583391cd60074746415b928e11cc0ea86391142170c0168f4b2712056a1d8ca9f15aa251c52e849715a50a86136932705410d9618682a1a3b6056e54f8a5d144a0d1c56e833509222b5c0ad8f591fd5056e51282a1153e0ec456d83050c5616b419a8feb0aba1ec456f8ecb0cda1a9c987939d06ca197c3808ba102ce274c1f6815b262246ec4a643b18b5a185419a823b250615743d88adf1d960ec44e98f7f15a5124656e8a5d23aa2b6c3088a9f144a0d1c11d894710722b4a1b2c625261e2b4c2e18fe70d360d940dd8a5d128e12360b78da488e7251c31c8f69003a0fda1d8c4cf159e18c43368ad307f20fbc23c811a81cb41fc1d880e488db18a40d942778b82223413b85e888bb241c047c90f011e246c4888905003e2464335834b00b63cb4144890d1f724924484408f920a150422e890f08da123448583f9011e23ac287890d08f6241c23983ef866a40e427e408f88ba11b434b890f011e24140c983ee891b11742368697121e023c48284cf11d60fbe0bf83ef120e0d24428446d88ba11b4239c6a5123111b648789050a82241c19a86770f6200847b488ea88bb023c482890f27da477a228c47b116110ee3358288883f124c16643f787ee06c40d5841f0882480492584b1087641e40c6815f19864a1c082826704d62f342d3824303ea1414950443b9f5210ea220c4a507ed10ee86982cc88670b2c0f0818c88430564166441f87ee10560d881ab23690fde016856b0a12105495883f7005a107c5ff8afb0c560bfc18290cd091e3e8433081ef17a5107e4a9802c882f176c08f4415805a15ac2848953158510463108f1908f63c121fdc05f12e618744cd43ef82de05c4475437384860dca1f3c6110fa902ce562893101662a0a1edc7f9245d0f5e91787f921990f463fc82ec879f30141e3c22b202e3e721e2c3350ab90ec604f811e875f05ac46f43978f5a1e4a149d03105260a2a1c4c16b02de26ea002c005082d0de60028490814700140514375800a286a014c00500510aae00282aa86e300142d9435b800a21ca034c00500d10d3e0028a0e80030014000402d800a00b218fc00509690c6e002868c862f001418f4309800a1e6a06bc00501ad0bfe0028bd085fb00145ca42f7800a2a92179c0051e85024e002809285df001495b42e9800a3f6a172c00514e90b6e002938e8533001414c428b800a0a2a141c00505050b66002853c85730014a0e42b7800a172a071c00501c50a260028288815f001405742ad800a0c5a152c00528590276002809c852f00148b2427d800a1cea031c00500c509be002937284c7001475b4259800a4c220c2c0050309094e00287f284a3001479b4231800a5152116c005262908ae0029398843b00143234219800a1252102c00524d907960028ee683c700142b041c5800a10ea0e0c00525f106e60029120836b001426341b3800a430a0ccc00509b1063e00291a882db00148634165800a47320adc005096d0556002848c829f00147d54141800a232a09ac0050965049e0028eea823f00142d5411b800a183a08bc0050bf502d619a80b48227167c2f3410b8b8e5112083c16b270e2a0207fc44b144226aa07cc389011d03ce30d82f30ada18fa066c16b243e47d428083f5159d02d6010835a816705ac44540ab82de00da052c82f137d0226002864e80f7) (ReplayFast.packedGroup 6 0x3652260c015004a0cdc011844102f601ac03681d100a2014c006800103da202c40b816f1b3d110600a833700da01ac028805300de01c442d8441001a1a0c00e84c08883141c00a805100d601b4037833700e2216c02984a5038e11040c1801c898b170c08f4441802a01440298441098312940e34337802a014c19b833f0ad61294000835d26c10cde19f8336897f09041a0832c80bb0144029805c897308f415985c7202112de3109400881b0e44206903c889b49c48ad86c0865f06e416541d99632204202ec1c703da205200ac06d00d6076c0ec805d002a15ac3fe405d80ba0cbc3ed835d03b20cde1208ff706590cbe0ec80150ffa0c343408683089a0cdc3f087f51006186402e836708ba50343e18f23002a1ff433584b70fc60a2419787e6896f005428387fc866f00543fe81d900ba01541b793db285d0cbe7dc87e883b300541a187fc8307015402980bf8c560c14176405d817e009401184a503060144029805d26b21f3a05fc06d00d6076c3f081d90f9e4d849ac81670fd20cbc3fa80bf1fce200a05fc0bf0fca16ec8fa8f2d0f921a1c3108a950fcd0cbe19b88030c3202fc19787e4817f015405f850d08ba29943f344578b76115a19bc5c90a1e14443f887eb0fce1f9431184e117e9076602880530326076425b805c802b0cdc0288053094a00541d487ce802b129400a8803066e014402984a1038e4d843f88167068a187c85787e887533fdc0f6433787521f3c25f87e5066e12e225fc015100612843f88f79097e1f0a25cc01500610cde00a8803152a1fa43ed833716e90ea602b805509720ea43f844b9802a200c7bc87c3097212fe58c87e3165a1fa225cc0150326146225bc1931fed128602b80550753170489340158ce201b403581db09420ea400a836b26b10ea63388f690941005633887eb094217243f880150fce188c28881bb0fd21f947f383a90fea138445944a180da01ac0ed87cf1fee014402984a0802b01b403581db004a008c0288053002a1f3c0be84a180ba25340f686a714150056012802303261c3c287818300291136012802300a2014c226817b0f9e017434b81ec889b01b4035805100a601bc038885b27bd0fbe1fc85f50bfe0fba213c6250d46197a205c6250d46196a1f2c4e11f721dac7b0875b0eea4c8489f43c389c244fc3c1851d07460fc4230906c877b159c82682f11861048609083bc876b047c1218594875b08f4159932d22a63e6a17ec6a7261e18943368515214611ac25082fc8703010ca1388ee85e7251449c876912390a5613e8518800b00144a6427f928a24e448e84531265082610491d882ef05dc13f42098cd60824144800a84ff2a5449342098d4a00dc4ba866b13120824332894b07ea09fc43c892721aa3d24144896884ff24ec01b86a912ea0824332894b131208e444887c31e463e5c23d8275822e25a2104c989066219f43b49091124d08060f682d91a9506d686c887902fe07540168da081573e1433a4037806e27f431889eb03aa23e4055802d0472271c01b89fd0b8647b435089fb067243fc3d88ecb006e27f42e188f906d23d2c4d2810f136502ae4e380ab13d6279c01b89fd103214fc4fb930f0d4e19b447c8515036a27ec19c86152086275c25682f306b506d601b88a113f902ae01b89fd015622844fd40ab806e27f44f5930f0952277c1fc88190a7e27dc7f3834511f216b43858117136500de47c803723b627ec4f589c70156084c4d981b513cd00de47c8201136600dc4e381d5066600b41a1817f10f236b201bc201006e26ca100c7a513ee08e430c88f9138e4e0c4d285bd281a1f0c35b820113f6424408b850713ce275c41789ea840316b419c9282836b18a4240819883430754016403793f60c3443c89eb006e271a065c00b11f102360da8f4480c309fc09140139bb6004c0ea403b8aa211348c340138026376a018c42b0a25004e0c984c51af239340d281af0362369c6958e3f022200c4715827500261b64378870d0e4e496c3608e391aa20b147104013832613146bc8e4d035e06946d381b11c7e004c0188e2b0076391c0b08d2b04ea0a54254808d09a249942f180cb01ce28cc67b87ff1c8a390c1f492ad07524b3c7f4883a807734ac13a84a9029212ac89a8e430dea1bcc38486db24ca018451982011c8a151c97a40318062068401d8e46806300c41368013098a35e472681a51b4e04440d78d2b0326082472381490956390c1ee8e4514664b42104c07f1ffd00c672681b11c7e06bc69581a51b4e13440d08e47006208342a3803b07d20f941ef83ac8077058400984a91c9a06c426283b4806306847238161002612a42628d791c9a06946d38111035e34ac0d8804b032600c40ee81e11c4200ec10488551c860e041dad1b509f50e0604683e907ca391472092eb070241021d6ce431c8a39041c083ac834339340d28da7098a35e4088819302924b7400984a9098a35e42558e431c9a06946d381af09a2064c36d83b5249606c40d087350a250ed6695842b087a44c45198e44834300c410483be818b0f8435885590785004e72681a51b4e06bc695808d098a35e408881b11c7e064c0098e4700821bcc36d840b1c8a28cc975929b24ca03147218e2b04da10ac0d083b50f7a102c2f743b587c20ed472787f9220238820d0ce4d034a369c0c984c51af2)) (q (ReplayFast.packedGroup 6 0x23e27084a9010a0cc487f87b70ee6184479a8565011e40ec4aa408f89c212a40428331108625fa042c6710c721aac4a28085286a3d8c07c40858ce218e43558e69230a37e2012c021019608e449d8611069225d4821845112961ec40bc4021810a25c44918937066a00944b985c3011e25bc3538395264a25ac0b68feb0f6200844b3408f810a25c44918937066a00944b9896721fe1ec42038f61066a008424f808e810b00944508972804b00948ed8971124624dc079896880bf021422e402592de036c012924901990096012892301b6259c31c845302da0ecc02f4025804a472406dc96912ce036c4b84025819a0ecc012895681f3145c0ea8e1c81b718643088e9d02ce24dc00f937d124500964b3802512e23c4c7bc843112da16f407c402592ce0fd449b802502da06040b388e30b7a036a012c96712d210241a8805b1e5a03341d989670d0a18e4012816709a2060428b81d51c3a385493a937089a318e449190bd00be05b206dc45d0b6a0afc4b6405f92ae036c02f845c87670ecc4b4405f80be11241a18937281a1f1c3e18f230a0e259c066802507ea081c0b3896b26e250f4491449f899e259c7c389568707503422e40f3803e259a055c5171c3902467f587b11d964e743db87730f721e1430a83470b5a02ac11d85b90ace03cc37b85cd0a7202441c186ac87330e641b94479890a046a203c47902c90e1e1c38407071a127a266c62f23da143c0d044c18a16206a25cc1891be91006186808113521002258c081133e1002256c5d3107d12960af8ed91f1e03dc91d9430894308fc9c04087810e4f42205c18304c5100604089a113a108961128bde87870dbc0c643b5a7260dba1c0cfc70942403218dc4f3286d05062cf80fb02810ba61da845c82db0ba4480816d0f623b2c749808f12060c6c1c088ec876b16f483b431b85d22404047890302da1ec4749831b08ba4234477431b85d22404047890302da1ec47498f79048e23f2174c3430892476433582e927b608f499682b30b8e50bc258831b04de46fc2f5807f05a6155c166849302350ba61a1844905d2081c47d42e988ba0ba4476823b011e476435488ef120623fc30c940d0f8e16f429383430cca23c447b85af0ccd0ba68ec86a911de023c48188ff0c321174a0687c31e4619ac8e488f1051223d47dc88f684a343b416c91b482db23bc0b688f10b62094478488ec84a305b447887a5087223ea0b6d0850815023e04788a12756010a047d3ab11de0944047863105d223c433685d102da100408d934d00dd0ba6336811b08f223dc450890121ea1ec47b08f9684a323b447b803704a2228448086a711fe43fc3db87b10f761d6c7b08ecb0d7205945bf83ef11e60ba41e1848111e90ba647982511142240435388ff21fe1eec35c850b20e223d2128c8a10cda0ed42e781d5094a0ff41288ff505d237e2128c251008512968f583b51142240428588f511ee23c44219035008618543d288fa808f184402343b584fa0ed2205ceab11f50ed628a91ea812f1a94205865d0c2e025c325400180020ed21b9c00106e5025e0008096894300044574069800201a2248c0010d9512360008662861300041844441800215f21ffc0011181030e00080c287cb000450443a980022e2a1cfc001106508d60008234852300041484397800246ca1cac0010a7d094e000825286b700041cf435980024a1a19bc0010e41076600087d283a700043e6418380021ed20bdc0010efd0346000876e810f00043b1407180020ffa037c0010ebd01b6000808680d7000424e81291171017645d81d280af18bc0d940559fce007434f4053845a05f2028c4ad06b5009690f850107ea0332011c3971c3100062528000802b018c166400181a219c400a806d00d60094011805300de01c402e800102fa216c02a8b190a120cdc00a805100a64d845c283451f2621bc42b886280ab0174011802502fa015c02a817b23fa3d1c289417b81a201ac036806f00ba0054038885b004600940be805100a64d845c28f5500ba0d14000816701a221bc1ac8866800301747fb801500a60cdc068867100020054284806b00da01bc02e807110b6015c0288053170a3e4c443400180ae0174068801500da01ac028805300de01c40bd885b00022e147aa88868003005402b8b1900a600041ca851282f73fdc02ec01500a2014c02e8337038d017600a805100a601740c1817b00a20154650805701a20054036806b00de01c44128807103e28ec407405d802a0144029818300ba05ee00081ec80bb015c068806d00d601bc03888251016207c308805d0972201a02ec01506aa08ec41c881680af1104036806b03b62d1c248930f0b92015c028805302f6071c0f6805d006e207440f84e11cf6204c0ec83e5102d05ee036806b004a008c028805300de01c40be8a9710b501d603a803681a30144029817b094a110406883a9104503462208015094a05ec441805100a64d840e38167091a23a41ae84a106ce060c42e88d510822374199861b01a112367b48441802a12940298337830600020bdc025066e008c220817b00d601b40e8805100a6123426086a91299123626086a9002a009419b8023088205ec035806d03a2202c24688168983130400a8025066e008c220817b00d601b40e8805100a600040f6880f1016205c199816f115a) (ReplayFast.packedGroup 6 0x382424d842917fe018c1d580cd018b12ec70a409d888a0a2c0a081c4811700ec02580f702b206b40e8403b807602a4025803b17fe03a416c403b8076019c02582c31bc603b404e803b00ce012c5ff8d6f1bf603146ea808b1bc503c601393cf2599031616182811bc6031412c40ed84360b1c6e0406781da012a01dc04b1586019c0d3803a80cf2df40c58c5a8077019c04e803b050210ca033cb0b158500ee33d80670076062c57e8e5c813b012c04e80ed82b207ea04ec09d00962b0c1638dc10586378c10d80c51ade03a60df8e14818b064c09681110e32072431c801c813b012c56182c31bc60b1c6e0821b1b8e2ffc06282d9157a35bc08887270e32027437a85430e121c140ef85e11c2d03160258e19196e340c0c5812f0586069c6c68159025a382c5f3406780ce334a04ec111028e23943934067831635f2030c38913e5012e02c804b03aa0162025c1af10ed00ee6698cf519b233f40458cf8807337e401c80e718c200ec69780ed01d203ac7328cfb1c7a1774137841305ed00ee630803b031e06bc736403b8072318467d80f11cca39b40d78443013900e60a18d81025e354c0868145024a052473481431b0203142558e63095201847328e6d07aa04bc6a981450072012c63086e70d8a019c72984b3042a087c1118e251c5a38f473781e10ab21ac401d8eed04f6047a033c1431b02012c0978d53007205140a48e6900c239941ea86e70d8a1b8437680c50956398c2548e6d1bf23ea400982211cde065492d40619bf2019c09180611cc60f740a48e69028636040978d53021a051408284770812031425484df070a0eec730837f07261cbc375812480c3048c0a48e69028636040978d53021a051402583cb1cda09d46fc810501e6398403081310812111a098c10508ee0fdc7af4061829239a40a18d8109560f2c0978d53021a05143b0919d00c210242b794211cdd048e0a181491cd236040988e63095610ac0978d53024637e4082810d028a012c13a80f31cc2131c20e4131887a39b2091c0670292048c73440f387c603ca091c4df018903ce107813102be01b2033c1491cd2050c6c08067018a39b42558e6301e637e40978d5325ca139c0bc40f3828639b46fc8d2f1b0205dc06280f300cd03160a18d81025e354c086814525a604ca033c0670286360409782291aa5019e0a48e69028636040978d53021a051402584a91cda12ac73181230dce019c949926704723992033c1431b0204bc6a9810d028a048c3758749029239a42558e631cda12a4630806709d637e488681971ca6505410f821507c238f47168eef018a09ec1554197832606547378221228a38f20cac1431b020f8444a8d2f02ef066c99b8e5e829339b41048df91b5e06940bb8e65025e354c0b08195029245dc5934195828636040978d53021a05140258193032a065c6978e5f24a623441db86d319f62c9c22780131ca603c4731821f119908267be8df8834b09b46fc8245028636040978d53021a05141418d2f03aa064c0d28daf04124992141c1af257909161228df884eb00e496d424582ee399407380ed27aa06bc6974177a62e37e20a4c12f1aa6050c8868d80825f37e40bb82451bf209d46d7828301ce03dc07e8d2f19f60a14734829f085610b473183851cc204bc37786cd251904be13a8daf050637e407b8d2f050a39a40a18d81029204ba14fc14311923602142c4991cd504be0888195025d0a0e7038df884eb37e47be8e6c848b31841444239897a39820a1c1431cd9082658886d882f32c9c6d741778e0639920a1d3d71bf104c6729821b1c4a394c6308215043e088c7168e3d1cde0a0c09482cc81e712a403a40e381c6401a065c48105b21642012c0f3019624ec098845d12ea050c11c8025131222443e187250d6e43849c18926804b04c422e80cb032619b4115802506c64d747ce83cf013e4e240378691033100963368143127603cc4938bc3051200920a1c13108ba05dc0a1898882ef25d449d80cb01e605dc4938bc30ed105de13a813108ba171c09383f101e625d4065893b047a4d5c23d87c31e263c8c35b894b0a0647440b3898122720cb2098c29f055e12040bb89271276032c1a68179131203cc11c8241048a1f1c3a782090d5619bc136819312ea3c4c4a581e512b6146406090bf086a39cc69c83a308c2209c142868f02610abe0bc898901e60a7c11c82e312d10a7e0bc89890b7a032c49d80f312ea4d4c3e18f130d6e252c8e893f882f305dc9d5892682ef05dc13e893b01e60cd406589890ed225d20bbc93b01e605dc4c483c50b5a16c414f898082ef24ec0798335061a032c0c980250c4a1a9c33690cf060a1b3c183837b00c60bb42ce8b52819724ec1a8892702ee00dc06581790a1a256c1b2898912ea03cc5e182af1e561ec44a58feb17950d4601b8a95019505de01b80cb02f205dc11c4179819600dc54a835108ba249c0bc8989019600dc49d834b06ce31ac144435186a208e40658487006d0d460bc8989124e0d540658037041203cc31c86110c3209142408637095e04fc3e284d50ee61374276863d07521594131859b28b905e67b4803681f3142425340f38412261a06dc84922ea075c41b82bf07164cfa047d0930f05021627086110c7212a4042833121fe1edc3ad87731e6a159404790130c6a4bfc1d1913f12fd)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c2f285d90cde0adc357405581d63482004c0f7265e045c02a866f018602f40048493025206e40fc8f4e80130ca405e932f00aa03dc08b80c30cde045407e8493093a0c9c19280a500120a5c0e640bda65e02f435585e50bb219bc16882b7022103f699780bd0cca1aaa07bc1050e06330c16640cf8d4e20b205ec0bd0616033a062d0cf0bbe1d9a05ec055017a16149df40bd8cde11b405e930f07ca15ac02a80c5020a0652062c055072e4efa05ec0c500da11bc05e40c588e202f628980bd1fcd015602a90ed07d2015416681630cde0a2427d40558cde015414488ba814b16a4126824b073d025e094849b073d0156315810c808708cc0ce403d86020c0c0364013802619ac02a815f05e2382c66181d5020a03dc044803d06ba2a5419f8f4f126e059ca0f8938807b19ac0448619008600f4309893d06b60a2449986870f863c8c462403d811200f441440898b7a16d422e80db127d010e01284e10512008201ec345007a11747cd80db161224fc2b28042802718e434286ab00aa057c70589431986039c07e810500260cc402bd41b0bd9004e30887dd0fbe004c012861905e2015c320863f09c613941108f8280af1e8c35b90fe80ab057c30c82f11986382c07e805506620b043638fc908b9015666180fd02be382c02a90cb08b9015666180f7020a03f40af8e0b03aa01441358bc9214e07bc02a82d7034606c4980800700de046a02ac26b03de429c01e826d032618e43428055095218dc09f83f300ae1aac6aa82691b09015e31b86330462090c24840558c3250343e486b9004a41c401040519e3a0752021c5b508c9003602a800d138a022402b89c30e722704021843f03d6272c02885b50149010e02b89c3138a015404486a9139e010c0a24057938a015404484810c52025c35489cf034a2dd435e80571381025e86e808980aa273430c89c50112270c23d80370836103a044c055139a18644e2843b139e184474e811701fd015e7c48f79139501564e8866d001a015c4e786a523a6416c815812f02da075402a90971fae124c06280970112109a062c057139e1a940ea816d001a384c266841a80af19b402b8037138a12a406289bf05fa06bc4e640c5938a40dc4e69035072a18544e4400d806e00344e789c5034e27440b681d5008605145ba86bd138627047bc84ef0902272c016813c8087010c9be937b02ce0d143bd400d938a069c4e8866b018a141c332800d139a05b40ea802d036a36e422b817f064607944e041b5a12203fa062c0c50d5205b40ea802d036a3852029c11500a506d606286a903aa05b401681a713a226fc26e89cd074a2704335867d091612641e08375062e098c14e40c5937e19ac06286810cfe05b40ea848b093206d4233825f0bda21b42e28e8508c627020dace1d1fae11cc01641a7834e1a948e9905b205612640b681d5025e3f5c84b8054834f27144e781b513920e544e681a7138606be0d78565008d069e0da89c9034e273c26e89c509e206f44e08b41137e11d424641bd872a27343088461138a40b423585df137e103475c41b5834e11844e784dd1fda42120d3c9cf0b8606d42b281bd1392185484287b70ee606fc4e18f35034d06fe4e289cf037a272484287b11ec21edc3b985ad036a159426e84ef139a0f9c09685f713963e1c26089c0837b06d42b289cf09ba27141ca8575139a272c023861b1386116c240862f034906d633681b500af015c4e141b5939e170c0d781a7939a1a9c0d341af938a011c81b89bf2076272484285670f6e272c3ad947527a503164e2807f010613b41f483ed09ee03144e18037139a27240d7905f0c2e272c4e78567008d06be27689c3138a00dc27b89cd13a2187423d84dd081d069e27c84f7075217b20d2c199008506860d0816c8337092414c821d0535065e33283a08103020420089bc832b1424061418b8236123c330417982da05fc0f641778cda13120a4c1931806368425c8200828f05c487f8ed30f623d840fe41458c4211ec76287b10cf216242c587568287133c0b6414180fe01f408281031155042608481b4826706e4166413182020a42097c66d069d03fe07f88d2825b184c58040978c4a025a091c685096100063058000822319bc2b4410d891e0662084c27d0015041e337847881eb120425740f38b521552076c339065503a627b84f900d903161ce84411d71022e42f83af02d229fa02ec66d08d900ee30c835504f2440a00bc03b002e063c025c1d517fd005e00b81bf0152385200bc05d0116012c00b408b80ba072401d801701ea0422033d20102b2224a00bc03b002e02a45ff80e9031d005e02e803b00ce063c929801717fe129451e40678076017407a91b500ce00b40e4406783b6330c210405d8076017403381ad03863852033c345031e494c5ae866f0cda09b414680b300c230a407f833918b6098460a821115d61132030c10700c1017601d8be3031e06b46cf403b8076019c6cf404ba36a007201dc04b01162b0c161810d0116031401d80ed00ba012c5ff80f31e2a070c2278294821b022c56180c5003a00ec0e180ed00ba44ac32f40f3837a0b62076c08b00762b0c70a81c3003a1a641d840c58116385202ec08b17fe012c03180ed018a022c025849b17fe018c3e5805c81db022c025803b17fe018c07684a91c2a070c34c851681db) (ReplayFast.packedGroup 6 0xd0c996844923b210ec1fd8025008a059c338866b061a0904088813d27b2002415d85db054a0d14947819507e228ac05e8df506761cb4368807509c2259c844897280eb34cc1878cfe80d3009c21d896f12f6266c25b834506964f644964045804e492421d80451142145c28981810042014c02ac43b004e00841fd8025249219ac224834309424cb4014845d00de081c02a897f12f625244928977063216bc8e1884912f1015623d805512a210bc4aa405588f63e5c3b58f2d0eb61dcc3e4940d13362644270913f025a16bc3a083a3132e15942fe40538cd624cc49c894507ea02243ab4045868610ec013924900a606043408045123a24cc4628f2d0d4a4cb43e482e91289011692486810876009c029818100420114496891f124a18747dc8f2d0d4a4cb43e483831261011601380530d021284341866b265a11741a38045090a120c20f806f066e00a42ed811d05aa37f2022c02700a61a04996845d068e19ac08d8055025201145e48a0c808b176c6fe8045065e01a408e40558cd60b3409982dd0391014e25f802702da492402988a104fd014e013816d004a10ec01080530892187427089b71b42383c07e80b280a705b44bd8f071259009e013843b0116002c084851703aa368425f8878804f009c21d808b0016042428b81d50cd605fc1a090df0d5e0f042ed8052804f009c21d808b0016042428b81d524924ac403a817f1e4204f44528781012a29341a084a302fa4a74083907d05ae015203ac43b0016075403a8e1502920d0433e8880804f10ec045800b0212145c0ea807524920a7405192b122c202e40f6802726c9028e21d808b0016042428b81d5176205fc1a08a312121022e21d84490686028c8c28499034e112492480a3091610ec24c829d230a022c1a1866b2562458401681330395028e051808b249203dc086819725620c54086802c832f04341a18197034f00b41e04197821a00b42249249093a425408680a30686069c4af410d81ee022c9248449068619ac925920107ee065c086870302b204a424e84931c1642540da8be0832f4ac496181cf06b100be01781972279043607b9249068606bca0d826b021a07d40178a77227906be1a18fa9059904361a1924901160fdc900924b014619ac19b802b0906046c166830305ba193207bd24906864cec22480f7090a120c20f806f06e604346618fa90162099a086c4490686492407b82070926028c04591d9021a2e740dd81a6821b492422480f70686124c051808b0c8a0fdc08640f78146022c9248449068619ac103811b035e068c0d480f7224a04cc0dad201249611241a190d30e0e12748538337283617ac8b3838e835f0d0c1fb81a7035e0fdc95882b0835f0d0c4af41a7a3b20d0c335802b034e0ae49ca85db2835069e89e811511360f02051d36f011749241a1933b089210ec33581d5011643649bd937d0a2e06540518127045a06960bd8847026506563358499091604ca045c1d506861124924843b0cd605fc045829d0932132c13781a50b8e1714040836f0329069622480fd89160592045c17f011622840ea843b0a2e3682045c1d5068610ec04580ff1142145c7078df509c20ccc07e8a6c833b02046ff419583aa14646fe4189848608fc20541239f5217ba040c123010102d60b880b482d70cd439286b716fe17d433b41358c622e1c9f6866d02ca0c1486786cf026a123c1e882ce82d313bc9df415f857e20dc289413da1220d04120850724c5036e95084c30b0d023606d884903ae082c046801a826b18ac16a837b0f320112097c62317e904760e38ebb040900fe33b86790be617d42c6803f0639044e7ca83be81e3005c68f40e582c6196496340af9ed21aaa04dc11301360754057409b81364cf4184817e815f02bc04d817d023a04640bf80071c2a3874072867d1d4603c417340e5815e026c42382cd1c2a14240bf8e1d064603949c4927481cb001c0f29048815f026c0be8f2102fe001c0c78e151c3a02bc0978509026a0c8c35581e50b864e2407241359d4e3a8c2cf85a920fe1ba422a86fd038104be003811d0cfa3a9c751859f0b5241fc82a80f108aa01fc0468aa6822705fc003818f05f2425c357410d9bea352c0c48da08147385470e867d0cd61a5405185c50bb6171c2ea904906de043404a817d023a06e402a40a38cd618ac0e091070cd6387470a867d07820b64051862b0ece0bb41478553267a27fa086ce1d26da17142ed85d5209219ac70a83c10146015207ec16b135d03ae0758a7b02d227b2075c16b02de26d206bc41503a902d676993eb0b1a02d204bd0710f660d82035c5d5023d010e05280431f8e19bc828828901d5010e33780d700d619bc086809701fa01ac0ae8043014a19bc14e92c7091e09043ff855b02363a9c17c94411c3a0f6434c851a812f01ac07e80a50cde0cb48cf85a9049a044c0ae92c7063e025a035c06b0cde414414480c280d703f4035866f01464dea035c0a521be03f416581ef04ba01ac28440fda0a24df49bd90df0cde0c9407e812f1c3a42648fe81e50a1104be07e866f021b04d470e40fd864a03ae70e80bd87b2145a052cf630012029405e8e1c818f0b549a782cc817b041476c93330599029608b932f0a2d00260048257265e045c28b800880ab28346f28e0f1c36375c31d887f10f6015406340098012)) (q (ReplayFast.packedGroup 6 0x440ea8eab16663fac3dd86b90072480459b801d01b60a2431b813f01ea001c082883481b72cc48388b1481a7007470e40cf80223862066ce07019a0a7432480cf020a001c03140cf819a381c082829d0ca6040c98f86a70a250336703807f02b213ec24c862b196e018a064c09d0071021602a80851335030e1f6816300d902f60c982d91ff102e6008827d214502c6242848306e6047a057c7d70021002600480ae80c3002403040ad80121df2052c009139d028e0049386813f00243fb409d80121aaa04cc00913d1025600489e2811700244d3408980122662043c0091405020e004897c80fb002449740778012250a03ac009132901be004896280d700243fd4069801227ca02dc009140d0156004899c80a700244dd404f8012280201ec009167100c600489d8803700244c7401180121422007c00903ea000c008800f006200f416686ab0036050476c401b80121aac2e3804f003500f60f780310b8e00442cf800f00060b149a7818d007a0dbc027c0090d56010a01ec1590dfe3e3c13340318012003c00881ef000600c4337824120fa029419681270d5605ec5e08043113e04ca018c009001e00440f781f500061aac018803d059a4d3c1e18a6905664834602804f07d6036a027c603004e14a201ec0090022000c355800f060600f41b78081009e17b48a28dfe809f2d446ff403da65a48340988c048063002400880030d56003c31a803106060b1401e83a90af2157c2f3403d801200c4181863500061aac2f6813716a200f40118eb5020203ec28d932d197e0dbc04082ef1b0a1cc48868d54806318d4166934f076a0baa007c009002207d40f98003067a096c0ea85170d56003c01885e90bda0fac2c38cbf109100c62e3801b86de0672007c33d002207bc0f9800f0b8e17041b7820d0035003e305833d001d00460b281ef03aa00243368483090a0dcc12981770a2a01c44c2400f801207bc0fa82c704aa098412d82e503aa0e340bd848500de094c038809f0a2a142453b8059094e4d940bc4003809e020c001830500220b3412d826104aa07bc8ea862b09f222d40628661019e15dc018800f01de07540a98ff106ce014a018c009060a18ac0188660809f0024001830500220b3412d826104aa07bc8ea862b00aa03148678661019e15dc2c1839701ce003c018c2ff00d6121403892a501f1003e00483050c162d7c7d784a30a123b3c204800f176a2ea45d38baf17660f5410f86fb0eaa00c2007c639001e325c6268c3b1906053410f804f07961d92007c639001e321c6278b7b0772013c1e4814b03fe0bea007c14d07aa00c43aa87530dca1b34092800f000e02b406b8b66806311a4018800680ab000c0f980e900aa194c0f58eb5002600ac1cd4055800607cc07480e7060a0044166825b04c209540f7862b0c721974353805505fe055424184850916253c12992b30a26392472b8d571cea3a2c73e821f02960bec1e9804f1df50156004859b0bd60f94238805a8023000c0f9862b058e04ac008806309ee03a42cd85a703d60ea43298267020217aa008c003058e00d409581ef03e60c1431590cf0cc2033c06185770b0617841cb81d5033e0d64865826717a60f5c2d38010806b002409583050c56107c24c849d0a12046c062866114c202dc1cb4003860a18ac16780550cc2000c0048577230e160c0958113072e00d4284400380120c1431580550cc216142c180cf219e178406282cf02560e5c00185a50b4e099444c80b72882016e28485131961000e182862b00aa1984167812b072e039c09490cf0baa16142c180cf0bc2031403b863905fe0b6c241849306e6099408f8359113202dc058838700de10ac201895d03ba145c0c98dd51a3e000c1548bab019237ea001c8a9000635ec0f48d74800745540018db707aa36d202ac305059e057402a84f70751015618282cf0c56018c2cd849903d6194c2f5931717fd014e315830505da07cc9d787f917a61704292876700a60b3412d85eb00120f7c27c80e907ca11c4284822680a70f7c0f982c702ba0ea43ff85eb031604042d38266808b176c1164011836206b40d4846d020a040c008804520424a8c7ca86510c9213d2022c0d31cfe38c469a8e491cfa3a2c13885488023064c6c58e311d1a34d472486550022395a017c1b1236900ae3cb8134804f02741494013a19e122c17f4009a3b6228401380250056004c1fa843b07f60024925917b249211241a1933b00a63ee47968f61040e1f243ba802f0a3e148427084631282266c4b0940d010e1172009c009004e19ac4bf897b002611241a182cd21a61c1c381849302522f8416481b48013009c0129249087619ac00492b1114200ac022897f12f6259c27084490686476499d8375074a256410380290b8a02e403787230bd601fc03e829d0236161c01780f303a501160138025114200ac1fa843b07f6492400492b100a63ee40228f2d1282266c3e4805b281a0d147ce845c80a725cc010937d26f6059c2024045a1060092015c43b004e0fec0129249019a25444aa8437129100264508045004e492421d802b126e2504004805302fd00ae21d804502ce4924335806908920d0c8ec932d040e00240bf802b00aa144c98980750b3e090c1b98099022a0b440448119049e4fc453b829d09450226335813280eb105c1334009804e) (ReplayFast.packedGroup 6 0xf400d86130a4e00cc037861d09c201ac04f80010cd218f43d187a10f563c8c3a286bb01060fe423d913f1e923dc4a368601074e05cc0ba8311057a0c4c359888f25b900f600b8013011200cc03784e1007201d42ba90b0807318742a5801b216215943d388bd0f1617cc3d44033806a050c00b8001006a064c0ea83490066020c0c980388067064c0194035804a005c009805500020d2c04e803504da00f431b81b318e232fc1b781b1181100f600980170112015430c8035281a1f143b987c70e2616f404e80010696008401e85652162006c2b380750c6a09da01ec4e10c323cd432185f50c260bc48a6801b0662411201ac45d002e004c04e800100aa0d2c0448c0508c200f40108637036631c41b38034807b138476490fa807305c40bf80dc806b05b4019c0a321cd006619a85bd011e20ac3d885f10ced005e0128013002e00cc00c8000802f004c00b82b3047a170c3368369271201e429980331ed602ec15689611326080c2db803506da25ec4328020806b0acc0cd83c722a6037c2f58fcb00fe085a00bc45d0026005c019c035013a00cc22e803906ce00ee0ea8c09051202aa01cc001066a00d4019845d013a00e40b6803b0696021401090ff273e20dc01e87b705e24f0a01dc035013a00cc22e8c71011a12d402f403983262dac835403584fa0084270861114e60002019c001066a00cc01a8801132202444cb808500b2008201ac3350aba007c2d68976806700ec02640199336007c4bd4017800209b419a801702da02d44bd401786d611747f385c300020d1c00b93e100420d1c0b58777066a133c00c907112c24e6c1f78b88803341c44bd401783aa3a3c0b28dfb0cda02e40584013800a0004019801700ee1a9c02a834b01ce0c14041876902da3e7c0fb80130aca15dc2a68074802f01dc353833101ce0c1400b84ef277e178400c833115e500ce00286a7000200d41988335015a039c86691d5127a079c2d68615127219cc79488530f6224d42b28e9321b600ca01ac0050d4e00048ea80e709de00e40b682f3016a25dc18d800a803300bc0ea4017806a43b2009c16901cd001686e8002800300940098019126219b4000892d0c4a4c3c353850b0a2207541bd817f000a05b2000c00109c2017403e80171249000600c89310026008426780191262004c96085cf0cda0754000801128c900061fe800104c5017600c893100fa184430a809b1259004e00c893100fa004c49680a700ba185404d40a780fa16b404dc3951251017649080191262004c496807d124a3eec02e80208027248403e8925003224c4009809384fa008200cc07d013624b430c80191242029c1e6891e8033026c496807d0126247c85487b11d26026c00c892c813701f4059891f0136248405e89250f623c4c1fa8f611ef21e0c15a8f890041026e03e80b3123e16c404d85bb0d0e1f1c3e1874b0d6e4c1c21c83910f7e24a205ec07d0166247c21c8a56816701f48e889290b5a026c04980a6813701f4310861f00420ad47c489211e522492049c92500fa026c4948615210a47c43d880211d263de415a8f890125029e03e89210b761a1c3e186b7210a24a404dd1d1012724b404987c30d6e01f475590851251024e5738921003301f4308892523e210c400c8020811f08ec1aa85bd0d1101ee79186b710b1017e2e3823d180a0dc47e5405980b2266c871893112fe0a2402a809d028e32fc026816d0a1a057c4c8805f12c901662778bce809b013401e8972809b266c02a86111d561e948588955015a159474c87b70ee63cd4012403d813a3aac22f8288805313bc01c40178a3e1ddc79186b7011d004e23d8f870ed61d6c023913f01c21222005c97f0026002c0148017013a00e6314813f090e4efc1828f150e7e14342c1939f0f79004e073800b8052005c0668039162a002c70c8e13181213840098b368073033460482888053033401c8029157200f419c80cf09323024755848b16663fac3db801310921dcc06d8b368073027427780e6805300a4073802909de0272014c0cd1c31005e066803d166200e404e80170a2e300c70a801123a22ccc8db8461005201340ab85c503c62e0a026c03d1c2a00a42308c0313ea013404d8a6b00f609cc132849d03ce4704211404d95fe11846018d21018210b451b8e050b8e042c11582b30fd900a660189f5031e10647fd8d2104562bfc0608a36802f00e404e803d1662013455c80cd067218a40498ae3002243d43dd86b90df23b0457f8017014e04840c8401780222ffc4fa8029002e4cf40c1811a802f005c05e80588127027431480cd016638542408c030126032c05782728167027428c886d07fa18a40668481024e05fc0598bdb023500e601e8ab913ea033419c8039181202ac2408e1d003a038c239900703722c8a026cab9019a00f419c80e90022013401c80ab09de034a026cb3109ba00f404e91d11666013428f40e99c320274277815a819b033459840db877a2cd2066c0cd03aa036c04e802f827e00bc24340db819a120406d8cb704c503360668b33007a2ae458a833901ce036c65b90b10aca07d484a803d1d562b8c87a87b70ee603a454e8b3681d318ac10c8fc2819b492c01e8b1501ce036c0668b3722f63a1a066c701219e0c142b280cd1861039e001809c81b7036c00980d7197d036e55c803d0672))) (q (q (ReplayFast.packedGroup 6 0x68c1b581050e064c5c661807916b202740c340138026480492591b51ed2027400b81050e06330c175806b059e18d425a4017a36a301400b800f1c163ea40334017a80e019c1ac4013a402492c09f87d902a6000c70583591ed2039c007cfc71d7e22aa004c0090052000a004c007003a006c0184007800e43b400780090036027402180128013001c166830305a208bc925835901a243b402e8009013a1a4c3368165214e02c2009ce190f261e2432280ae801f001c166803305a208bc876801b013a1e24011825d03ea24aa003c0070036005c0a883050026001c00d800f002d006e015836b00bd005e0038017005a00c200bc62b060a018c009c767060a000c577939f17a63e7a003c70302b2005c00981ab000e04ec92592011c160d6402b80350236120c19b401782b2382c925920106b21c0c02b830502b2492c90083590e06002401a809d07ee19b40b28219092610a2009c2cb249648040368e0b06b2004c9d781f10c5600d40a040138596004c1b5836700ae027401a82ed0ff22f4c97e401385d6063401a8794802316942cd8b9108b1003e24c8bfe80030004010801a80030004010800e800300ec49c8117007a000400883570015004601e8685002604fc0c980171282184430c84a920e6027423e847f00de0a2465b8cad17ae0a840088041093a10243778c7f0d9201ca01ec03d007e09f4007403fa75600f64a28021002d00ee08b80168073171c15980651f3900de0bf8019807200dc00c81d505b2002c01d804905aa0a240638b5904e500ee01c81d5003200dc16c818f04e500e69be80370512003a01bc1d51805009e008804a80334df403a800b03aa00640f68037007219b40c785c3029e009c01d807103de4ed201dc4250732047a01cc00b03da00641b78031051a02fa01bc0111c2900c604e8e1c8043090419e802104ce3c7401882cd26fa090419e8ea70cde1e040dc403180420cf412082671e3a22949be402180420cf49be866f0bb601140938f6304820cf4753937d0cde4cf40d2402180a20cf40214019956e0724005400d803a002c301860b142e146427784d7089e2e42005c021022e00dc005800d006200e401d89bd013a26c400c803c807709f4010c00d006200540ea80212756145c6fa937d06424dea010c00d006e05b40058031002a26bc4d88145137a025c01589b8803f01d41ff400b803e00e40068031013a0084005834b01ce47544f684ef00ee4efc2bb89ee80430084018401f808e003401d803f13460d1c11d8165006200e435389f10c22170c336830d002a05b429a804d003e16fc02786f71d5603aa027c1650b8619b41f880b0809b0ff40584047801a00ec01f89a3068e0c3431885c30cda061401880390d4e27c4308801513aa05ac2d880590e662a1c17a80551d1e05b40ea801106fa03c4151915504e235bc16f8dc6807f00e435381a1271100ee018800d004300540104039807618c401581a11ed900d63188038806301f402d803502ce00c42de808b21fa0132018c05b013200c400f90290f863c8c9cd80688063011c018805b007e0262023c09900b601fc043804700d200dc28b84e108220e8c5b64035813200d43e18f23243e01a201ac05b00fe021c30c803500a63de4343804f0b7a091c045403580b601fc0438619006a1a2a03fc00300fb01f4006806900b605b424b803680fb045c029407b81ae007203cc305018901de00a8aea80eb1214892406f890212a409f826317ae32dc24a8499177900860b680ed02de17cc01084fe80d7224c11282ce80bb0e041334033a62e00cc02e81228067058401981da80bb017407282350512166c2f6405b808e016a02fc02d281d017611b8033018501662d88015014251e202ac02b0341011e023802b010d0136030816c808f011c31c81a0808f19b4144809900d24e2404580a5008e014c026810f02d901363948f2d036e05b2023c913264e068201fc82f00d100d61a5800c803f00d408b801e806b007c01a803e803f00344d6801f13c20254308804d13b9007e00f89e5008e1a9c09a4047803e27940238286809b03b40b64047803e09f44f2401f812a26b401b801f13b900fe4f2800d012a276c4ee821302d900f600a807b003e1f0c59d4019806e3f743428081007a26c400c89a2807b005403d8b72807318ac04e40358c62145401a8345282100d628a835f03aa37f2015c6a70055005600a80352756027401c8f1d03aa18dc0554039a75602749bd835d0332075424080aa802b00d419c8331002a05b4337832703b20bfa00ac0350cde0cc40c9934526da18ac18290ed002a1d9c16c8bd305d900d619c801680433c0401f400f801e0082019c657254e059404e40258dfe0b3437f8b58801f005c49c802508ba000400b8077001e251431083190f861adc7918fb912663aac842893c804b0acc00780171272251403b91f1028a1854019400f801e005c03b8025000224e407f921f1e5a1eec1599085007e00ce49e8331237d003e01284a908ba005c49c816d00020d4c11d80770cda2a3c81387b106624214318800f127a151410c82d0804b4fb400d8017004a1a9c4a0861d09c2133c49a8939008e04bc4598565257224fa00dc077002f00d40498017006601bc01a80130112006c2b28083004a138401c807527a60e8c30e88b28037005c0098089004a) (ReplayFast.packedGroup 3 0x14004800722a5002615985330071001e0028019000602a406c92e101aa042c01690ed02560e5a001c0030042001400e80368007000c277800500160cf400390cf277e05fc00c81d5005601e42f085770b06161428c8009161e07940068011027222641cb82650ac645041ed4009800a0cf40bf801909de00ac28c93bf0b0601e40ea800906de003c006846c801f0b7c09c84ad072d0026182800523e648bc1bc8139004e21d405b8750800f169c0c44005800e002403d801306d6001404e802f01cd001600b8009000e01ec00981a3000a4804925801b02b2382c1ac800e8037061ca038b58802f0024003807b0026)) (q (ReplayFast.packedGroup 2 0x14337866d01020dbc5ee8c57001303fc00a8060800f001400c8003000e0eb41b48518800f001c2e38003265a0acc87e823d04da001400580091f3650c416982e1059a009451788e1163e0ddc10f844b054e1c5c38e84c9146a2f6c0314009800e000c996934d000a0064227801f2561001e001932d21fa) (q (ReplayFast.packedGroup 1 0x140bf80050032000c0ea802b0059000e00193710006001c005800506de09440648003000e0014005836f04a20204004809d1b65002600280088017) (ReplayFast.packedGroup 0 0x10042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29299 : (runProg 6 (evenMask 217) (s29299,get4 s29299 0) p29299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h86 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s29299 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4047 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u27 27),Z5049,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1907 117),(R (R Z6338 u16 16) u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2929 57),(R (R Z7464 u16 16) u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4462 u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,(R Z5564 u109 109),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6630,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z3206 u118 118) u122 122),(R Z7832 u64 64),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4749 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z5735 u112 112),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6878 u46 46) u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3489⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4883 u78 78) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R Z6020 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2706,(R Z7256 u64 64),Z2706,Z2706⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z5245 u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,Z6418,Z1968,Z1968⟩,⟨(R u57 Z3011 57),(R Z7511 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4598,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R Z5599 u96 96),Z1182,Z1182⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6672 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3263⟩,⟨⟨Z440,(R Z4815 u78 78),Z440,Z440⟩,⟨Z1476,Z5808,Z1476,Z1476⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R Z6943 u16 16) u47 47),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,Z3586⟩,⟨⟨Z733,(R Z4924 u96 96),Z733,Z733⟩,⟨Z1761,(R Z6098 u64 64),Z1761,Z1761⟩,⟨(R u117 Z2747 117),(R (R Z7304 u16 16) u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4248,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5297 u112 112),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2011,(R Z6482 u47 47),Z2011,Z2011⟩,⟨(R Z3075 u64 64),(R Z7666 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z301,(R Z4671 u112 112),Z301,Z301⟩,⟨(R u90 Z1325 90),(R (R Z5637 u96 96) u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2224,(R Z6710 u64 64),Z2224,Z2224⟩,Z3352⟩,⟨⟨Z541,(R (R Z4835 u78 78) u96 96),Z541,Z541⟩,⟨(R u86 Z1535 86),(R Z5844 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7069 u16 16),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3641⟩,⟨⟨Z750,(R Z4980 u96 96),Z750,Z750⟩,⟨Z1816,(R Z6176 u16 16),Z1816,Z1816⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7407 u16 16) u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4422 u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1119 86),Z5527,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2030,(R Z6568 u64 64),Z2030,Z2030⟩,⟨(R Z3102 u122 122),(R Z7747 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z330,Z4728,Z330,Z330⟩,⟨(R u91 Z1385 91),(R (R Z5680 u109 109) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2248,(R Z6783 u16 16),Z2248,Z2248⟩,Z3412⟩,⟨⟨(R u68 Z590 68),(R Z4856 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1593,Z5962,Z1593,Z1593⟩,⟨Z2661,(R Z7189 u16 16),Z2661,Z2661⟩,Z3726⟩,⟨⟨(R u65 Z840 65),Z5009,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R Z6278 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2903 120),(R Z7439 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩,(R (R Z4000 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4066,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),(R Z5222 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,(R (R Z6348 u16 16) u64 64),Z1924,Z1924⟩,⟨(R u121 Z2939 121),(R (R Z7475 u16 16) u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z175,Z4480,Z175,Z175⟩,⟨Z1167,(R Z5569 u112 112),Z1167,Z1167⟩,⟨(R u121 Z2125 121),(R Z6638 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3233 u64 64),(R (R Z7847 u47 47) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z384,(R Z4772 u78 78),Z384,Z384⟩,⟨(R u91 Z1430 91),Z5744,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6886 u16 16),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3498⟩,⟨⟨Z658,(R (R Z4888 u78 78) u112 112),Z658,Z658⟩,⟨(R u65 Z1698 65),Z6030,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),(R Z7275 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4198,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5261 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1976 u118 118),(R Z6436 u46 46),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3028 121),(R Z7566 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z249 u22 22),(R (R Z4623 u109 109) u112 112),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z5607 u96 96),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2189,Z6682,Z2189,Z2189⟩,(R u120 Z3301 120)⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4820 u78 78),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R Z1496 u89 89),(R (R Z5817 u109 109) u112 112),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6976,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3595⟩,⟨⟨Z737,Z4936,Z737,Z737⟩,⟨Z1782,Z6128,Z1782,Z1782⟩,⟨(R u117 Z2751 117),(R Z7349 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4378,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),Z5310,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2016,Z6502,Z2016,Z2016⟩,⟨Z3084,(R (R Z7682 u46 46) u47 47),Z3084,Z3084⟩⟩,⟨⟨Z306,Z4686,Z306,Z306⟩,⟨(R u90 (R Z1335 u89 89) 90),(R Z5646 u96 96),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨Z2232,Z6722,Z2232,Z2232⟩,Z3359⟩,⟨⟨(R u4 Z555 4),(R (R Z4841 u78 78) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1556,(R Z5851 u112 112),Z1556,Z1556⟩,⟨Z2623,(R (R Z7078 u16 16) u46 46),Z2623,Z2623⟩,Z3651⟩,⟨⟨Z754,(R Z4985 u96 96),Z754,Z754⟩,⟨(R u4 Z1825 4),Z6202,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2843 117),(R Z7421 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4434 u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5537,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z2053 u56 56),(R Z6590 u47 47),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7762 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4732,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5692 u112 112),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2266 u42 42),(R (R Z6789 u16 16) u46 46),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3418⟩,⟨⟨Z602,(R (R Z4869 u78 78) u112 112),Z602,Z602⟩,⟨(R u91 Z1597 91),Z5974,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2669,(R Z7193 u16 16),Z2669,Z2669⟩,Z3735⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5027,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u68 Z1862 68),(R Z6294 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R Z2907 u118 118) 120),(R (R Z7443 u16 16) u64 64),(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4076,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z5229,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1952,Z6370,Z1952,Z1952⟩,⟨(R u57 Z2947 57),(R Z7481 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z193 1),Z4506,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1174,Z5576,Z1174,Z1174⟩,⟨(R u106 Z2167 106),(R Z6650 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3243⟩,⟨⟨(R u1 Z398 1),(R (R Z4777 u78 78) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1453,Z5752,Z1453,Z1453⟩,⟨Z2447,(R Z6917 u16 16),Z2447,Z2447⟩,Z3505⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4893 u78 78),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1712,(R Z6044 u16 16),Z1712,Z1712⟩,⟨(R u53 Z2729 53),(R Z7295 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z5282,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1998 u47 47),(R Z6448 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7627 u46 46) u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u86 Z257 86),(R Z4642 u109 109),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u86 Z1211 86),(R Z5623 u96 96),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2215 u47 47),(R (R Z6692 u46 46) u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3321⟩,⟨⟨Z515,(R Z4825 u78 78),Z515,Z515⟩,⟨Z1500,(R (R Z5822 u109 109) u112 112),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7008 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3614⟩,⟨⟨Z741,(R Z4971 u109 109),Z741,Z741⟩,⟨Z1796,Z6146,Z1796,Z1796⟩,⟨(R u53 Z2761 53),Z7365,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4398,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1104 86),(R (R Z5514 u96 96) u112 112),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2022,(R Z6524 u47 47),Z2022,Z2022⟩,⟨Z3088,(R Z7693 u46 46),Z3088,Z3088⟩⟩,⟨⟨Z315,Z4700,Z315,Z315⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z5656 u112 112),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2236,(R Z6749 u16 16),Z2236,Z2236⟩,Z3376⟩,⟨⟨(R u68 Z574 68),(R Z4846 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1563,Z5862,Z1563,Z1563⟩,⟨Z2645,(R Z7117 u64 64),Z2645,Z2645⟩,Z3686⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4990 u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1833 4),(R Z6222 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2847 117),(R Z7426 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z3981 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4442 u96 96) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,Z5553,Z1135,Z1135⟩,⟨(R u120 Z2066 120),(R Z6600 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3158,(R (R Z7793 u46 46) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z347 4),(R Z4739 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,Z5720,Z1394,Z1394⟩,⟨(R u106 Z2272 106),Z6798,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3425⟩,⟨⟨Z615,(R Z4874 u78 78),Z615,Z615⟩,⟨Z1607,Z5994,Z1607,Z1607⟩,⟨Z2690,(R (R Z7199 u16 16) u47 47),Z2690,Z2690⟩,Z3741⟩,⟨⟨(R u90 Z899 90),(R Z5033 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1871,(R Z6310 u16 16),Z1871,Z1871⟩,⟨(R u57 Z2914 57),(R Z7448 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4096 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R Z5239 u96 96) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1959,(R Z6398 u64 64),Z1959,Z1959⟩,⟨(R u57 Z3000 57),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4532,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,Z5584,Z1178,Z1178⟩,⟨(R u106 Z2175 106),(R Z6658 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3256⟩,⟨⟨(R u65 Z424 65),(R Z4782 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1470,(R Z5799 u112 112),Z1470,Z1470⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6937 u16 16),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3550⟩,⟨⟨Z719,(R Z4901 u78 78),Z719,Z719⟩,⟨(R u106 Z1743 106),(R Z6086 u46 46),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2742 117),(R Z7299 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4234,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z5292 u112 112),Z1023,Z1023⟩,⟨Z2004,Z6470,Z2004,Z2004⟩,⟨Z3052,(R Z7642 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z276 u78 78),(R Z4662 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u120 (R u86 Z1221 86) 120),(R (R Z5631 u96 96) u109 109),(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨Z2220,(R Z6702 u47 47),Z2220,Z2220⟩,Z3337⟩,⟨⟨(R u91 Z529 91),(R (R (R Z4830 u78 78) u96 96) u109 109),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1516,(R Z5837 u109 109),Z1516,Z1516⟩,⟨Z2582,(R (R Z7035 u47 47) u64 64),Z2582,Z2582⟩,Z3619⟩,⟨⟨Z746,Z4976,Z746,Z746⟩,⟨Z1808,(R Z6160 u47 47),Z1808,Z1808⟩,⟨(R u53 Z2819 53),(R (R Z7392 u46 46) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4410,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u86 Z1110 86),(R Z5519 u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2026,Z6538,Z2026,Z2026⟩,⟨Z3098,(R (R Z7729 u46 46) u64 64),Z3098,Z3098⟩⟩,⟨⟨Z323,Z4708,Z323,Z323⟩,⟨(R u91 Z1375 91),Z5675,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2240,(R Z6775 u46 46),Z2240,Z2240⟩,Z3385⟩,⟨⟨(R u68 Z583 68),(R (R Z4851 u78 78) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1573,Z5872,Z1573,Z1573⟩,⟨Z2649,(R (R Z7169 u46 46) u64 64),Z2649,Z2649⟩,Z3718⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5000,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1838 4),(R Z6234 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2893 120),(R Z7432 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4450 u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R (R Z5559 u109 109) u112 112),Z1155,Z1155⟩,⟨Z2083,(R Z6618 u47 47),Z2083,Z2083⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7823 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4744 u78 78) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1416 u26 26) u27 27),(R Z5726 u109 109),(R (R Z1416 u26 26) u27 27),(R (R Z1416 u26 26) u27 27)⟩,⟨(R u106 Z2284 106),(R Z6835 u46 46),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3456⟩,⟨⟨Z639,(R (R Z4878 u78 78) u109 109),Z639,Z639⟩,⟨(R Z1628 u64 64),Z6010,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u120 Z2698 120),(R Z7237 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3760⟩,⟨⟨Z924,(R Z5039 u112 112),Z924,Z924⟩,⟨(R u53 Z1885 53),(R Z6326 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2922 57),(R (R Z7452 u16 16) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4042 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4048 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z948 91),Z5054,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1909 117),(R (R Z6340 u16 16) u47 47),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2935 121),(R (R Z7470 u16 16) u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4464 u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1162,(R Z5565 u109 109),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6632,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3209 u118 118) u122 122),(R (R Z7837 u46 46) u47 47),(R (R Z3209 u118 118) u122 122),(R (R Z3209 u118 118) u122 122)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4750 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z5736 u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R Z2320 u46 46),(R (R Z6880 u46 46) u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3493⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4884 u78 78) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1666 1),Z6022,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2709 120),(R Z7262 u47 47),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5246 u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1971 u118 118),Z6422,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3013 57),(R Z7518 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4604,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1190,(R (R Z5601 u96 96) u112 112),Z1190,Z1190⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6674 u46 46),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3291⟩,⟨⟨(R Z462 u42 42),(R Z4817 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1481,Z5809,Z1481,Z1481⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R Z6944 u16 16),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,Z3589⟩,⟨⟨Z734,(R Z4929 u109 109),Z734,Z734⟩,⟨Z1765,(R Z6100 u64 64),Z1765,Z1765⟩,⟨(R u117 Z2748 117),(R Z7305 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4250,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5302,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2012,(R Z6484 u47 47),Z2012,Z2012⟩,⟨(R Z3077 u64 64),(R Z7672 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z302,(R Z4672 u112 112),Z302,Z302⟩,⟨(R u90 Z1326 90),(R Z5641 u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2226,(R Z6712 u64 64),Z2226,Z2226⟩,Z3353⟩,⟨⟨Z546,(R (R Z4836 u78 78) u96 96),Z546,Z546⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5845 u112 112),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R Z2609 u118 118),(R Z7072 u16 16),(R Z2609 u118 118),(R Z2609 u118 118)⟩,Z3644⟩,⟨⟨Z751,(R Z4982 u96 96),Z751,Z751⟩,⟨Z1817,Z6178,Z1817,Z1817⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7412 u16 16),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4424 u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R u86 Z1124 86) u118 118),Z5530,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z2032,Z6570,Z2032,Z2032⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7753 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z332,Z4729,Z332,Z332⟩,⟨(R u91 Z1386 91),(R Z5686 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2259,(R Z6784 u16 16),Z2259,Z2259⟩,Z3413⟩,⟨⟨(R u68 Z592 68),(R Z4857 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,Z5966,Z1594,Z1594⟩,⟨Z2665,(R Z7190 u16 16),Z2665,Z2665⟩,Z3727⟩,⟨⟨(R u65 Z849 65),Z5010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R Z6280 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2904 120),(R (R Z7440 u16 16) u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4068,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z961 91),Z5224,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1937,Z6350,Z1937,Z1937⟩,⟨(R u121 Z2940 121),(R Z7477 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4490,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,(R Z5570 u112 112),Z1169,Z1169⟩,⟨(R u106 Z2163 106),(R Z6642 u47 47),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7849 u46 46) u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z387,(R Z4773 u78 78),Z387,Z387⟩,⟨(R u90 Z1436 90),Z5745,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2444,(R Z6902 u16 16),Z2444,Z2444⟩,Z3500⟩,⟨⟨Z660,(R Z4889 u78 78),Z660,Z660⟩,⟨(R u65 Z1700 65),Z6034,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),(R (R Z7287 u46 46) u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4202 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z5263,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1977,(R Z6440 u47 47),Z1977,Z1977⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7577 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z250,(R (R Z4624 u109 109) u112 112),Z250,Z250⟩,⟨(R Z1207 u56 56),(R (R Z5618 u96 96) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2198,(R Z6686 u64 64),Z2198,Z2198⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z4821 u78 78),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1497,(R (R Z5818 u109 109) u112 112),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3596⟩,⟨⟨Z738,(R Z4966 u96 96),Z738,Z738⟩,⟨Z1787,Z6138,Z1787,Z1787⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z7358 u46 46),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4386,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),Z5312,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2018,Z6510,Z2018,Z2018⟩,⟨Z3085,(R (R Z7684 u46 46) u64 64),Z3085,Z3085⟩⟩,⟨⟨Z307,Z4688,Z307,Z307⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z5651 u96 96),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2233,Z6723,Z2233,Z2233⟩,Z3372⟩,⟨⟨(R u4 Z560 4),(R (R Z4842 u78 78) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1557,(R Z5852 u112 112),Z1557,Z1557⟩,⟨Z2634,(R (R Z7079 u16 16) u47 47),Z2634,Z2634⟩,Z3675⟩,⟨⟨Z755,(R Z4986 u96 96),Z755,Z755⟩,⟨(R u4 Z1827 4),Z6206,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2844 117),(R Z7423 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4435 u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R u86 Z1128 86) u118 118),Z5539,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R u120 Z2059 120),(R Z6592 u47 47),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7765 u46 46) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4734 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5697,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2268 u42 42),(R (R Z6790 u16 16) u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3420⟩,⟨⟨Z603,(R Z4870 u78 78),Z603,Z603⟩,⟨(R u91 Z1598 91),Z5978,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2670,(R Z7194 u16 16),Z2670,Z2670⟩,Z3737⟩,⟨⟨(R Z887 u22 22),(R (R Z5029 u109 109) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1863 68),(R Z6298 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R Z2908 u118 118) 120),(R Z7444 u16 16),(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4080,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z5230,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1954,Z6374,Z1954,Z1954⟩,⟨(R u57 Z2948 57),(R (R Z7482 u16 16) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4510,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1175,Z5578,Z1175,Z1175⟩,⟨(R u106 Z2169 106),(R Z6652 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3245⟩,⟨⟨(R u65 Z415 65),(R Z4778 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1459,(R (R Z5789 u109 109) u112 112),Z1459,Z1459⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6934 u16 16),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3540⟩,⟨⟨Z705,(R Z4895 u78 78),Z705,Z705⟩,⟨(R Z1734 u42 42),Z6054,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2732 53),(R Z7296 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4222 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z5283,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2000,Z6450,Z2000,Z2000⟩,⟨(R u121 Z3039 121),(R (R Z7629 u46 46) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z258,(R Z4650 u112 112),Z258,Z258⟩,⟨(R u120 (R u86 Z1212 86) 120),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨Z2216,(R Z6694 u46 46),Z2216,Z2216⟩,Z3323⟩,⟨⟨(R Z517 u27 27),(R (R Z4826 u78 78) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1503,(R Z5827 u109 109),Z1503,Z1503⟩,⟨Z2576,(R Z7028 u47 47),Z2576,Z2576⟩,Z3615⟩,⟨⟨Z743,(R Z4972 u112 112),Z743,Z743⟩,⟨Z1797,Z6148,Z1797,Z1797⟩,⟨Z2806,(R Z7369 u64 64),Z2806,Z2806⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4400,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1105 86),(R Z5515 u96 96),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2023,(R Z6530 u64 64),Z2023,Z2023⟩,⟨Z3095,(R Z7696 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z316,Z4702,Z316,Z316⟩,⟨(R u91 Z1372 91),(R Z5672 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2237,(R Z6760 u46 46),Z2237,Z2237⟩,Z3378⟩,⟨⟨(R u68 Z577 68),(R Z4847 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1567,Z5866,Z1567,Z1567⟩,⟨Z2646,(R Z7136 u64 64),Z2646,Z2646⟩,Z3690⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4993,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1834 4),(R Z6224 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2848 117),(R Z7428 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4444 u96 96) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1137,Z5554,Z1137,Z1137⟩,⟨(R u120 Z2068 120),Z6602,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7795 u47 47) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4740 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1412,Z5722,Z1412,Z1412⟩,⟨Z2276,Z6809,Z2276,Z2276⟩,Z3427⟩,⟨⟨Z618,(R Z4875 u78 78),Z618,Z618⟩,⟨Z1608,Z5998,Z1608,Z1608⟩,⟨(R Z2692 u56 56),(R (R Z7201 u16 16) u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3756⟩,⟨⟨(R u90 (R u86 Z901 86) 90),(R Z5034 u109 109),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨(R u53 Z1874 53),(R Z6314 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),(R (R Z7449 u16 16) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4038 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4098,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z5240 u96 96) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1961,(R Z6400 u64 64),Z1961,Z1961⟩,⟨(R u57 Z3001 57),(R (R Z7486 u16 16) u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4542,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,Z5585,Z1179,Z1179⟩,⟨(R u106 Z2177 106),(R Z6662 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3258⟩,⟨⟨(R u65 Z428 65),(R Z4783 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1471,(R Z5800 u112 112),Z1471,Z1471⟩,⟨(R Z2452 u112 112),(R Z6938 u16 16),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3581⟩,⟨⟨Z722,(R Z4902 u78 78),Z722,Z722⟩,⟨(R u106 Z1749 106),(R Z6090 u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2743 117),(R Z7301 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4236,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5293 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2007,Z6472,Z2007,Z2007⟩,⟨Z3072,(R Z7648 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z281,(R Z4664 u112 112),Z281,Z281⟩,⟨(R u120 (R u86 Z1224 86) 120),(R (R Z5632 u96 96) u112 112),(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨Z2221,(R Z6704 u47 47),Z2221,Z2221⟩,Z3339⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5840 u112 112),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2585,(R Z7036 u64 64),Z2585,Z2585⟩,Z3620⟩,⟨⟨Z747,Z4977,Z747,Z747⟩,⟨Z1813,Z6162,Z1813,Z1813⟩,⟨(R u53 Z2820 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4414,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1113 86),(R Z5520 u96 96),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2027,(R Z6556 u46 46),Z2027,Z2027⟩,⟨(R Z3099 u122 122),(R (R Z7731 u47 47) u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z327,Z4722,Z327,Z327⟩,⟨(R u91 Z1376 91),Z5677,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2241,(R Z6780 u16 16),Z2241,Z2241⟩,Z3386⟩,⟨⟨(R u68 Z586 68),(R (R Z4852 u78 78) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1590 91),Z5954,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,(R (R Z7171 u47 47) u64 64),Z2658,Z2658⟩,Z3719⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5003,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1848 68),(R Z6236 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2894 120),(R (R Z7433 u16 16) u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4457 u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1156,(R Z5560 u109 109),Z1156,Z1156⟩,⟨(R u57 Z2095 57),Z6622,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3183 u46 46),(R Z7824 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4745 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5727 u109 109),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R Z2293 u112 112),(R Z6847 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3458⟩,⟨⟨(R Z646 u78 78),(R (R Z4880 u78 78) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6012,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u120 Z2703 120),(R Z7244 u46 46),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3762⟩,⟨⟨(R Z938 u27 27),(R Z5040 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1888 53),(R Z6330 u16 16),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2926 57),(R (R Z7457 u16 16) u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4043 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4054,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z952 91),Z5055,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1913 117),(R Z6342 u16 16),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2936 121),(R (R Z7471 u16 16) u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4466 u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,(R Z5566 u112 112),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6634,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3211,(R (R Z7841 u47 47) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z378 68),(R Z4770 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z5737 u112 112),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R Z2321 u47 47),(R (R Z6882 u47 47) u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3495⟩,⟨⟨(R Z651 u109 109),(R (R Z4886 u78 78) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1689 65),(R Z6026 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2710 120),(R Z7264 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z5249,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1973 u118 118),Z6426,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3026 121),(R Z7530 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z225,Z4614,Z225,Z225⟩,⟨(R Z1203 u22 22),(R Z5605 u96 96),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6678 u47 47),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u120 Z3292 120)⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4818 u78 78) u109 109),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1487,Z5814,Z1487,Z1487⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z6945 u16 16) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3591⟩,⟨⟨Z735,(R Z4930 u112 112),Z735,Z735⟩,⟨Z1773,(R Z6110 u16 16),Z1773,Z1773⟩,⟨(R u117 Z2749 117),(R (R Z7306 u16 16) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4370 u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),Z5304,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2013,Z6486,Z2013,Z2013⟩,⟨(R Z3078 u64 64),(R Z7677 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z303,Z4676,Z303,Z303⟩,⟨(R u90 Z1328 90),(R Z5642 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2228,(R Z6716 u16 16),Z2228,Z2228⟩,Z3355⟩,⟨⟨(R u4 Z548 4),(R (R Z4837 u78 78) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,(R Z5846 u112 112),Z1553,Z1553⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7073 u16 16),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3647⟩,⟨⟨Z752,(R (R Z4983 u96 96) u109 109),Z752,Z752⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7413 u16 16),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4426 u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R u86 Z1125 86) u118 118),Z5533,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z2041,Z6574,Z2041,Z2041⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7758 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z333,Z4730,Z333,Z333⟩,⟨(R u91 Z1387 91),(R Z5687 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2261,(R Z6787 u16 16),Z2261,Z2261⟩,Z3415⟩,⟨⟨Z595,(R Z4858 u78 78),Z595,Z595⟩,⟨Z1595,(R Z5970 u16 16),Z1595,Z1595⟩,⟨Z2666,(R Z7191 u16 16),Z2666,Z2666⟩,Z3732⟩,⟨⟨(R Z859 u89 89),Z5011,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u68 Z1859 68),(R Z6282 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2905 120),(R (R Z7441 u16 16) u47 47),(R u120 Z2905 120),(R u120 Z2905 120)⟩,(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4070 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,Z5226,Z966,Z966⟩,⟨(R Z1945 u46 46),Z6354,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z7479 u16 16) u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4494,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,(R Z5571 u112 112),Z1172,Z1172⟩,⟨(R u106 Z2164 106),(R Z6644 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (R Z7850 u46 46) u47 47) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4775 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z5750,Z1447,Z1447⟩,⟨Z2445,Z6904,Z2445,Z2445⟩,Z3501⟩,⟨⟨Z669,(R Z4891 u78 78),Z669,Z669⟩,⟨(R u65 Z1703 65),Z6038,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2725 53),(R (R Z7289 u46 46) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z5266,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,Z6442,Z1984,Z1984⟩,⟨(R u121 Z3036 121),(R Z7596 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4626 u109 109),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5620 u96 96),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨(R Z2210 u47 47),(R Z6688 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3317⟩,⟨⟨Z493,(R Z4823 u78 78),Z493,Z493⟩,⟨(R Z1498 u89 89),(R (R Z5820 u109 109) u112 112),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6997 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3602⟩,⟨⟨Z739,Z4968,Z739,Z739⟩,⟨Z1788,Z6142,Z1788,Z1788⟩,⟨(R u53 Z2758 53),(R Z7359 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4390 u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5512 u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2020,Z6512,Z2020,Z2020⟩,⟨Z3086,(R (R Z7686 u47 47) u64 64),Z3086,Z3086⟩⟩,⟨⟨Z309,Z4690,Z309,Z309⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z5652 u96 96),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨Z2234,(R Z6733 u16 16),Z2234,Z2234⟩,Z3373⟩,⟨⟨(R u4 Z561 4),(R Z4843 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1561,Z5856,Z1561,Z1561⟩,⟨Z2635,(R Z7080 u16 16),Z2635,Z2635⟩,Z3680⟩,⟨⟨Z756,(R Z4988 u96 96),Z756,Z756⟩,⟨(R u4 Z1828 4),Z6210,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2845 117),(R Z7424 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3967⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4438 u96 96) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R Z5551 u109 109),Z1129,Z1129⟩,⟨Z2060,Z6594,Z2060,Z2060⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7767 u47 47) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4737 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5718 u112 112),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u106 Z2270 106),(R Z6791 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3422⟩,⟨⟨Z607,(R Z4871 u78 78),Z607,Z607⟩,⟨Z1599,Z5982,Z1599,Z1599⟩,⟨Z2675,(R Z7197 u16 16),Z2675,Z2675⟩,Z3738⟩,⟨⟨(R Z888 u26 26),(R Z5030 u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1864 68),(R Z6302 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R Z2909 u118 118) 120),(R Z7445 u16 16),(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩,(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4088,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),Z5232,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1955,(R Z6388 u46 46),Z1955,Z1955⟩,⟨(R u57 Z2951 57),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4520,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1176,Z5579,Z1176,Z1176⟩,⟨(R u106 Z2171 106),Z6654,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3246⟩,⟨⟨(R u65 Z418 65),(R Z4779 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,(R Z5795 u109 109),Z1464,Z1464⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6935 u16 16),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3545⟩,⟨⟨Z716,(R Z4896 u78 78),Z716,Z716⟩,⟨(R Z1736 u42 42),Z6070,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2735 53),(R Z7297 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩⟩,⟨⟨⟨Z35,(R Z4228 u112 112),Z35,Z35⟩,⟨(R u68 Z1015 68),(R (R Z5285 u109 109) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2001 u47 47),Z6462,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7632 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4652 u112 112),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u120 Z1215 120),(R (R Z5629 u96 96) u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2217,(R (R Z6698 u46 46) u64 64),Z2217,Z2217⟩,Z3327⟩,⟨⟨(R u91 Z522 91),(R (R Z4827 u78 78) u96 96),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1504,(R Z5831 u109 109),Z1504,Z1504⟩,⟨Z2579,(R (R Z7031 u46 46) u47 47),Z2579,Z2579⟩,Z3616⟩,⟨⟨Z744,Z4973,Z744,Z744⟩,⟨Z1799,Z6152,Z1799,Z1799⟩,⟨(R u53 Z2817 53),(R Z7384 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4402,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1107 86),(R Z5516 u96 96),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2024,(R Z6532 u64 64),Z2024,Z2024⟩,⟨Z3096,(R Z7723 u46 46),Z3096,Z3096⟩⟩,⟨⟨Z317,Z4704,Z317,Z317⟩,⟨(R u91 Z1373 91),(R Z5673 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2238,(R Z6761 u47 47),Z2238,Z2238⟩,Z3382⟩,⟨⟨(R u68 Z580 68),(R Z4848 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,Z5867,Z1568,Z1568⟩,⟨Z2647,(R Z7144 u64 64),Z2647,Z2647⟩,Z3691⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4994 u109 109),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1836 4),Z6226,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2890 120),(R (R Z7430 u16 16) u46 46),(R u120 Z2890 120),(R u120 Z2890 120)⟩,(R Z3983 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4446 u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,Z5556,Z1146,Z1146⟩,⟨(R u120 Z2072 120),Z6606,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3180 u64 64),(R (R Z7812 u46 46) u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4742 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1413,Z5723,Z1413,Z1413⟩,⟨Z2278,(R Z6825 u46 46),Z2278,Z2278⟩,Z3428⟩,⟨⟨Z619,(R (R (R Z4876 u78 78) u109 109) u112 112),Z619,Z619⟩,⟨Z1611,Z6002,Z1611,Z1611⟩,⟨(R u120 Z2693 120),(R Z7211 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3758⟩,⟨⟨(R u90 (R u86 Z908 86) 90),(R Z5035 u109 109),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R u53 Z1879 53),(R Z6318 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2918 57),(R (R Z7450 u16 16) u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5242 u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,Z6402,Z1963,Z1963⟩,⟨(R u57 Z3002 57),(R (R (R Z7487 u16 16) u47 47) u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4546,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,Z5586,Z1180,Z1180⟩,⟨(R u106 Z2180 106),(R Z6664 u47 47),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3259⟩,⟨⟨(R u65 Z431 65),(R (R Z4813 u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1472,(R Z5801 u112 112),Z1472,Z1472⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6940 u16 16),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3583⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4903 u78 78),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R u106 Z1752 106),(R Z6092 u47 47),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2744 117),(R Z7302 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4242,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5295 u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2008,Z6474,Z2008,Z2008⟩,⟨(R Z3073 u64 64),(R Z7651 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z291,(R Z4666 u112 112),Z291,Z291⟩,⟨(R u57 Z1253 57),(R (R Z5635 u96 96) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2222,(R (R Z6706 u47 47) u64 64),Z2222,Z2222⟩,Z3341⟩,⟨⟨(R u91 Z535 91),(R (R Z4832 u78 78) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5841 u112 112),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2602,(R Z7050 u47 47),Z2602,Z2602⟩,Z3633⟩,⟨⟨Z748,Z4978,Z748,Z748⟩,⟨Z1814,(R Z6168 u64 64),Z1814,Z1814⟩,⟨(R u53 Z2821 53),(R (R Z7396 u47 47) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4416,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1114 86),Z5523,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2028,Z6562,Z2028,Z2028⟩,⟨(R Z3100 u122 122),(R Z7737 u46 46),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z328,Z4724,Z328,Z328⟩,⟨(R u91 Z1377 91),Z5678,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2242,(R Z6781 u16 16),Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u68 Z587 68),(R Z4853 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1591 91),Z5958,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2659,(R Z7172 u64 64),Z2659,Z2659⟩,Z3721⟩,⟨⟨Z811,(R Z5004 u109 109),Z811,Z811⟩,⟨(R u68 Z1851 68),Z6260,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2895 120),(R Z7434 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩,(R (R Z3997 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4458 u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,(R Z5561 u109 109),Z1158,Z1158⟩,⟨(R u57 Z2100 57),(R Z6626 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3200,(R (R Z7827 u46 46) u47 47),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z371 68),(R Z4746 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1419 u27 27),(R Z5729 u109 109),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6852 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3467⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4881 u78 78) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6016 u46 46),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u120 Z2704 120),(R Z7253 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3763⟩,⟨⟨Z940,(R Z5041 u112 112),Z940,Z940⟩,⟨(R u117 Z1900 117),(R (R Z6334 u16 16) u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2927 57),(R (R Z7458 u16 16) u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4044 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4056,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z954 91),Z5056,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1919 u109 109),(R (R Z6346 u16 16) u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2937 121),(R Z7474 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4468 u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1165,(R Z5567 u112 112),Z1165,Z1165⟩,⟨(R u121 Z2123 121),Z6636,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7845 u46 46) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4771 u78 78) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1429 91),Z5742,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2391 106),(R Z6883 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3496⟩,⟨⟨Z657,(R (R Z4887 u78 78) u112 112),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z6028 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2716,(R Z7274 u46 46),Z2716,Z2716⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5251 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1974 u118 118),Z6430,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3027 121),(R Z7542 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z228,(R (R Z4621 u109 109) u112 112),Z228,Z228⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z5606 u96 96),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6680 u47 47),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u120 Z3295 120)⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R (R Z4819 u78 78) u112 112),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R Z1495 u89 89),Z5815,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3594⟩,⟨⟨Z736,Z4935,Z736,Z736⟩,⟨Z1776,Z6124,Z1776,Z1776⟩,⟨(R u117 Z2750 117),(R Z7342 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4374,Z88,Z88⟩,⟨(R u117 Z1064 117),Z5305,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2014,(R Z6492 u64 64),Z2014,Z2014⟩,⟨Z3083,(R Z7681 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z304,Z4682,Z304,Z304⟩,⟨(R u90 Z1331 90),(R Z5645 u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2230,Z6718,Z2230,Z2230⟩,Z3357⟩,⟨⟨(R u4 Z554 4),(R Z4840 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1555,(R Z5850 u112 112),Z1555,Z1555⟩,⟨Z2613,(R Z7076 u16 16),Z2613,Z2613⟩,Z3649⟩,⟨⟨Z753,(R (R Z4984 u96 96) u112 112),Z753,Z753⟩,⟨(R u4 Z1822 4),Z6186,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7419 u16 16) u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4428 u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R u86 Z1126 86) u118 118),(R Z5535 u112 112),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨Z2045,Z6578,Z2045,Z2045⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7759 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z334,Z4731,Z334,Z334⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5690 u112 112),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2264 u42 42),(R Z6788 u16 16),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3417⟩,⟨⟨Z599,(R (R Z4868 u78 78) u109 109),Z599,Z599⟩,⟨(R u91 Z1596 91),(R Z5972 u16 16),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2668,(R Z7192 u16 16),Z2668,Z2668⟩,Z3733⟩,⟨⟨Z864,(R Z5022 u112 112),Z864,Z864⟩,⟨(R u68 Z1860 68),(R Z6284 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R Z2906 u118 118) 120),(R Z7442 u16 16),(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩,(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4072 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z5228 u112 112),Z970,Z970⟩,⟨(R Z1949 u46 46),Z6358,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R Z7480 u16 16) u47 47),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u1 Z192 1),Z4502,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1173,Z5572,Z1173,Z1173⟩,⟨(R u106 Z2166 106),Z6646,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u1 Z392 1),(R (R Z4776 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1450,Z5751,Z1450,Z1450⟩,⟨Z2446,(R Z6914 u47 47),Z2446,Z2446⟩,Z3503⟩,⟨⟨(R Z677 u46 46),(R Z4892 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1706,(R Z6042 u16 16),Z1706,Z1706⟩,⟨(R u53 Z2728 53),(R Z7293 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4210,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z5278 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1990,(R Z6446 u64 64),Z1990,Z1990⟩,⟨(R u121 Z3037 121),(R Z7604 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z253 u22 22),(R Z4638 u109 109),(R Z253 u22 22),(R Z253 u22 22)⟩,⟨(R u86 Z1209 86),(R Z5622 u96 96),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2212 u47 47),(R (R Z6690 u46 46) u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3319⟩,⟨⟨(R Z514 u27 27),(R Z4824 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1499 u89 89),(R (R Z5821 u109 109) u112 112),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3613⟩,⟨⟨Z740,Z4970,Z740,Z740⟩,⟨Z1789,Z6144,Z1789,Z1789⟩,⟨(R u53 Z2759 53),(R Z7361 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4396 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1103 86),(R (R Z5513 u96 96) u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2021,Z6516,Z2021,Z2021⟩,⟨Z3087,(R Z7687 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z310,Z4692,Z310,Z310⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5654,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2235,Z6740,Z2235,Z2235⟩,Z3375⟩,⟨⟨(R u4 Z566 4),(R Z4844 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1562,Z5861,Z1562,Z1562⟩,⟨Z2639,(R (R Z7081 u16 16) u64 64),Z2639,Z2639⟩,Z3684⟩,⟨⟨Z757,(R Z4989 u96 96),Z757,Z757⟩,⟨(R u4 Z1831 4),(R Z6218 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2846 117),(R Z7425 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4440 u96 96) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1134,(R Z5552 u112 112),Z1134,Z1134⟩,⟨(R u120 Z2062 120),(R Z6598 u64 64),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7768 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4738 u78 78) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5719,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u106 Z2271 106),(R (R Z6792 u16 16) u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3424⟩,⟨⟨Z609,(R Z4873 u78 78),Z609,Z609⟩,⟨(R Z1603 u96 96),Z5986,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2681,(R (R Z7198 u16 16) u46 46),Z2681,Z2681⟩,Z3739⟩,⟨⟨(R u90 (R u86 Z895 86) 90),(R Z5031 u109 109),(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨Z1865,(R Z6306 u16 16),Z1865,Z1865⟩,⟨(R u120 (R Z2911 u118 118) 120),(R Z7447 u16 16),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩,(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4092 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),Z5234,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1957,Z6394,Z1957,Z1957⟩,⟨Z2999,(R (R Z7484 u16 16) u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z207 65),(R Z4528 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1177,Z5580,Z1177,Z1177⟩,⟨(R u106 Z2173 106),Z6656,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3247⟩,⟨⟨(R u65 Z422 65),(R Z4781 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1469,(R Z5797 u112 112),Z1469,Z1469⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6936 u16 16),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3547⟩,⟨⟨Z717,(R Z4897 u78 78),Z717,Z717⟩,⟨(R Z1738 u42 42),Z6078,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2736 53),(R Z7298 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4230,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5291 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2003 u47 47),Z6466,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7639 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4656 u112 112),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u120 Z1218 120),(R (R Z5630 u96 96) u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2219,(R (R Z6700 u46 46) u64 64),Z2219,Z2219⟩,Z3331⟩,⟨⟨(R u91 Z525 91),(R (R Z4829 u78 78) u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1510,(R Z5836 u109 109),Z1510,Z1510⟩,⟨Z2581,(R (R Z7033 u46 46) u64 64),Z2581,Z2581⟩,Z3618⟩,⟨⟨Z745,Z4974,Z745,Z745⟩,⟨Z1803,(R Z6158 u47 47),Z1803,Z1803⟩,⟨(R u53 Z2818 53),(R Z7388 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4404,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1108 86),(R Z5518 u96 96),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2025,Z6536,Z2025,Z2025⟩,⟨Z3097,(R (R Z7727 u46 46) u47 47),Z3097,Z3097⟩⟩,⟨⟨Z321,Z4706,Z321,Z321⟩,⟨(R u91 Z1374 91),Z5674,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2239,(R Z6764 u16 16),Z2239,Z2239⟩,Z3384⟩,⟨⟨(R u68 Z581 68),(R Z4850 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1569,Z5868,Z1569,Z1569⟩,⟨Z2648,(R (R Z7167 u46 46) u47 47),Z2648,Z2648⟩,Z3716⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4995 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1837 4),(R Z6232 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2892 120),(R (R Z7431 u16 16) u47 47),(R u120 Z2892 120),(R u120 Z2892 120)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4448 u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,Z5557,Z1151,Z1151⟩,⟨(R Z2078 u112 112),Z6610,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7817 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4743 u78 78) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1415 u26 26) u27 27),(R (R Z5725 u109 109) u112 112),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨(R u106 Z2282 106),(R Z6828 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3430⟩,⟨⟨Z637,(R (R Z4877 u78 78) u109 109),Z637,Z637⟩,⟨Z1617,Z6006,Z1617,Z1617⟩,⟨(R u120 Z2697 120),(R Z7224 u47 47),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3759⟩,⟨⟨Z917,(R Z5036 u112 112),Z917,Z917⟩,⟨(R u53 Z1883 53),(R Z6322 u16 16),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2921 57),(R Z7451 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4041 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4112,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z5244 u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1965,Z6406,Z1965,Z1965⟩,⟨(R u57 Z3010 57),(R Z7508 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4596 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,(R Z5589 u96 96),Z1181,Z1181⟩,⟨(R (R u106 Z2183 106) u122 122),Z6666,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3261⟩,⟨⟨(R Z436 u89 89),(R Z4814 u78 78),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1473,Z5806,Z1473,Z1473⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R Z6942 u16 16) u46 46),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,Z3585⟩,⟨⟨Z732,Z4923,Z732,Z732⟩,⟨(R u106 Z1755 106),Z6094,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2745 117),(R (R Z7303 u16 16) u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4246,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5296 u112 112),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2010,Z6476,Z2010,Z2010⟩,⟨(R Z3074 u64 64),(R Z7659 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z297,(R Z4668 u112 112),Z297,Z297⟩,⟨(R u57 Z1254 57),(R (R Z5636 u96 96) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2223,(R (R Z6708 u47 47) u64 64),Z2223,Z2223⟩,Z3351⟩,⟨⟨(R u91 Z538 91),(R (R Z4833 u78 78) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u90 Z1533 90),(R Z5842 u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7053 u16 16),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3639⟩,⟨⟨Z749,(R Z4979 u96 96),Z749,Z749⟩,⟨Z1815,(R Z6174 u16 16),Z1815,Z1815⟩,⟨(R u53 Z2822 53),(R Z7399 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4418,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1116 86),(R Z5525 u112 112),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2029,(R Z6566 u64 64),Z2029,Z2029⟩,⟨(R Z3101 u122 122),(R Z7740 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z329,Z4726,Z329,Z329⟩,⟨(R u91 Z1384 91),Z5679,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2247,(R Z6782 u16 16),Z2247,Z2247⟩,Z3390⟩,⟨⟨(R u68 Z589 68),(R Z4854 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1592 91),Z5960,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2660,(R Z7173 u16 16),Z2660,Z2660⟩,Z3725⟩,⟨⟨(R u1 Z814 1),(R Z5005 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),Z6262,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2902 120),(R Z7435 u16 16),(R u120 Z2902 120),(R u120 Z2902 120)⟩,(R (R Z3999 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4459 u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1160,(R Z5563 u109 109),Z1160,Z1160⟩,⟨(R u57 Z2102 57),(R Z6628 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3205 u118 118) u122 122),(R (R Z7831 u47 47) u64 64),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4748 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1420 u26 26),(R Z5731 u109 109),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6875 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3488⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4882 u78 78) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1659,(R Z6018 u47 47),Z1659,Z1659⟩,⟨(R u120 Z2705 120),(R Z7254 u47 47),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3775⟩,⟨⟨(R Z941 u27 27),Z5046,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1903 117),(R (R Z6336 u16 16) u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2928 57),(R (R Z7460 u16 16) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4046 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29299 ok29299)
