import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s15613 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 8855355988668131672116) (lf 155659) (lf 155659)) (lf 12148170899) (lf 16711885001) (lf 3408255)) (node (node (lf 81000833945388945089052676) (lf 1117010363385905238) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 855787295844221082) (lf 9150634525732254580904) (lf 1144016568994218042)) (node (node (lf 10805780629) (lf 7969849201842958352398) (lf 10805780629) (lf 10805780629)) (lf 1441185969646010416) (lf 2072764) (lf 1135009369000722460)) (node (node (lf 8486322021408760414342) (lf 855787294031331388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1695943) (lf 3506477) (lf 1080977167783411742))) (node (node (node (lf 7158066364012550996100) (lf 8855401025763917086774) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 103916265447589) (lf 53332555816989) (lf 113258757996572)) (node (node (lf 1140973581) (lf 1135039055815114848) (lf 1140973581) (lf 1140973581)) (lf 4094009373) (lf 1974447) (lf 138547525812320)) (node (node (lf 119859250946186) (lf 792721505414152214) (lf 119859250946186) (lf 119859250946186)) (lf 8486466154191170060422) (lf 1024113) (lf 1144031961552699420)) (node (node (lf 3154485291) (lf 7674674288259443916838) (lf 3154485291) (lf 3154485291)) (lf 1080978823360086160) (lf 3506491) (lf 1135043453861691422))) (node (node (node (lf 1630343) (lf 8855401027962940342330) (lf 1630343) (lf 1630343)) (lf 101717107957911) (lf 17047437526) (lf 139646903238686)) (node (node (lf 10134659219) (lf 720660612170072076) (lf 10134659219) (lf 10134659219)) (lf 4228341791) (lf 958547) (lf 100059182252060)) (node (node (lf 34636696870927) (lf 855771900465889306) (lf 34636696870927) (lf 34636696870927)) (lf 15638012103) (lf 3260685) (lf 1144050653250650140)) (node (lf 1433647) (lf 14832836805) (lf 3178841) (lf 1080958476085887020))) (node (node (node (lf 1384593) (lf 9371909871923351961676) (lf 1384593) (lf 1384593)) (lf 1116994424628740264) (lf 57731273252903) (lf 1144009971790233646)) (node (node (lf 47830836371475) (lf 8560081960708442816524) (lf 47830836371475) (lf 47830836371475)) (lf 69823216607263) (lf 2039929) (lf 837768490630152220)) (node (node (lf 55528357437477) (lf 792724804620124198) (lf 55528357437477) (lf 55528357437477)) (lf 121510062301325) (lf 3522845) (lf 963870381587218462)) (node (lf 7583703085) (lf 14564384919) (lf 3359083) (lf 8855355985369596788782)))) (node (node (node (node (lf 1138821) (lf 981883681256456244) (lf 1138821) (lf 1138821)) (lf 12550824099) (lf 12765696388745191374922) (lf 3539327)) (node (node (lf 774698310208405636) (lf 1080983764853325914) (lf 774698310208405636) (lf 774698310208405636)) (lf 1548349) (lf 811051) (lf 1144026464464650316)) (node (node (lf 14563942553) (lf 7010456383720266088468) (lf 14563942553) (lf 14563942553)) (lf 115462010077379) (lf 2089151) (lf 112156629106716)) (node (node (lf 3825541157) (lf 882809991307231294) (lf 3825541157) (lf 3825541157)) (lf 53331750412361) (lf 3506479) (lf 1117012562409111582))) (node (node (node (lf 565253) (lf 1135007169977778230) (lf 565253) (lf 565253)) (lf 846777897163571348) (lf 68725987057693) (lf 8926265372)) (node (node (lf 9731956877) (lf 1144052852273938528) (lf 9731956877) (lf 9731956877)) (lf 68723570810909) (lf 2089167) (lf 1080990363332509798)) (node (node (lf 51129237069845) (lf 891800697216483350) (lf 51129237069845) (lf 51129237069845)) (lf 5436416071) (lf 925793) (lf 1117012562409111580)) (node (node (lf 26941055082509) (lf 7674701319752812838968) (lf 26941055082509) (lf 26941055082509)) (lf 5839151123) (lf 3408193) (lf 783720899605282860))) (node (node (node (lf 598041) (lf 9371927876426256826426) (lf 598041) (lf 598041)) (lf 855785096552530086) (lf 6510288977) (lf 837764097616855084)) (node (node (lf 10403111059) (lf 792721504743063564) (lf 10403111059) (lf 10403111059)) (lf 8523341879) (lf 811059) (lf 136347495153692)) (node (node (lf 1288063580368977934) (lf 972865490777735194) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 5302231115) (lf 3260687) (lf 1080958476085461022)) (node (lf 11142112669538808283150) (lf 120960776290452) (lf 3391835) (lf 9150666019036560490540))) (node (node (node (lf 1646761) (lf 1144026463994642508) (lf 1646761) (lf 1646761)) (lf 1116994424494424216) (lf 15638257863) (lf 1116991672560844852)) (node (node (lf 963853893275631750) (lf 7674521152677973508110) (lf 963853893275631750) (lf 963853893275631750)) (lf 105015844192430) (lf 16712007896) (lf 1144013269854748700)) (node (node (lf 88255274414891845003001860) (lf 846773497706807344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 120960239378572) (lf 3490079) (lf 1116992771199516702)) (node (lf 1080961229026328744) (lf 14430036119) (lf 3285391) (lf 1080959575597514798)))) (node (node (node (node (lf 1204359) (lf 1135006070466150452) (lf 1204359) (lf 1204359)) (lf 93091568025198314593337380) (lf 12765696388194831515674) (lf 95666437472284)) (node (node (lf 1171471) (lf 9150666044325327929434) (lf 1171471) (lf 1171471)) (lf 8389107771) (lf 7584194605) (lf 119855693693018)) (node (node (lf 32437673631771) (lf 846764700808478740) (lf 32437673631771) (lf 32437673631771)) (lf 13758931139) (lf 8523817073) (lf 1080977167783411740)) (node (node (lf 12416524455) (lf 990896382364319806) (lf 12416524455) (lf 12416524455)) (lf 101553901283135817486237712) (lf 3473717) (lf 131948912312350))) (node (node (node (lf 1613957) (lf 9298239977124063477814) (lf 1613957) (lf 1613957)) (lf 1499191) (lf 139103053766861) (lf 126452897726492)) (node (node (lf 10805715085) (lf 9372063014101892137072) (lf 10805715085) (lf 10805715085)) (lf 139100905971885) (lf 7584161873) (lf 1135039056419192944)) (node (node (lf 33537050976269) (lf 7674593214670058078230) (lf 33537050976269) (lf 33537050976269)) (lf 5973286981) (lf 3547567) (lf 131948912312348)) (node (lf 103915728511141) (lf 1728659) (lf 3408207) (lf 9371756731943835041836))) (node (node (node (lf 1253511) (lf 1144016568389992506) (lf 1253511) (lf 1253511)) (lf 855784546461073558) (lf 1876069) (lf 1144008872278605868)) (node (node (lf 14161240211) (lf 936836692819181580) (lf 14161240211) (lf 14161240211)) (lf 34638576148527) (lf 8389566517) (lf 94564442800156)) (node (node (lf 1319056) (lf 7231952423892539605018) (lf 1319056) (lf 1319056)) (lf 5302214667) (lf 3277077) (lf 1135002771930857502)) (node (lf 12819243183) (lf 1761367) (lf 3318163) (lf 8855247898978539700270))) (node (node (node (lf 1812045835) (lf 981897974907617358) (lf 1812045835) (lf 1812045835)) (lf 94905178124558541550600218) (lf 66527500755045) (lf 1116992772072472630)) (node (node (lf 1253401) (lf 828750301896310798) (lf 1253401) (lf 1253401)) (lf 139650796011694) (lf 136904768684216) (lf 1080963973643681820)) (node (node (lf 1368103) (lf 990888685782925360) (lf 1368103) (lf 1368103)) (lf 1504246261309063182) (lf 3260709) (lf 1116994970222805022)) (node (lf 1080961228892078224) (lf 53332287348761) (lf 3252619) (lf 9150666020136072118318)))) (node (node (node (node (lf 1597579) (lf 8855274924974350483510) (lf 1597579) (lf 1597579)) (lf 101716973740181) (lf 120960977617050) (lf 100064484048924)) (node (node (lf 927820697673220230) (lf 1117019159478976608) (lf 927820697673220230) (lf 927820697673220230)) (lf 68723570860061) (lf 7315497005) (lf 126452763508832)) (node (node (lf 120409073868947) (lf 990879888884596756) (lf 120409073868947) (lf 120409073868947)) (lf 56630687948871) (lf 8389599345) (lf 117654187327516)) (node (node (lf 15637749925) (lf 972886381901316166) (lf 15637749925) (lf 15637749925)) (lf 1080978823360118984) (lf 3359035) (lf 1080989262411497502))) (node (node (node (lf 319495) (lf 8855355991966666555450) (lf 319495) (lf 319495)) (lf 34638307581975) (lf 17114554575) (lf 139647037456412)) (node (node (lf 14027202705) (lf 936845487771353136) (lf 14027202705) (lf 14027202705)) (lf 138551150149804) (lf 16175145169) (lf 1144050653720461432)) (node (node (lf 10478164998020038606868) (lf 747685509408800794) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 7047159881) (lf 3326217) (lf 1135033558256893980)) (node (lf 96768634421388) (lf 14564352149) (lf 3539279) (lf 8855364991469339918380))) (node (node (node (lf 1253509) (lf 8855365009061525962828) (lf 1253509) (lf 1253509)) (lf 8120639543) (lf 15571132612) (lf 1026916381478387758)) (node (node (lf 10182836931263069331460) (lf 6789140486433576091660) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 69823216705583) (lf 8523800663) (lf 819750793317302300)) (node (node (lf 2617548835) (lf 792723705108496420) (lf 2617548835) (lf 2617548835)) (lf 51132727140365) (lf 3277079) (lf 1116991671687872542)) (node (lf 62125695688749) (lf 12618104419007622332438) (lf 3408231) (lf 9297996778346138517550))) (node (node (node (lf 84671925944459) (lf 9150666037728258162766) (lf 84671925944459) (lf 84671925944459)) (lf 105016045559963) (lf 136905372803303) (lf 102263507648570)) (node (node (lf 5972893717) (lf 936836692953399310) (lf 5972893717) (lf 5972893717)) (lf 4094107697) (lf 1007675) (lf 981886979388424220)) (node (node (lf 88858040197222780681601030) (lf 882806692772347960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14027448519) (lf 3227943) (lf 112156629106718)) (node (lf 3959873587) (lf 16711885015) (lf 3375485) (lf 837768493180338228))))) (node (node (node (node (node (lf 286731) (lf 927840485727911988) (lf 286731) (lf 286731)) (lf 12550856883) (lf 16711884953) (lf 3441023)) (node (node (lf 81000834017446539126980612) (lf 1135024762163822678) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 104466222637210) (lf 9150666052579047833768) (lf 981896878013235276)) (node (node (lf 12416393365) (lf 720658413683654676) (lf 12416393365) (lf 12416393365)) (lf 4765294659) (lf 16980345020) (lf 1144016568389681180)) (node (node (lf 2751782949) (lf 936852087324147772) (lf 2751782949) (lf 2751782949)) (lf 1695887) (lf 3522861) (lf 117654187327518))) (node (node (node (lf 106501) (lf 8855419040162426601526) (lf 106501) (lf 106501)) (lf 103916265447573) (lf 51133398229021) (lf 117656804573212)) (node (node (lf 5435957263) (lf 1144046255204073568) (lf 5435957263) (lf 5435957263)) (lf 8389107757) (lf 2089191) (lf 139646903238752)) (node (node (lf 981886983751221386) (lf 828750302433181718) (lf 981886983751221386) (lf 981886983751221386)) (lf 8486466157489772093574) (lf 1024097) (lf 119853210615836)) (node (node (lf 3959791659) (lf 7674701309857208188966) (lf 3959791659) (lf 3959791659)) (lf 1080978823225868432) (lf 3522875) (lf 1144052852273938462))) (node (node (node (lf 598023) (lf 981886979791339578) (lf 598023) (lf 598023)) (lf 105015777091751) (lf 17047437518) (lf 139647037456414)) (node (node (lf 10403094675) (lf 6789095450437302304780) (lf 10403094675) (lf 10403094675)) (lf 8523341883) (lf 974931) (lf 102258473943068)) (node (node (lf 34636696838159) (lf 882793498230161434) (lf 34636696838159) (lf 34636696838159)) (lf 15638012101) (lf 3293453) (lf 1144052852273938460)) (node (lf 26941189316623) (lf 14832836757) (lf 3211609) (lf 1116987273641721900))) (node (node (node (lf 1646737) (lf 8855419052257054507084) (lf 1646737) (lf 1646737)) (lf 1116994424628740248) (lf 13208400238713586335814) (lf 819754097153851444)) (node (node (lf 47832447049751) (lf 8560262104693537964044) (lf 47832447049751) (lf 47832447049751)) (lf 105015911309487) (lf 8121032761) (lf 98962489376796)) (node (node (lf 55528894341157) (lf 828753601639153702) (lf 55528894341157) (lf 55528894341157)) (lf 121509793800333) (lf 3408159) (lf 100062001020958)) (node (lf 91882494582086001678942224) (lf 119311441649815) (lf 3391851) (lf 927837187193028654)))) (node (node (node (node (lf 1204357) (lf 8855419039062914973748) (lf 1204357) (lf 1204357)) (lf 12550824083) (lf 12765696388745191374874) (lf 3309953)) (node (node (lf 918813498284261508) (lf 1117012562409160794) (lf 918813498284261508) (lf 918813498284261508)) (lf 4094124085) (lf 614443) (lf 981902375571374166)) (node (node (lf 14564139161) (lf 747685509006147604) (lf 14564139161) (lf 14564139161)) (lf 55530236715075) (lf 8523849849) (lf 1080976068271767580)) (node (node (lf 3825606697) (lf 891817190561988670) (lf 3825606697) (lf 3825606697)) (lf 62128917192783) (lf 3522863) (lf 1144034160575987742))) (node (node (node (lf 1155205) (lf 1144014369366736950) (lf 1155205) (lf 1155205)) (lf 828761849185206420) (lf 68725718491165) (lf 9060483100)) (node (node (lf 10805715087) (lf 9150666050922397696102) (lf 10805715087) (lf 10805715087)) (lf 103916399665325) (lf 2089135) (lf 1144040758115811430)) (node (node (lf 33537051025421) (lf 936836693490270230) (lf 33537051025421) (lf 33537051025421)) (lf 5973286983) (lf 14167666970339759226976) (lf 1144034160575987740)) (node (lf 90673421238059478307651620) (lf 1761491) (lf 3522881) (lf 8855220876281263800364))) (node (node (node (lf 598057) (lf 1080966172667281466) (lf 598057) (lf 598057)) (lf 855785096552530070) (lf 1585320401323098192) (lf 94566926254124)) (node (node (lf 12013723795) (lf 828750301762093068) (lf 12013723795) (lf 12013723795)) (lf 4228243487) (lf 679987) (lf 138546786844700)) (node (node (lf 10805772432) (lf 990879889287249946) (lf 10805772432) (lf 10805772432)) (lf 6107537483) (lf 3178773) (lf 1116987273641295902)) (node (lf 105015240155303) (lf 118761350267028) (lf 3473755) (lf 9298239971626505338924))) (node (node (node (lf 7379454317793767374980) (lf 9150666036628746534988) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1531963) (lf 128108608413863) (lf 1144013270325116980)) (node (node (lf 7896026202252887867526) (lf 720660612304289806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1144019321196298414) (lf 16712007864) (lf 837769590141796380)) (node (node (lf 6641602578041397330052) (lf 855780696961564720) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 120960037978252) (lf 3522847) (lf 1144014369366392862)) (node (lf 8855234388183685070992) (lf 972895731106496662) (lf 3375473) (lf 1116988373153349678)))) (node (node (node (node (lf 1597575) (lf 1144013269855109172) (lf 1597575) (lf 1597575)) (lf 93091568025198314593337364) (lf 14832853203) (lf 95666571690012)) (node (node (lf 43433863667727) (lf 9298239996915272777818) (lf 43433863667727) (lf 43433863667727)) (lf 33539064504349) (lf 7315693645) (lf 1035947770123173978)) (node (node (lf 50029859676187) (lf 855771900063236116) (lf 50029859676187) (lf 50029859676187)) (lf 15369609413) (lf 1040505) (lf 1117005965339246620)) (node (node (lf 15637749927) (lf 1044939577892864062) (lf 15637749927) (lf 15637749927)) (lf 132505178595533) (lf 3424567) (lf 136347495694366))) (node (node (node (lf 1105927) (lf 9372026953419035902006) (lf 1105927) (lf 1105927)) (lf 34638441930791) (lf 16980353229) (lf 136348502523932)) (node (node (lf 11879456909) (lf 9372081028500401651824) (lf 11879456909) (lf 11879456909)) (lf 103916332548268) (lf 7584161841) (lf 1135039056553410672)) (node (node (lf 51129237020685) (lf 7674674279463350894614) (lf 51129237020685) (lf 51129237020685)) (lf 7047028805) (lf 3383707) (lf 136347495694364)) (node (lf 103915728511117) (lf 14698602707) (lf 3440975) (lf 8855256905078282829868))) (node (node (node (lf 1384583) (lf 9150666026733141884986) (lf 1384583) (lf 1384583)) (lf 1515577) (lf 57731139018789) (lf 810743599364210734)) (node (node (lf 1220629) (lf 972865489838211084) (lf 1220629) (lf 1220629)) (lf 34638576148511) (lf 7852564533) (lf 1080958476085461020)) (node (node (lf 10805772432) (lf 7010609509406131847194) (lf 10805772432) (lf 10805772432)) (lf 1679437) (lf 3293461) (lf 819754091852234782)) (node (lf 855780697969049742) (lf 48934106488855) (lf 3375457) (lf 819750796135940142))) (node (node (node (lf 9597722763) (lf 1080977167783559246) (lf 9597722763) (lf 9597722763)) (lf 94905178115550791936065562) (lf 57731273498697) (lf 1144014369836744758)) (node (node (lf 1677910037) (lf 846764700405825550) (lf 1677910037) (lf 1677910037)) (lf 4228325425) (lf 1024123) (lf 1116992771199516700)) (node (node (lf 56628003282983) (lf 1044931881311469616) (lf 56628003282983) (lf 56628003282983)) (lf 1504246261309030414) (lf 3309861) (lf 1135009369000722462)) (node (lf 1466419) (lf 12691900403601495359512) (lf 3449251) (lf 9298239972726016966702)))) (node (node (node (node (lf 1335443) (lf 9371783759039157452854) (lf 1335443) (lf 1335443)) (lf 103915996995749) (lf 1810525) (lf 100064618266652)) (node (node (lf 7600842263877932630150) (lf 1135033558256894048) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4094074925) (lf 1974503) (lf 131950321729632)) (node (node (lf 102264984453258) (lf 7010555462912068419604) (lf 102264984453258) (lf 102264984453258)) (lf 127008023109831) (lf 8389599329) (lf 1080981565829988380)) (node (node (lf 12416589993) (lf 1044949473497514064) (lf 12416589993) (lf 12416589993)) (lf 941365585509941392) (lf 3391803) (lf 1080990361923141662))) (node (node (node (lf 1171591) (lf 927843784262795322) (lf 1171591) (lf 1171591)) (lf 93696104730989123407855654) (lf 17114521807) (lf 8926265374)) (node (node (lf 7674638256168252850316) (lf 720657313635139596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1564735) (lf 16175145137) (lf 1144052852743716988)) (node (node (lf 10478164998020038606860) (lf 792721505682587674) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 13490512069) (lf 3178765) (lf 1117024657037197340)) (node (lf 103365905588364) (lf 14832787653) (lf 3211601) (lf 963864884700430380))) (node (node (node (lf 1384581) (lf 9150512914241415659596) (lf 1384581) (lf 1384581)) (lf 8120639541) (lf 15571132580) (lf 1035923580733145134)) (node (node (lf 810731505810817156) (lf 7010555458514021908492) (lf 810731505810817156) (lf 810731505810817156)) (lf 69823216705567) (lf 7986798679) (lf 95663954444316)) (node (node (lf 11208532131) (lf 828752502127525924) (lf 11208532131) (lf 11208532131)) (lf 51132458639373) (lf 3293463) (lf 837769590141796382)) (node (lf 3288719401) (lf 119311441748167) (lf 3424615) (lf 9371783754641110941742))) (node (node (node (lf 1155085) (lf 9298239990318203011150) (lf 1155085) (lf 1155085)) (lf 103916399648923) (lf 136905372803301) (lf 102263641866298)) (node (node (lf 10268893333) (lf 972865489972428814) (lf 10268893333) (lf 10268893333)) (lf 499769) (lf 2072701) (lf 102261024309276)) (node (node (lf 88859811084653856798556166) (lf 936849888300892216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912858267791) (lf 3375405) (lf 1080976068271767582)) (node (lf 12282405043) (lf 14564384921) (lf 3416479) (lf 9297996781644673400884))))) (node (node (node (node (node (lf 286739) (lf 8855364995867386429492) (lf 286739) (lf 286739)) (lf 12282388643) (lf 1117012018962432152) (lf 3473791)) (node (node (lf 81000834017453136398098436) (lf 9150666042126304673878) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 103366643826842) (lf 9150666052578913616040) (lf 112159112298572)) (node (node (lf 14563877013) (lf 7010438369321756573716) (lf 14563877013) (lf 14563877013)) (lf 13356277955) (lf 2089087) (lf 927853678659469340)) (node (node (lf 3288670247) (lf 972880884343177276) (lf 3288670247) (lf 3288670247)) (lf 53331750412365) (lf 3440943) (lf 119853210615838))) (node (node (node (lf 172037) (lf 1080963973644025910) (lf 172037) (lf 172037)) (lf 101716973625493) (lf 68725718605853) (lf 119855693643804)) (node (node (lf 5435957261) (lf 1135043453861691488) (lf 5435957261) (lf 5435957261)) (lf 8389107741) (lf 1892559) (lf 139647037456480)) (node (node (lf 15944730714125) (lf 846764700942696470) (lf 15944730714125) (lf 15944730714125)) (lf 1646665) (lf 991345) (lf 1035947767908483100)) (node (node (lf 3959808043) (lf 7010591507102250238000) (lf 3959808043) (lf 3959808043)) (lf 1728595) (lf 3350935) (lf 7527055302971760164908))) (node (node (node (lf 598021) (lf 8855419042361449857082) (lf 598021) (lf 598021)) (lf 105015777091735) (lf 17047404750) (lf 783720902088310828)) (node (node (lf 12013707411) (lf 7010456379322219577356) (lf 12013707411) (lf 12013707411)) (lf 4228309039) (lf 974899) (lf 6442696732)) (node (node (lf 1288063580369010710) (lf 891800697484918810) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 14564335817) (lf 3162383) (lf 783720896249823262)) (node (lf 11142112670088899674150) (lf 14564237461) (lf 3277145) (lf 1135001672419639340))) (node (node (node (lf 1384601) (lf 1080976068271931468) (lf 1384601) (lf 1384601)) (lf 9150418326558640242840) (lf 13208400238713586335782) (lf 98964972765236)) (node (node (lf 84023517546404981246148614) (lf 720657313769357326) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 140200551866551) (lf 8120901689) (lf 1080962874132037660)) (node (node (lf 88253503491431971867082756) (lf 855775199403425830) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 120960239378628) (lf 3440927) (lf 1035927976698888222)) (node (lf 132503030849709) (lf 14430134423) (lf 3457387) (lf 981880382721572910)))) (node (node (node (node (lf 1335429) (lf 1080962874132398132) (lf 1335429) (lf 1335429)) (lf 1482805) (lf 12765696388745191309338) (lf 9059942428)) (node (node (lf 918828891447050372) (lf 1135026961187078234) (lf 918828891447050372) (lf 918828891447050372)) (lf 4094124077) (lf 13355992207900459745322) (lf 117656670437462)) (node (node (lf 1269787) (lf 792721505279934484) (lf 1269787) (lf 1269787)) (lf 55530505183301) (lf 8523849825) (lf 981897974504865820)) (node (node (lf 11342766245) (lf 936853186835775550) (lf 11342766245) (lf 11342766245)) (lf 53331750412305) (lf 3309873) (lf 125351037239326))) (node (node (node (lf 1220741) (lf 8855473083357955145782) (lf 1220741) (lf 1220741)) (lf 846776247694688404) (lf 14832853197) (lf 125353251864604)) (node (node (lf 11879456911) (lf 9298240003512342544486) (lf 11879456911) (lf 11879456911)) (lf 139100906021045) (lf 1695919) (lf 1117024657037197317)) (node (node (lf 51129237069837) (lf 972865490509299734) (lf 51129237069837) (lf 51129237069837)) (lf 7047028807) (lf 3162371) (lf 125351037239324)) (node (lf 90673421238059478307651596) (lf 1794259) (lf 3547567) (lf 9297942734051098345516))) (node (node (node (lf 79791760605869320014184452) (lf 1116994970223116346) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 828762948696850582) (lf 827491) (lf 1026915281966759980)) (node (node (lf 14161207443) (lf 846764700271607820) (lf 14161207443) (lf 14161207443)) (lf 8523341871) (lf 1728691) (lf 139646432690204)) (node (node (lf 10805772432) (lf 1044923084815794202) (lf 10805772432) (lf 10805772432)) (lf 5302214723) (lf 3195157) (lf 95663954444318)) (node (lf 97318524477583) (lf 120960373522580) (lf 3490139) (lf 9372026947921477763116))) (node (node (node (lf 1138699) (lf 9298239989218691383372) (lf 1138699) (lf 1138699)) (lf 94905178124558541550665770) (lf 1908841) (lf 100064484393014)) (node (node (lf 963870386017198214) (lf 747685508603494414) (lf 963870386017198214) (lf 963870386017198214)) (lf 139650796044470) (lf 16711876792) (lf 963870381587218460)) (node (node (lf 8412490009117514285188) (lf 936845490254381104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1695823) (lf 3178789) (lf 102261024309278)) (node (lf 1080961229026328720) (lf 1777753) (lf 3408241) (lf 1135002771931267118)))) (node (node (node (node (lf 1204363) (lf 9298239976024551850036) (lf 1204363) (lf 1204363)) (lf 103916265447603) (lf 14832853147) (lf 98964972404764)) (node (node (lf 81605370723237347941498886) (lf 9372026973210245202010) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 68723570860085) (lf 7315693613) (lf 1144034161046044762)) (node (node (lf 50031738724379) (lf 936836693356052500) (lf 50031738724379) (lf 50031738724379)) (lf 8412634141899923931268) (lf 1040497) (lf 1135020364117164060)) (node (node (lf 11879653541) (lf 891820489096872004) (lf 11879653541) (lf 11879653541)) (lf 114912858316945) (lf 3473719) (lf 138546787385374))) (node (node (node (lf 122887) (lf 7600977394952135344186) (lf 122887) (lf 122887)) (lf 34638441930775) (lf 138553297944780) (lf 138547525812252)) (node (node (lf 14026940557) (lf 9372081032898448162936) (lf 14026940557) (lf 14026940557)) (lf 138551150198964) (lf 7583965233) (lf 1144046255673950320)) (node (node (lf 51131384569877) (lf 7010609507207108591638) (lf 51131384569877) (lf 51131384569877)) (lf 5973352521) (lf 3178761) (lf 138546787385372)) (node (lf 103915460010125) (lf 14832836819) (lf 3457359) (lf 837764095133827116))) (node (node (node (lf 1646727) (lf 9298239979323086733370) (lf 1646727) (lf 1646727)) (lf 3825655861) (lf 107598678076773038304280612) (lf 837765197128482862)) (node (node (lf 10182728842672787832836) (lf 990879888347725836) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 69823216705591) (lf 8121147447) (lf 1116987273641295900)) (node (node (lf 10805772432) (lf 8117423161029972967450) (lf 10805772432) (lf 10805772432)) (lf 44535388921925) (lf 3162391) (lf 98962489376798)) (node (lf 1450033) (lf 12618104419557713788998) (lf 3514795) (lf 837765194645454894))) (node (node (node (lf 10403029131) (lf 1117005965339394126) (lf 10403029131) (lf 10403029131)) (lf 94905178124557991190806554) (lf 132506789404901) (lf 918836587491065914)) (node (node (lf 3825410071) (lf 855771899660582926) (lf 3825410071) (lf 3825410071)) (lf 516153) (lf 1040507) (lf 1135007169977434140)) (node (node (lf 56628003266595) (lf 846777895753318456) (lf 56628003266595) (lf 56628003266595)) (lf 1504245711217672206) (lf 3162407) (lf 1144016568389681182)) (node (lf 3691421747) (lf 103972048137830297584074776) (lf 3187075) (lf 9372080992216517935150)))) (node (node (node (node (lf 1597587) (lf 8855355989767643299894) (lf 1597587) (lf 1597587)) (lf 103915996995733) (lf 53332555817037) (lf 102263507337244)) (node (node (lf 927837190414786694) (lf 1144040757645852768) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094074909) (lf 2089201) (lf 131950455947360)) (node (node (lf 119857170497674) (lf 720660612841160726) (lf 119857170497674) (lf 119857170497674)) (lf 7896134315035445444742) (lf 1024121) (lf 1117010363385823260)) (node (node (lf 15637815465) (lf 6789149506826970382372) (lf 15637815465) (lf 15637815465)) (lf 8855378520966094717072) (lf 3440955) (lf 1117024657037197342))) (node (node (node (lf 1237127) (lf 8855364999165921312826) (lf 1237127) (lf 1237127)) (lf 93696104730988573316399126) (lf 139652608213198) (lf 131950321729566)) (node (node (lf 1204243) (lf 720658413146783756) (lf 1204243) (lf 1204243)) (lf 4228341815) (lf 16174948529) (lf 1144052852877934716)) (node (node (lf 17044242358287) (lf 828750302701617178) (lf 17044242358287) (lf 17044242358287)) (lf 14027399367) (lf 3195149) (lf 1135039055815114780)) (node (lf 103365704188044) (lf 14832787605) (lf 3424599) (lf 8855401020266358947884))) (node (node (node (lf 1646725) (lf 963882476886474828) (lf 1646725) (lf 1646725)) (lf 136901614297269) (lf 15369535652) (lf 1080959577006932014)) (node (node (lf 1237015) (lf 7231916387398939181068) (lf 1237015) (lf 1237015)) (lf 34638307647519) (lf 7986798647) (lf 1080959575597105180)) (node (node (lf 12013838499) (lf 846766900637040676) (lf 12013838499) (lf 12013838499)) (lf 121510062301381) (lf 3375389) (lf 918834384642424862)) (node (lf 3288719377) (lf 119311441748119) (lf 3457383) (lf 7600977388355065577518))) (node (node (node (lf 42334217805837) (lf 981902372954128470) (lf 42334217805837) (lf 42334217805837)) (lf 105015911276699) (lf 136904835899561) (lf 1080966174210916410)) (node (node (lf 12416393367) (lf 990879888481943566) (lf 12416393367) (lf 12416393367)) (lf 499761) (lf 114852565098911132447113276) (lf 1080966172666970140)) (node (node (lf 88859811120682653817520134) (lf 990893083829436472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1712335) (lf 3391789) (lf 1117004865827602462)) (node (lf 12550840499) (lf 136903762043081) (lf 3539325) (lf 7600977391653600460852))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963869282746941492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12282388627) (lf 1794139) (lf 3506559)) (node (node (lf 112711552835723) (lf 9298239994716249522262) (lf 112711552835723) (lf 112711552835723)) (lf 104466155454618) (lf 893003) (lf 1026932874287022156)) (node (node (lf 12416458905) (lf 720660612706942996) (lf 12416458905) (lf 12416458905)) (lf 14161600707) (lf 1720444884832141374) (lf 981896874993221660)) (node (node (lf 3288670245) (lf 990895282852692028) (lf 3288670245) (lf 3288670245)) (lf 62127843434573) (lf 3457327) (lf 1080983764853276702))) (node (node (node (lf 303109) (lf 1116992771199860790) (lf 303109) (lf 303109)) (lf 846777897163571364) (lf 53332555702301) (lf 119855827861532)) (node (node (lf 5436219409) (lf 1144050653250650208) (lf 5436219409) (lf 5436219409)) (lf 33538661785629) (lf 1892527) (lf 1144039658604183652)) (node (node (lf 33537051025429) (lf 855771900197453846) (lf 33537051025429) (lf 33537051025429)) (lf 4899528773) (lf 991329) (lf 1080983764853276700)) (node (node (lf 1417261) (lf 8117423173124600873008) (lf 1417261) (lf 1417261)) (lf 6107619411) (lf 3375425) (lf 8043564137036567134252))) (node (node (node (lf 598033) (lf 9150566947541339553850) (lf 598033) (lf 598033)) (lf 105015642841239) (lf 53332555800657) (lf 783720902222528556)) (node (node (lf 14161191059) (lf 747685508469276684) (lf 14161191059) (lf 14161191059)) (lf 4228309023) (lf 811091) (lf 131948911771676)) (node (node (lf 1288063580369010702) (lf 936836693758705690) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 15638143177) (lf 3244303) (lf 94564442800158)) (node (lf 11142112670088899674126) (lf 14832672917) (lf 3359067) (lf 1144008871808598060))) (node (node (node (lf 1646745) (lf 1117004865827766348) (lf 1646745) (lf 1646745)) (lf 1116994424628641944) (lf 13208400238163494748198) (lf 1026919680013271092)) (node (node (lf 819738705199775878) (lf 720658413281001486) (lf 819738705199775878) (lf 819738705199775878)) (lf 140200551866543) (lf 136904835801273) (lf 1135006070465789980)) (node (node (lf 88255274378863047984037892) (lf 828759099197292592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 114362968211596) (lf 3473695) (lf 1080963973643681822)) (node (lf 797232803100295312) (lf 118211661586583) (lf 3539307) (lf 8855419035764380090414)))) (node (node (node (node (lf 1138823) (lf 1116991671688233012) (lf 1138823) (lf 1138823)) (lf 31339638464533) (lf 104576584816600607743361050) (lf 94567060045852)) (node (node (lf 918828891648401540) (lf 1144034160576036954) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094124061) (lf 7584194637) (lf 1144031962022789206)) (node (node (lf 17044376608787) (lf 828750302298963988) (lf 17044376608787) (lf 17044376608787)) (lf 11953832472922519257092) (lf 1040509) (lf 113256140750876)) (node (node (lf 11879653543) (lf 972881983854805054) (lf 11879653543) (lf 11879653543)) (lf 62128917192781) (lf 3375413) (lf 126450683084830))) (node (node (node (lf 1351813) (lf 9150666024534118629430) (lf 1351813) (lf 1351813)) (lf 846777897163456660) (lf 16980353243) (lf 126452763508764)) (node (node (lf 14026940559) (lf 9298276037806919712880) (lf 14026940559) (lf 14026940559)) (lf 139100906021037) (lf 1974385) (lf 1117024657037197319)) (node (node (lf 51131384569883) (lf 990879889018814486) (lf 51131384569883) (lf 51131384569883)) (lf 5436416069) (lf 3514795) (lf 126450683084828)) (node (lf 90673421238057828838834188) (lf 1728707) (lf 3342661) (lf 6862999537914772619308))) (node (node (node (lf 1187975) (lf 1135009369001033786) (lf 1187975) (lf 1187975)) (lf 855785096552431766) (lf 843875) (lf 1080958477629521964)) (node (node (lf 12013756563) (lf 855771899526365196) (lf 12013756563) (lf 12013756563)) (lf 8523341855) (lf 1720498) (lf 837764092583575580)) (node (node (lf 1319064) (lf 6936804518712649908250) (lf 1319064) (lf 1319064)) (lf 6107553867) (lf 3227925) (lf 1080959575597105182)) (node (lf 105015240155279) (lf 120960776175764) (lf 3539291) (lf 810743596881182766))) (node (node (node (lf 1006739467) (lf 9372026965513663807564) (lf 1006739467) (lf 1006739467)) (lf 94905178124558541550665754) (lf 62129454243941) (lf 1080963975053443126)) (node (node (lf 963870385950048390) (lf 792721504877281294) (lf 963870385950048390) (lf 963870385950048390)) (lf 139650796044462) (lf 136904768684216) (lf 100062001020956)) (node (node (lf 8412526037914533249156) (lf 972874287273410608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1504246261309063238) (lf 3227941) (lf 1080966172666970142)) (node (lf 1080961229026295952) (lf 66526963769431) (lf 3482023) (lf 1144009971320225838)))) (node (node (node (node (lf 1335435) (lf 837769592691966006) (lf 1335435) (lf 1335435)) (lf 101716973740197) (lf 14698569883) (lf 98965106622492)) (node (node (lf 783705509597364358) (lf 1080990361923141728) (lf 783705509597364358) (lf 783705509597364358)) (lf 33539064438813) (lf 8389501005) (lf 125353251864672)) (node (node (lf 50031738740763) (lf 972865490375082004) (lf 50031738740763) (lf 50031738740763)) (lf 1630279) (lf 1040481) (lf 981902372551442460)) (node (node (lf 12416524453) (lf 936857584882286662) (lf 12416524453) (lf 12416524453)) (lf 132505178595473) (lf 3522871) (lf 139646433230878))) (node (node (node (lf 188423) (lf 918836585008037946) (lf 188423) (lf 188423)) (lf 31339772698647) (lf 17114554583) (lf 139646903238684)) (node (node (lf 11879587985) (lf 936845486160740400) (lf 11879587985) (lf 11879587985)) (lf 138551150198956) (lf 13577312604388730732592) (lf 1144046255808168048)) (node (node (lf 51131384569869) (lf 7674701301061115166742) (lf 51131384569869) (lf 51131384569869)) (lf 7047094345) (lf 3260681) (lf 139646433230876)) (node (lf 103365905588388) (lf 14564352197) (lf 3490127) (lf 8855355984270085161004))) (node (node (node (lf 1187973) (lf 9372026955618059157562) (lf 1187973) (lf 1187973)) (lf 66524279136309) (lf 128108474179749) (lf 95666437881902)) (node (node (lf 10182836929063844724740) (lf 6493992581253686394892) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 34638576082975) (lf 8523800679) (lf 1144008871808172060)) (node (node (lf 1335331) (lf 747687708834709540) (lf 1335331) (lf 1335331)) (lf 44535388872717) (lf 3227927) (lf 1080962874132037662)) (node (lf 3288719405) (lf 12618104419557713690646) (lf 3457381) (lf 8855274920576303972398))) (node (node (node (lf 10403045515) (lf 1135020364117311566) (lf 10403045515) (lf 10403045515)) (lf 105016045559987) (lf 136904835916005) (lf 981886982408585274)) (node (node (lf 5972893719) (lf 891800696679612430) (lf 5972893719) (lf 5972893719)) (lf 516145) (lf 1007707) (lf 1144014369366392860)) (node (node (lf 56628540203047) (lf 855785095008075832) (lf 56628540203047) (lf 56628540203047)) (lf 14027448519) (lf 3211559) (lf 927853678659469342)) (node (lf 3959857203) (lf 12691900407449987383320) (lf 3219847) (lf 819754094670823476)))) (node (node (node (node (lf 1597603) (lf 8855364996966898057270) (lf 1597603) (lf 1597603)) (lf 99517816152213) (lf 68725987057755) (lf 102263641554972)) (node (node (lf 927837190347636870) (lf 1117024657037197408) (lf 927837190347636870) (lf 927837190347636870)) (lf 8389107765) (lf 1974479) (lf 138547391594592)) (node (node (lf 119859250946194) (lf 747685509140365334) (lf 119859250946194) (lf 119859250946194)) (lf 8486430125394151096454) (lf 8389533793) (lf 1135024762163740700)) (node (node (lf 15637881001) (lf 7305739405685070168100) (lf 15637881001) (lf 15637881001)) (lf 1080978823360118928) (lf 3473723) (lf 1135039055815114782))) (node (node (node (lf 1368199) (lf 963872581281824826) (lf 1368199) (lf 1368199)) (lf 105015777091763) (lf 14631485646) (lf 131950455947294)) (node (node (lf 1543675923) (lf 7010438364923710062604) (lf 1543675923) (lf 1543675923)) (lf 4228341807) (lf 132506789224625) (lf 95660598870044)) (node (node (lf 34636696870935) (lf 846764701211131930) (lf 34636696870935) (lf 34636696870935)) (lf 14564270279) (lf 3244301) (lf 1144046255204073500)) (node (lf 846773498580074636) (lf 14161584277) (lf 3473751) (lf 8855419034664868462636))) (node (node (node (lf 1253521) (lf 8855401037858544992332) (lf 1253521) (lf 1253521)) (lf 833265998702641304) (lf 1892455) (lf 1080959577141149742)) (node (node (lf 47830836387863) (lf 7674638245168773726220) (lf 47830836387863) (lf 47830836387863)) (lf 69823216672799) (lf 7986667575) (lf 1144009971319816220)) (node (node (lf 1351717) (lf 855774099891798052) (lf 1351717) (lf 1351717)) (lf 114912724033677) (lf 3490077) (lf 927841584031383582)) (node (lf 7583703087) (lf 14564384967) (lf 3539303) (lf 918829987938271278))) (node (node (node (lf 80999653353768227677749252) (lf 1080981565830070358) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 104466222637234) (lf 8855486620552901755048) (lf 1144016568860000314)) (node (node (lf 14563877015) (lf 7305766415188206534670) (lf 14563877015) (lf 14563877015)) (lf 466993) (lf 2072796) (lf 1116994970222805020)) (node (node (lf 8486285992611741450374) (lf 1044936279357980728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14027448463) (lf 3457325) (lf 113256140750878)) (node (lf 12148170915) (lf 136903762043033) (lf 3383707) (lf 918833286473154612))))))
set_option maxRecDepth 524288 in
private def p15613 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf7c202482f8a2e20ca305c43309fd18060ce847e87ab20941ea85ff8a4e20ba1eaca1d07a917ee08985f5869610322f8c1a504e917be056809c8a5b0c1419043d58a5a03841ea882f0a4e20921eac4ed09d611b441683ed104213fc2f783d5063212a440f45ef874e10bc41140e18bde20ca06fc0df01c2001c29a45ef8a2e20922f4c4f513b9179e21189bc8b9b0b1c2e645e189f227fa103c20713b10f5622783d48baf0d2c4df45d585a627f22e8c4db13e1172627c89b88b5f13e42eb45ad89ee17fa0c3c027030d118e01e89d484e313e4138430f889e118a0b3c02702cd05a6013816882cb009c0b240e580520c3a041c023010501fe011807e8103008c04040858046021206bc03701c9025601280d6806b00d404a417b807205ea0bec03902f905e601c817881b3009406c40d5804a03522bec5fb0af915c62f485708a8317a42a045498bd215222bcc5f10af1153e2f8854e8b2f16b42cb45838b5a160a2b5c5ad0ad515862d685608ad317542b4455f8baa157a2d2c5ef0bc116362d285ae8aeb17442c645738ba215ca2abc5d10c15001e2fa80068a7317d42ba448d8bce1232026c539009914d629a804c85b30b6427a8115034a155a2d1c5a30b5a182428344fd85b6045c13784cb09ea09c424584c50a0e18042fd85c9082109b627c826c84eb13e413a426f89f209ba139c4f904e513ce27984fc8a0f13d4283440d89ee1032208c4f70821102627b8408881713dc2054a07807a281a063c041018d271e01689c6939700b44e5417f807e05fa0c0c03f03010c860208320863f010418f431d80820c72191c041064505b6017816c811b00ac046408b8056022a06dc02d01b5026e01d809a813f00ec04f40e9807a03a2075c03d01d503be01e80ee81db00f4076409d8076027204bc03b012d026601d8098811f00ac04740e7807a039a0b5c02f02d505be017816e862b00c418a4a29822e121c4d8452d9062148c41240078a5a001a3e5c415023d1eb63e581df03c21eb23e5c7f303ae1f2a513c321060e133a45ec8bd1206049448e4a25930611244c2499f92ea0bfc4b4499d84aa07d40b1899f08c22672511c47b09d1288624a81630355287e1a4838506e128761fc84ec94370eac1e54a198212055250bc0ff01fa13b21ffc3ff07d5285627484eb0216097a1ddc3bb099d282e1d684ce93b3276400d80c902fe0942501c8cf122604cc4c849d9807a00fc12848fd929624bc09e88fc9247003c008811c921b10042744465889e13740bb846492170f7427648f19416143c505849d140515fe2f7857e845b00b4017822c918f24ec48681251191178e0d289d88baf06942f145b59272231c092890a8b23095449188f1027a24f2269c5ef0b69115616682c30ca908464668125127d07d60b18495089a134c14d81f504aa115410885d70bde1642509c1a3051a27620f2c02b005e07940dc4a118b0e167a507c02d005e07ec12e822a839f073c1434a0d80ae016c0f34a0b940a127435d45f3873e169a2edc5db0be616ca2fbc47b08b117062e085558bea15522a6c5f70a99282619883f6940f03fc07345938be6164a2a2c5f50a89277626b83eb062e141c2c5846287ab136c1ea89dd08c516ee2dd853d8bee14f2502c5170d3d280e29186a29403143c29186a48a6f013429b85c48adf17c42b74121821601aa08fc121002a047a4ffc2710b7a10420c3c18702c927f627b81f9022e26e420585bd8b4616b42e7456593fa0dcc22483d7029216f42f9856493fb16d42f78567029108f626f823c93f717cc2de45b78baa16da4dfc4f9022a108c4df49f98b5a168a2eec5ef0bb927de0eb81c693b313e415e89d8881f13e4160811713e609bc245840e93eb13e408b840c93e70b044d849df889e277a11ec0e3047927c618c846293df066c13449ed868601aa4f5c3ad085a10622ffc3a70811179629b804c8bc3179424645cd81c6024c0a445c78bfe171a1d7c06300ce05320f6c3af076200820f4c1ed00c207a2233c44f08cd06360c9818d08b514ce29985e1091914be29785cc93d317ec2e449e7803a04722c5c9e30c0514c6298858a93cb0be411d49e38be6176a4f0c1a50389098e131848c93bf0c6423349dd8bba17bc2df49db816607ba2abc5570a0d27660fc826c93af10bc27f45878bde161a302c5870bde18124eac09f013a005402f80e88a6f17a429b40c7860a0c7a05bc0b702a9031606380c5099d274e0fe827e93a307ec12549cf805a040c035432d93160cb44c94957830a061c4ab49cd807e064403549cb8186036a4e4c2e909560bb24e3c0c30206036a4e2c33d06ee0e824e1c041068201aa4cdc4b3096a266a2fcc1b50111166e13c811a8b3302c40a54089805602220a9c10702a513062cd85fb0ac5121e27985990b4214cc29785f90b9a102c20684c1090e13f24e0c2d70126051a4dec4f9069604544de85330b32171c4dfc273081f132c20749bd8aba04ea1cfc5ff0b310e661cc8063073d06be24c81ae8aaf26d4138422d83fa08b22a3c5570be2151a4ddc4f505b6044414b81a304e116ae29885aa9373045c13a49b781c605124dac601136717ec2cd41af80fa06ba2f1c1f704d9098e2fd85e284c3098c0328260936313dc08b8270935f0a840a8c07d0275053e0a7805f02a126b61a4831906dd26ae02f806503e1) (q (ReplayFast.packedGroup 6 0xb5c0d289c1098209c2083c107085e130a405c5170e7d130e261880b0a1e28ba2e0c2030b81202e2618a588fa302c404745a381560272083c1070986168a2b5c2e10a0d130e261842f0ad516a609e88f48ad7041c2618191029e038416387270866218c3e888050f7e126403e84ab0f7e1f9c0f481d7034225a40d6856b0afa16a23e8c2890a01159e04988f48987053c3e88437082a296c07082c7098621fc0718509124e03bc1058a0a89871f4420a84370872148c43d88870986159c269842d095621b450f87f28fa3041c44987ab8a4622222fdc5170a4e22c22d1c8890a2e22522b5c289055a0abc40587bf04aa208a2a3c4d90a0d130e52d80e10b9a12ac3f9428184060b9414043d38a82154213ac1f7051609ba083c10713fe106c51c843307a6216452885fb0f56130c26585a304e90f4e0838a3913fe053c203811f0836173c2b0856b13f20f4c220844307a20eac1b687ab14be151c176893f099e08fc17d893c8f570b3c16088568a8f0a2451c8a5f028e05144fe82ed05de04e409d8231038202fc07980a100de035c2a3803487a7041c51a89ff020e28e4203811f029e173c4fc85010512171c2e9856b0ac210cc20d814513fa04ec1e9882d13e609bc0d281f709561eac15887d087a7212c41c8a3d08762104522894908920f4c4a383771289291620d83ed0782112c1ab8942947b212c1cc883d128d28d616582c109561f5a4fec2890dfa27f413782b103ee1b924fec6fd105a1b4a437c05f03dd1706171828687e717944fe42078b820fca083c207080e11040838865840629023e6c5c70ab9041e10389ff083628d414482af0866041c2fd87cd0226145c39847cd881a145c1a58864820f173c2b080e1058e101c22184410f9a228c0838513113d1f3628b873f10de05443e64a358a0227fa3dcc5130a2e227a103c4070f72064617282030956128c2548287087e133c1f2824b04a2064410349fd8b8a0fca3dcc9ff0f7221640898731029e0384163841b08661c2c52885ad074a1c6c21d871107320e144c684cf04ee140242cc41b086628d23dcc7b9022612a439885cb09a627fc38884ab0dba287c219870a8f73173c2b5856101c20b1c4ff814501c61ee421d871b083610cc42f89af0f7a201615785008f7327fc203843f01c2106c2558a450f72149c51e47b981c2106c2558a45029e0b1c4fe8711086629041fc839910b207f44d788050f720a741578a2493fb038420d84ab148a27f42198a4107321f841c2894704fa263251dc11314ad16ee2dd8082946303240744207840e05fc00b811c93ff28c44ff8a2f94ba22ca4ffca31145e28ec20d840b13fe2932518ca3114c3143c51b4a31945e106c2918731022628c2517ca5d145d297e203814f1472047c4a04a5d8a1e145c4504a2f94b228bc2e789f90956297c42a87f3034a29744f94a5f8b9e27e4291884b0fd20a440d289f2907b20f41c2883894bb0a3c39e4a2f880e28bc519c4a9087d28be519810d02261cf45178a5b84060b941434a3389560eac21d8a531465296651b88b294af0b2c4fe4a558a46212a519c41b01c228bc43d8a330fe5294e10184ce94a3102c204811306961c2a2fdc86f0bf61cfa527c2990e750a5614a85ae949b106c51a840d08660d3c43d4205840a05fa2e4c2d7034a1722525c25d09d929261de84ce945f28bc51bc523114520064008385100928d651b840d087628d2523c52310fd29164398a330fd1290e13d84ce945f038420d82c7145e044c2918730945f28c42558a2e9463102c20683a7069e148c5184a2f8b9e15ac29187e91466051443980e3145d29061d584ce947f0d2c4fa4275881a122c1a58275107128f63f888790e760b7408989fc81cb13440724a3b82261cf218dc0fb01cd041e1fc84e908da28741d5831b112e113c2f483e9020d14360fe82808a17143428d850b114528e608b81130df91436458850d113d28de206840b06960e9c42f4a35869e0d2c42c4a3385ba27f2518c873145f10ec43f4a2d8126071a50fc093143d0dc61a7809306e128ae0fc826e93ff0e9c21d888693fb0d3c049840d028e26fe2b585ce935b0184032814c9333017c1d1482f822209ba416c28d1043068c13845ff83fa133a2c6c55f027503860708825094620ba18dc31b075628741fc810682a31074089815089e705740b543fd860a0c72154c0c50432036a083c4cf07d6032c3d940e5855213ca026c0e50b1a0132070c0e1104a17fc1fe84a9020d207e03b8096903b0d1c2764107905a20844128107089e207c21f85231062275440e8385135a16cc4f185d108da24321fec8250bfe041c034806700c619bc1fe84e913860d0c1d583cb07d60304073499781921ece07e80e68bc3040c06d43d585b6168c27e4107904a26641ea85e100be20941d0881f0216040c07e8107105a26fc410832306321ecc4cb49bf87560f2c06383ea8bc326fc2f049f1928a0f4c4a449bf904a2666254882e9047075c1804819855a14022f0c5e1137d1ece22489988ecf01dc04f45e1904a17fc41283d50a4620c41fc84e9033e14044118289103e1d9c1a7825f055a08541588819099e1ecc160811703460e942f04823904610dc41749dd818a036a4ecc077013116b620e834b0b59275621884fe937f10fc412852313ae20c24dec385135926e6057809c9067) (ReplayFast.packedGroup 6 0x115c1828a03099e03640ae855102da00842a081a700da01fa022c00112be0664041898f008a26241db8457099e01c60ae816e808b00044af8199021600bc4e18043122601ec197898d015e23d400f816b034e0fa40378083131e042c024804700fe14fc2a7817c803f01bc021800112be01ec041898f008e012c192801f02ae056c0ae8965099e070c1da83db1322280c190835b08be02041df817a808700044af8083131e042c002c3b9018a133c10f80da8003020c4c7800512260f4c0b28989000206a40af8005122603ac0c9896502b2020c4c7804700960f0c4c8835b010a14fc29d856f030e059c106830b0216011402180db139602f4003807112810596002891301060f144c740eb805a020c4c7810b1386262c19383c51311001603d8083131e034c0028a0301d60f044c440eb800a01ec06983e8800b00040af81a9021603ac001816513160c9c4c48823007a00ec49388f5017e01bc19c40038092011c001800502f105960af8001021601040d480eb10462624192806b0016020c4c7804902ca15440bec0d5017e249c1f180e882cb011c02585410ae20214186816681d701240258193033e25944bb8159041e03642a981648003057c0d4807b0106263c024804700960c944c9832d0666262418283c50782244c50180eb0a7e01fc042800100060d4c06a83150aa211442b8816681d701ec041898f066626241e083c51406244c018810b0092012c192854f0af2035406c80bd0002001405f820f06ba249c4bb847307c627340758965046205f20afc1a902be264c1968337066626344c480af11ea01bc1828083131e0c941e2833906ba244c05f8451124e0c541f1839507f9057e0d4837713120cbc4c680af11ea078c234843d13120cbc4c683271316057c041898f00960c940b3815912ca11ac22e839688d30ddc4c4832f131a02bc47a8327131606a4041898f064a1144186839708be11ac4b2815907cd10f6037807b008e15bc29f807f07d310f450141e386ee2624197898d015e23d403781a9008e078c2b7853f07d201fa0f1c06106ee2624197898d015e23d40f18005064e262c0d48083131e012c192816708a20c341cb845f08d60f9c4b2439780c211fc240839707f20c8a0f1c06f064e262c0d48083131e011c025832507d201fc29f85430a7615bc2ba854508d2059c0ab815912ca11ac0bf81c1006a078c1b684af06460fe42414469864e262c02380450086012c19284510616001c0ab815912ca11ac0bf847f038212bc0f143e98106263c1e9c10b07860ee44c88137025a26044a089cb043a133a1bbc1a906ee000403788f5015e26341cec07b0106263c0248047078a0f044898a03132203541ac85510a8202121bbc061035201ec041898f0216012402383c5076e0f0419c8913140602fc03f89270a7e153c06c820d041e25dc273826504830904267435d80f6020c4c7804700960f141e083391406001403f81670ae6150a19cc07b0106263c0248047078a0f044898a0302f301fc1e980d481070cd4195898d1316020c05788f502f20ddc1ce4179866a2634041833113120cac4c583050672264c192839502f1020e1ae892706622624195898b060a010419a898d0672264c08583251046064c0cc819f033a25944af897712d6056411b83e906a60d7c46781a9010623d41bd817988d20c7a041c0470096070c037808302f10fa6182883906290e7619c899306622624195898b060a0c9418a845712be114419a898d00960c7c1ce845f08d602d405c8965119e25ac0ac81c307d10d761928335131a0cac4c5833113120c141ae43e9835205ec2b6816687cf011c02581c300de05ec041c083077f14f42bb435d86ee0fa418e410b864a042c4c7833113120cac4c58305066a263402f833913260f9c23a835d077e01440328377074212fc42b89cf07910f9e085898f06622624195898b066a26341928377018d0efe085898f06622624195898b060a0cd44c683391326017c19283bf08ea0eac29643bf8216263c1988989077e042c4c7833113120cd44c6835d07ce249c195898b0672264c02f8325122602fc24288f506f6218a1f3c4cd0216263c19889890656262c19c899301fa0f9c066852d08d609240774475874611d418a48b194060d7c44ac0750115218e182831d07560f241ae839d062920e61bb839d863e11d41ce41698092012c0b4855301b115b629c856c8aa715cc2a9410b87f6042c4c6832f13120ca44c5852d094a20e2085c83902160ddc196448592260124023835306be233c501806f01aa0f4c040410b880620e4085805f00ca0c9443183a3090a0c4c4c4832706ee262a41cc3fb021625dc02f83251162263441c8989066622544c94839864a0fec458898d13da0fec458898d064a0ff4196810b12ee01941898403107212124f6c05f073522c61928329065e262c1fe8988912b20e41d0486392ee20e625f8838806b01bc01a4859880a139c17f8976887b0cbc4c68331131e0c9c4c5832507be0ddc1918859073210b4251843c90b30c9c4c58325065e26341bb8331131e0f7c191885900be128c1cd842d08792166192833306620c9c4c9898f13160f7c19184790809215e4bb883985fe25aa416c07301520262411c03113d90a8e3da82a3109d071e0d281c68a5b0cec29646cf85160a6c14e86ce8987))) (q (q (ReplayFast.packedGroup 6 0x119c2df4007800e029a285c4e10a32142a2fdc1a50bf5181615985008ad728b4302856a8bf70d24299416985ae024c480406982d601a40b445d78bae1ffa199c2c3066517a615885008bc304442a045d7901a0e1c40145d1887a10622dec21b099d16ee2de840a8b4b15e43e081d70fd116362d287f9053e213a151c58d05451696148828b1021163e289851d11511636148828d0f89161e28e88a08b070a2c14786e289870444261439387260da21b3c39306cd15e60f081df0f5115de088893e8adb0ab42b64575826223022b9c20305ca0abc13f45718b06173a2b7c031005e11722b6c2e713a50bce12d82f28aa7113c1a785a48aa3128417841ad8342075c0d644c9822204ea244c489099209b22a7c11702221caa2a2c74903ae1d3a09cc1130271150e08a8541857e0694138453f8766133a29ec1150f1514ee00c801d023514e629c8773057e1d4229cc2c105961f620d6c07d093206b229bc06500be079a29ac2cb0a5b25044898125119d14460988133130d1296093893c850b07f4155828489270aac4e9448d85ce0a0a242c2e7050d11d6059808e817b0b8c05e44738032279a235c07313b202bc1b44469899a09ec20c41698906116a034c16900d20d0c234418d831a05fa234c16b08b5099e133822a82d311740b4816a88cf1774233445f869612342d289f90b96175a228c58d0b4110f603a808c87fb161c2ca43e98536075c0d08a20835f124c226816303420a9c299857b035d0e5e04983970a0d0f9e0ec81a1017606b21f1c1f7052620ba06fc03701bd0f6e22785e887a7148453040a9855a140a01ac0a1006901ce03980a8877f0cec1fe40c78676031a1dbc2e5017909261008248876314bc206412183360482053c335014e14d205ac0b5011d084e145821281a302cc068439d815a207a124c1ff0041084e0fb835b0492084a021c06300850e6e28888a0872f051c2b48606872b0a4c13741098162034603a8088810f021c03c40cf81a2033a04cc37f015e0262051c109014505be22c816e87230eb420c40e980da03a21bcc23f099d0dde321864100d50d66036835886c7088c2f0435f8446271a1aec3e106b9035601280d486bb03fc51840a981520222051c02b016201aa037c32f01460d5c03785bb07210d6e14582bf0b5d0d6607f83e101d103361f280cd01d10ce61d583f907950cce41582bd10a103562f2855101a90cb60548073012d0ca62198314864b04040aa4321801e013c045430d866214dc504430b80c2017c13440fb81f6030406d42f384b21fda124c39f0b1d091e0cc81b8842f14a436342078a52202a0f1c6150c2e01aa0cfc6110c2601aa0c7c5290bf5062628a8730830f067c12f417d8b9e27e4137417b8a2a229a0bcc25f04d208c4270820701ad05a622e819908b1059e1c7838b0fb9059608289ca82bf0f2c1b183c882bb113c2e8415b887e12a422040eb8db603ac28b86de82b3050c47940eb81d6127436e4157899a105c143410b92da2634179897a81eb03f407640eb8a521b6a06cc17f049102f6101827e817714cc2bd40b98bc213b204dc343062902160fd84ce81070eac202408184ba274203fc247099d01b606680cb099d012e03980a9105a12b404b4049817e0252023c0b90745010e02f8404804f02d41d0401f80ca21ba001c189004e00dc07a85e48003011c024810b0106263c000896b000602e405680b3131a23d44678329065e01bc4c58989078a0f044898a031322007c1ac80810a7e153c06a80bd017e03a44934003800225ac001898906660c9c19789931316263425f89c4800700044b5810b0062000c4c68329066e262c4c9819d1385000e018800112d6020c4c7810b064a010c001819d097e01ac01e803b124e23d41e28913017e12141d14003865a02141a9800112d60c94018810b008201ac0ca895f031e25940ac819b12ee000c46789930086020c4c78049008e012c1e2891300fe083c0b480d908e6152c2a885390a8205ec04081c100da01bc47a837b01350216000896b064a00c4085804100d606544af818f12ca05640cd8977060a010c041898f062a0f14228891300fe0212021c0830782263a000c04313160ca44c68001119e0c9c4c4835f016a000c19284b907450216107816880ff244c4c888b102522502021c083131e0004467800302160c941ef885880070c944c9832d066e0ccc4c68989016a0d7c1bc839a8003010c000895f005e075408583250006006c00880bd00fe0664035808511ea02bc4c6832f1312115c1ce81a702d902160088325005e042c0cc806b017a007403d8083131e024405d808513160c9c4c483c108ae121418a40858762020c4c7810b064a007c04240cf819e133a042c19900360074190840508ee133c100816e8007000c03fc32d13260ccc4c48325003e011629684a507f9007e04183df131d000e000895f0332020c4c7800313160c9c4c483b708ae133c0ae808502dd000e000895f0216010c041898f064a0114106807f1312000c00f80eb099d007e02084cd07b6289c23b8404800700044af8199021600bc4e1832f131a02bc47a801f0086244c03d8083131e0c941cb816d08be11ac0d3896501d6133c1da899114060d6c00183e681d700044af80858436085c4c082f912ed01fe0208199122600bc03d8083131e012402383c1076e) (ReplayFast.packedGroup 6 0x1f44039808f00be1e74083843d11fa033420c418f81521cec0ba87c900fa109c00388530f3a053c08388d482eb001c4298805054d05ce14b807d08a20b9a003c0a9000e063a06fc23d07fa0722003c23b000e16842b4879d03b2224421c8879038a2702003c007094622aa003c79d05ae06940ec889101521ab421c887901260e740b98175076e221400384db063216fc269837306ea0e241c68351069a037c2b240078f3a0764448843910f2069416b839d02e605d42358589145a024c054844f09f21abc356888509b60c6400385b104e221ac1a48263092e275c45742718f3a0b5c0d281d9112227ac305810d115e293c138400786e60dd41c4838d06a20d3406f83d907ae0ea41f8800688d71e740ec8891087221e404980a90d5a15a42db83b7110a0c641b9837507120e341a8834d01be05221dbc1d9086e22421cec79d03b2224421c8879012607242c289e3051a10dc442439583ee0e52173c29710410766054818f03b208ee25587f083b302a411d82e710a620143e481d90e760d2c3ec81130f390b9e054873b0842045414785410b42121c29788af081a0d2c0ec42a7815208ee29188ae83b3182c43541c582221cea099c1a5026502a60ec888b0152275c452413381a20bfc11d40a9815207143f540a98f2602a442687330222076409985690ee61b9c4e08874851b136c4ef428589ba08ea0ecc1d9114a04cc29780a9109a1e4c08b874509fd07663c980a9109a04cc2978751022e0a44243840e82f70b041f141338152213439981d9114a05ec2d085e9101e07dc4eb888b02660e520ecc733015221342d08291038a1fac2f08792838b13ec255864282f716843e180a9109a05ec3f584ab114e1ccc4dd879282f71684054884d051a16242c081a3057e075c2a0817b0c861ccc08a817911162754433417b815221343c98117145a1d3a099c2c10f25034616885e302ee28440e240a981a2209c054880f04aa0984099814f0be20a143e1897705ce1fac0eb81d912cd02a6099814f01a2209c3c980a9050a1f0c0fe84850e661fac0eb817b1276076624e81e882f70a143e181d7034217c4089888b087221d451684370b1217344404133876e04cc3d8880e8267229c06888270a2a227c106826104aa053c2f8855112ed034614287c3015217043f581d70be2053c068889f03d225ac172817a8233127c221410986961f62068c793050a1f0c05485c10fd6075c0d082030be20a1c17288a70936127c44c887509ae15aa054c2850f861e4c39980d104f2053c15080a9104e0b8c08440a981a208c405488a705e21454250889e815302a44458733050a1f0c150814f01a209e408c82e7026503460ec88a70152222c39987930be20a143e1814f0542260428788a5055a03441538431093e128423588750ace1faa153c733029e17c414287c310ce10f403e88ce83b3127415382850f86227c3f581d90be2053c0f4896a854f227c068856d0dc50346054888b0e660a143e1880f054e227c2f8814f03c226044b582b901a226ac46789cb00fa280c218886682671f0c3f581d7104e1e4c4b48537073a039c47989250126124a054c7dd114e0a143e18733054202a413c82e70f26053c084c7eb03ae25a40f4839d11e6024c24f887481531e2c45287330fba229c2f882850f86127444f81e10ffa106c054850104f612ac0f487ff123604cc4b5810911b51ffe40789c701f626941258255104d1ff614287c30f1622943ee88a7093a227c0f087330be21ff43ff80a9134e03444d589cb029e280a3ffc78b086622923fec2850f861f74453849d113e078439985f110ce10f403e88db095607a23c5c7dd0f16229a3fbc3a7084a102a3eec7330a0a043432187f706961f723fbc5050c860a143e187d90fbb182c43345f18be2229c16787928fb3108c20687cd135d1ec615686428be317c416587928857064c12740e58856125c0724285850a0abc45286430f17148424e889e8b9b15a42e64285850a0ede2808642850b0edc4138285101e098412a8733053a053c4ba472b829e2442142c2850bd21cac452449390ea038c21d8880850b1274453849b1132135c24f887509421fac24982bb050a04341cb87928ee713ec3214751884a1cca3a2c41b081a0d2c21988668be312ac3f5426780b600bc016805904cd158e0f0874488230b5c08b834f1382158c4f489b30822132c2f8434186820c7a2fdc4f90bf51d3e445843910e9029e05383d88e57148444f46e78872222a371c521114901de03b811a8dbf287424f843e8dbb0fe421f46d789a60dd2036c06d01cd190e27188a50a1e229a320c20b050d185e00a805f01b515861a58115084e10342e785610275119627184650c82144c2c785270c16275c3e38869111e284c08a86168c83144c293873688cb0af428985270a4a17a42c188a309421fbc232849b1139185e03e842308a117d621185f48b1f0a3c14686d681ab02fc06a44e38a4e163a0bcc2a1035903de07b817889ab0a4c14b87b088cb13542f1823b0b3e138c232423b83f208ec2f1461583f20b4c417426d834a09b228cc28f0a31184e147828b0dcd0c561828314872b04541ca4611871e1ff22cec42f0a05164e06383ea8a33045451544658bba1192285c1150f09119e06580ee8737142c1cd88a8847705dc2ce85930475006e00d811a814f)) (q (ReplayFast.packedGroup 6 0x145c34e413387560fe41e44121828624aa07ec041007a0ecc1f540cd808200f41fc83ea80db03f4066824100d904761c185ee81a307ec5204097813a12841d0408380ea105408e405d80c60184241405b861e176c1b74059849e081412540578556089a026c0fd00d900c61c78387107500be2e3839f081d00b6004806b02420674275402b88f6116a014c02906ae0cbc026400d8126038c474400b82862482004c00d0012002c35885290d3d0036290800b0a461a6a005c8f100131404006805900ae00bc0aa808305622834156802b0016002432a86490c3a075c01688c9024601f41338674801b04cc251800d026615bc02d805d04e500360178083051204cc251849d001a283c2758253006219bc32e86a9057a0a12018c02f0266020c1588a0d093a128c02c805702aa15bc01880970cb2196c2378972812f04cc25180970a521a6204bc02f056206b4099849d05120034507803101a214a433640318106025a006c133005e020c1588a0d093a003402d84a302fe0ab400580090a6e048c01840978636077c32240318012020c02b809700b2055412b8031022e04443124031810624e4475893b072e070c32b402f826600c4159808300ae00ac017805b093a079206cc525072e02a2018c05b00b208b4134813301060034018820305ca128c06c403180b2015c0aa8083055e283402d822d04d215bc015802f00620174128848109ba25fc4b3895b119625e40d4845302c509462518132845b04cc251822d026615bc02d805d04a20b9450a8273893a11fa128c00d00b6020c0bf81330ade017424e847f09d228541ac820304a100b6016802b118d095e31d85290c7908b602d808300ae04cc015802f093a07bc22841ad810606940d18644826704cc35181ad0a4e1ae20d6c1330d46020c330802d006214dc30583390d2a1a2434785ad0b9615fc12b866b0bd208b4328867f0c6e163c0d64257826614dc34a860b0d121a8c018802d06721a3c2d685cf13f2172c2bf856f0d4e020c330835b07d219fc4028650835f0de426782151429067e27b845e8267067c12b813304e615bc28b850509ea020c01680310a020a241a886570c5214dc19c86910d1a0d2c26c82d9035e19e4402864a84af144c13241338a26145c054813306ea09cc28285e906a504ce16682730ade1414041802b034e28340cf81330cb218b433381d704ad067e13985170c161a12099c517010604cc1758083034e283428b802b005e235c03e86288267067c166833b02650b361398083059a115411686528677020c28b82eb83ae195a0cfc515067504ce04181a7141a09cc282805900ae00ac02d805d0266067c329825780fa206450782eb11b504ce13985010512126c02c805700b6017412b81e30c5e206450784d70c3a04cc30c4257834212542268083034e283427a802b006205e403e857b11ba14cc1aa845311be12e447041e583de06e20b1c56f0c99042623c849309d5020e12b80830a0a00b4018810906720d342b7860b0a6e0d4428b85150cda1a3434286910d360e9c1a581e506ea18a403e842302c610241a985cf103227e45098678869b020c139c50f1409058e02c802b005e016c106816304aa097c46c41098106042428782728213020c28a82570a6e182c5078083067607941ba85010566170408685170d0a1a4408486288677145c34d427384e623c435842738a2a020a06ac03701a9099e015803108620daa12bc08304ae099628b80a884af144c041c4ab0a7a1ae404185250d69020e255853d04ae1a241a68059005a00c402e843301060f3a12bc4ab07e214f435c805900b609cc33982670cd6099412b833a84e712ac2b786a70a361a54351841d06960fc40f2853d0d720164015805b00ba121c2e789f904e60eac347840507de129c31b848107ae01f4471427380b200b4018805d0796101443286370cfe133c04284d5034604540f98272890f12ac206810d0b82121c33f451b895614dc28d86ba8a6f0eb401680310a6d146e25586a30a7a146c35c4541858e26da29ec4ab0d4614f429186ba8a7b00c401683390956150429e86948a8312ac20384408a7b0eb429bc42f0799138e48b88d3024a252226ec4dd0cd2095433844dd84b2096c331408381060f3224bc2910c25102e4a085a9124d0846108872a82fb05f42054493842a1402116c2ad0459121e08a863684cf1ae4339826708ca07f433f433b805600bc2b786a70c6e058c03e88d884eb0c042f98274862b0cec18a44858772133a0f8c4af03e111c622480a881ab03cc06a446b80a2053205ac36101690406080859888a306e415943fd858e0af43ba4325820202da055c0ab0649064e2a7853d0d9906060c9818087130f4c1c443f183ca19421ebc6ab08e21ae21dbc06300c211fa1d4c81d08fd0e7628980a8872f149c2948006871b190c28b84e30a4622d21c4c8a90a5222ca1bac5170c950d4e33585170cc90d4635385170d2d0d3635c851d0d750c6e0eb81e10cb90a9e1fc84e884e30f045114263937a176c0ae423b8cf608ec340849d0a5219f211dc5170cf507e60d089f683b3148c3cf41c9829e23d20e2c2e1072d063e07989068183030418d417583f20af426f8177051a17642ef89b30a62165c2f189e513c1001e003886b0c160a9a003c17506a6001c42981d9112202a439d8427031e) (ReplayFast.packedGroup 6 0xc6108833f0062059c16b8a02801b07cc3b3841508d20d641ba833f01d6003428f87150e3e1ce437a808385ba037a022c16f008e020c02380cf033a2434305816f00ea28cc1b28a0b008a0c6c0108209045906be03a827b0235020e0678082833b011c067816f1466105c505822d03fa294c44a80611429066e0d784ea82df053c0238a33082a13fc0b784eb008e28cc20a8a0b09fe09ec10a82b482df0d64059416d946610541b44143826a04a449f408788ae099a023c04713d628ca004c16d010e002209bc2ab026d03fe36782a10f5d02ce294838280d70bec4b3402d8166276c029802c801b1c3c36d86ef001a1c62023c31502de12bc200840300d6053c0a180470642067407f8389078605f419b4143829e01ac273816f095e0e241e1819b0872275c1cc8143095e0e640a7817d105a03fc1c7419b82de0e9a05bc379130d01ae2758403080205bc257838b008e066c035832107120f0c05b817d01fe0cde280843508720cfc15b83368433277410c8484871705bc257838907160e6421c83a78a0210d21c7c2b9066d0e2e0a7832e80b312ac02c4389872228ca0b7c31504ca05ba190c0b3064200b215cc2b904c50e1e0d98474857312d415b42639276248409e88ee82df05bc21c8a3282df10fc4eb83ad02de098a15bc92b11f204f44a34263857217fc15b416f8a1228cc1d689d7072203fc1e0816e83731d743af87650ec6098c3b0416f895e12a41cc84ab029e0e1c416809d013e17bc0dc8061002e0e240b784e7021620b40a7833f042214d40b34387829e042419b432f93360cba10dc21b09e50bae4c6892b027e251a09bc969119204dc4b84143867e050a16ac12f026e2302117c2eb019e008616a802082db05b41174353824e252a108c33b06a60e1c3bf40ff81fe03a20bec21102fa15d448343898b7a06e2132c485043a09920cec19d00d50e0e290873486f32354095894a86eb1484365436f845a0e421adc3c508ba0016082800486b30d641ad88bb026e24621adc1350a2223521acc8cd0a22244219fc4af050a0a341c5870486470cfc1914355824a2342132c10513b907b60a9875b05861daa0d8c265015100860f68020832b06540d884f3099d0d4e19d877886a312bc2eb838b0c2100e601c8037123d0d3e19f8832847308e44d48937046e268a11cc239126608cc4984239846a08e44d0434d827e24fa0f0c1e10e8d0be60ef8562828725b44bd82f913050426205810911d6050c48e43438686241a035c03b00d50d0e481813d11c90cee1c7838b0eed048609088f8866f14a4290879481ab0cdc06a412182422632197c96d096225ca18ec529109d0c6e29485210d410c56292852901510c3e0f081df0f4d0c161a18305062a11dc18f42ab895e0aaa184c1df0f490c1e257851507110aae3d6851f0af1059e257816705561f7a06bc0bf01ad0bae1df831d060e0f3216cc1e103be191a169c8d302562522166c21f099d09be364807d0e950996003838f0716216a0c0c8f3127e04f4492417d824e04ac45d417385fe24f2084c40b028204fc473402b8bd20bac16984f903f609940b986ef0e621b44084802b0346284c397872d0b3e12544eb87230aa6127c387417382e61b1c24e85170d9905ce13282d3059a08040fd81fd029e05f437886d31426168429785170e7e182c38581810e4e10e421b8399051a05cc077892a8303107451f417d85a60b340ff820103f607f40f98501021213fc1448215083613b42758a070302182c50e89d7023e09bc08b817d123a24f449c83a7046e1bb2137c46d0e0e1c5c3928263093e1c32132c1fb04ca1bbc29386f284cb07ec169826505b213fc20d850105120b340f983090636182c4eb830f022e09bc2d0852f081a0d2c29387088637149c362430f8a4e1c8a184c6d50346284c2d0852f06121c4c18789d70e510c3e1a789f50d910c2621c843b0e521c7436483a70ba9099616981fb0a0a0c2423282648613145c37742eb8436140216cc6f708ca1d02169c1fd05a61c0427f82d9085e1be216cc1fd05a61c0437d85290dfa149c37f8501042a101c36f42d586220082169c1fd0a461bea168c1c105d1037e0bb831901bd0b360fd82cd05a20b5416d82d30ded0b5636682d50d810b460fd82cd09560b4416b82d30db10b4635f82d10d810b360fd81fd0d861bac16e82df01d612ac381423d928e251422483df1291037e049823d01be165424586d685930f8c4da854684830d2c120417381c2038c3de884102e61c6a0c9c1930ee902b619a83f680d702b403542bd85261b14285876c85270a4c37d811310850a4e08881170e4505ce213811102e502e61e180b88483045414983b104810aae3f483870fc50a361c783850e210a163988709070e1c3a139c031107a212a018c031106e0e2c41a419f852e067a107c97712be083c489419f834612640cf416d83fe05b2134c14f1281099e24e84a3075213aa12bc067133109461fc80a8832f066c0cb81be849707840eb87e084930d2c21184088483045430385a104de132c0be84c50a0d07b60f68308845b01d408d4009801209220f6c00903d90086004802080d700240354227851a162c2a3417f8956128c0bf415385920ff202bc1fd00ad02c60588152819b0eac06642058206041427841e589220f9a0d6c28f0991058e15e851882ab)))) (q (q (ReplayFast.packedGroup 6 0x35c05740ff81ae015c00e814f015e06dc52d80fe836f035c28480ae81af127406b41b38ec60b143a6414384ee292208cc2090ea609643ac410b8a020e3207fc2610555035e1c6849f13ae110a02bc0d70a02010c20a801d04f6015c520843e80af015c25480ae81af091c02bc043082a0462021c4ff048e13fc1b3401d81ae091c02b8119003a0acc07f8365029e09b40db89eb071a02d4047843705f60c2c02182d506b6261202bc01d0566015c280824680af015c06bc01d0c09015e00e82b3029e0d940be80b7078603ec07f80d7068a042c4ee8067029e0b4c02b835105fa025c0c0413793020d3449240d7803a0acc0a7836502fa02dc1e182d301fe0e3421c89eb0216035a08ac1c71291015e09b81430151007602b801d0a01015e02b8119048d035e4ee81af06c1015e00e859d008b0e3400fc49d048d00761b48045003e0f0c07d82b5077a0454221843f13ba0fac033801d0956027402b401d803a128c18f4057803e03ec02283c301ae0da415a8433022a042c21f83bd07d60f1c02b411589520dba085c10313b9035e1b58045003e0ad4219825713b9027e4eb811880af0c5c21f8365029e015c04f8527022a08f204fc14f057a02a406b8779118625ec1ab895080af0adc02b8111057a044c293884680af24f41ad8948803f007c02282b506d610cc04f842f009606cc1b784a30952142421f8365029e015c1a5806d021606c4166839704b60af449e410b829e042a02bc05707c204241cb879086df0dac057401f829e0d941b580af06de12ac284801f13de0aaa1b7c14f06ca0dac0578509052d0dae08c836993ae0ad21b2c7cb06ca0da4281824686d30d943e5850306cf12741c64365856a1f2c11c436193060d6c4ba42fd85a628940e3844905f90d7e0be841506b10d761ad8030813f0df41b08398813b027c30b809c86b71394238421184221e42136c9eb04d90d56061822c822b04543b8435380ae001203ec76f0f0e1d2403e877a85a70b4c4c2426f84de1df43b885610f110d161a2843486a302a415e84e5129d046624e811884df09bc3be434b887e0eac2c98a1a822b04543c4434782260444422434586ce0f1c1c9433f92de11244b6433b8756182c19c830507fd057e0af8434866307a4013412982520bce1cb82f285ab0b544ba40af872e02ba00ec019003a036c02f860b0115091e1cb824686270c4c1e5416d82da2284212888886570fcc195833113290cde305826c85e70bcc05442d5894a243a10fc18b066d060e4ab8961030625620dec29d043d02de05b82d503790cde0c2896285f70bec4c1433380ce036a190c1d70f7d06a646681a912d10bf609588d085f7251c0938914851b0a7414640ff851e03fa166c5d706a22002155c12505ea14b214bc52d05ee231a146c28f054a1fea145c04f08d509d6217823880fb0a5c0d1807d0bcd09b60468617011d04b64be812d127904a649e897d0252243a096c12d1195068612587b6817712640d080ba84cf0c3c3f341e580fa0d2c0f24249849215c40bc40bb817605e212ac28f0a8509461cf82bf091217ea123c0a9062a161a02dc31900b508e60228502845f03741ec422585fe231a057c0a90a4a02ba10fc5830ff1086e1578282824b243c46581251279086643f8873109620943f48175112d07f60fe89128413096c12a876882af055c20c41bf859a06fa0fec8e50282241a06fc33b01bd04fe4a4898f027e24b20f7c98f1292050447d41d183a20bba0e3c449128d06f6466812d127d06e619988510eda0b7c40b41b7875a27ac2e84167867e059a0c4c1890e6d06660cc8986835306a44ae41b58a1e1cda0d7c06713d9067624f8444820b0c1c0824199930a111c4c141978a2e21220c6c50f10a105be287888e82db10a4210889282cf0a3438540af8a26228a04bc0af012d050e28e8794826f148c29387a0825f145c1bb41238a1e1e52090c2bf04d904161e98a2e8037005c00d40df8ef60e143c040d784b61d5204dc199036a086a043c8f7125204f44a2404981e6012203ac0f301ad00a6052802880e70a2c13a400b92d6002c47740719486047a035c5290a2a1e5a02cc2b100e5015e294852504a1011e0238057123204bc4834057808e050c1a940479222050c4c3404589fe0ad2018c94706aa2452006ca11038d0016023800d020a030c00280db077217fc1164005801a00141e183c506d5001618a8047001a0f0c0618105006201d406d843d0432001402b836f024500c60228031080200341dc83c5078612bc25184ab09fe133c13280590c020edc50c81370165016623e845d043e13ca022c00d020a08642754031801a011c257803109ce1004251835b04ce1804123403187720f1422c84eb06be065c0de84cf044a01c2006c00d0629009e4cf82fd00d5003601884af001a0d142548026806305bc0068345008e12bc2518a33087210541cc83a106d60c4c1db402d895607ba006c02d008e003402283471466105c21c84cf019e08b420a8075087a0824044804f045d00b60228047001a12bc20184e7068e28cc20b8415095600b426783cd019e06bc0db8199010d0036284804509ce011c519816d082e105425584cf09fe033c023835d00b2105420b83cd0872128c0a7800d00610166251842b00b100c6018876708da14ec08d809b002e063411c81210371) (q (ReplayFast.packedGroup 6 0x189c08b85bb136104b6293862a824b183408c8635007600f4145810900d301a427f4087808200ec01e80868233148c315404d848a013205cc1d70da5027e0ef80ea80eb125c03a828d0e0101d6148829f051a1b8202bc09f0172016c10b80b900b601d406884ff029e027c219806113ae046421d8a410732015c092828f0a521dba092c983042a287400c411985da07b44a08517032502e603a80d1029e01844eb8125025a10ec1768163017204644a08153059e206a0b1c2ed029e0a4c0dc8940825b049403a8a41025a01ac2498a1c825b027c27f843313ae04940a780610a520d1c1cc894704e6032408a83f900310496047807502472904294802a81730444089819680eb13fc21983ab00ea0fe450e82a701720f2c03683eb07020c1203ac017011e027c1cb406189fe14041d580390bfe2014520843b10ca09dc255849d03d201841538a1d017201b419d818680c3053c130810a8073275c221806107560fe450e806d07020faa01ac26b023e00d40a7808f019200e41fc84ed042a290201cc08f006a17a409681110f760b9c2d0852f0c1621f42fa8124806b09ac13a803504d6023c0a78111023e27244a0403584d608e405c808f037a053c0968075023e00d401c839504aa13f40914075880e00e613582390172053c096808f0f9609ac0de803502f620bc404880703e614fa01ac111120e2504118841b04d616841cf855f0ad2169c0d68147028a02840c780750ab615642ab854900720bbc0e0803506da1114221853f047e287201cc907004a138427d85050a560d4c01c414382e6231a096c9d707a2056a091c81309561f3a090c28f022218542608540811f275c04740bb8406282a047c08f017628cc39b40bb811e1414220408f811e1cdc1ce808f031228741d582a708da0fe402d808f0e6e0b3c24d872f00da0f6a047c4370876182c52081f3093a1c8c387805b050a023c165809306e216c42dc89b30a6217240fc86fb100a1b42035c0170bd2275c03582bd023e053c02d8019127e0a8406487b480d7206400b405b824201ac09680bb00b6048425786c5086e10e4002877f02461de402b848f028612ac52584e90e9a1d5423681df053a12dc2f685eb0afa09440bc876d0ae61d1a0a1c0bb00b61b1400b8129875a0212091c12d13aa02ee09480bb057a1db43c286c5025a12ac3a6817f04a902ee090806b0322016e090806b024212bc36281230f2a016c3b6880509561d1c0f0874d03d202ec3c2814309ee0a840f284c7049102ee09084af0d8a10e44ea877f0732015c3bc8349117222dc05d405b82461e543b18121095e14940548163086e10e44ea8783000a1dfc02b877909be13a41a4846d00b6128c3c7416384d61b143c282bd02c605fe2d0852f0bea050e3058778825b048c3ca412980d60482091c52102431e4400e849d0f2d007609081230a020ac43aa88050eda13fc20d8505003a1b14219842f0ef209043c24121873a1e44090876d0e8e1414096878d0246140427f8129055a10bc2368755088207d44328762825b141423d8123025313fc21782a70881048609187470d8a13fc24d878f089e10cc2178779033e1e12074c015066503161bf80968173031405c40e7942e03a2006c2bf001a0482065c0ef0196039a092c1250252127443041298a2e2172092c85f0a52217208cc2c104d1042e42b82f505ee259a073c0c101ea08a206fc06d09d90366187832104cd035e1258309034100e64a0894909c213b41298245047e090c18083bb127200e44a18185061903261478576811b132c04640b59286251c1ab88c0814f040c15484ce811f12ac0754009801208a2046c4db014d01f616d82c880d3105449140598d66148c34e40498a0218ac2918634808b03241164043893a0064085403193ae10fa00cc14f003100763cb82c30ed90066022860b036e02d421d8017008a006402c804301a2290410e8215024a0124018835b09c60d4c24e81b104b2038200cc0450c16005c02282ad036e010c00c80b5086e007424e808d070e023c00a805f00d201f41f2808501cd01f6131839709561692034c0d900f900760db80b50876010c00b8437008a0ab400e821d148100761e880190512005c10680d11482080410a812500d200741f080e709c606bc1ae401d82120074174406980d2149c12c8762803b0d0c00e854b117a155403a82370b6a072c11240b5808a06dc04ec9d7146501a613780a880c70be42a24061893e02ba024c9b90942012202ec9d70881015e06f82108087005c02180570f960eac2ff405780ae010c20a8a3280af010c00b87cb055a0e32024c37f0731007e16e82d7102d00761a180491179006600b82b1003e005c158838c802f005c2808044802f011404e801d055e0cdc0db8045003a053c1578057013a296c255849d03d2035c05a843304c2012c047808d00c6018402f8019002e005428484a3095205fc0b5806901ce017418f8109065e1d5c3a487990f36267407040d784c2053c094409d81ae02740a7812d0286098408c8977015e12ac1cb81b28287007402b80d714b602ba07fc0ff046a08cc48f40ff924e08dc4b2409d80ae03fc07d814f025a042406b80af095612a404e412d829e035c02b801d025a091c40280af050212341308330825b03fc06b8057003a06dc172814304c2053c179812c836f) (ReplayFast.packedGroup 6 0x1c2026c527009213841068016807f0134073890b00fd00de14c84c2806b0f74042402d82ce0122015c03f0f9a0542010c0210dd2008e28b80488043013c24e86e4803f148c0244019840e012200ac0eb013e02e2001c0031321002e4498855082221ea001c913026a2602000c14f1282016c0248001029e14b4060801f026e000c4bb810304462772001c05b029e0124000852d0182002c270801f026e000c08882530216016c084811d039e073400c4003919e008c493803700b60424024852d099a005410e806701e2040c062897704ca0bac09f8335015a171405285e50006062c0ca896a8007249c001895e803f04ac467401981fe205a00ac21d13b9000602d80490222053c02d804b00320124084802b0002119c07a80ed01de260402f80150bf208ac143820f0ff1006606081010211002e02d8049002e0064005850d0196007c088883f102e038c49a812b024e22fc4828101124d007e024801912a6007c02588c5026225040558908803f012400c80170016032c02d814f0211002e02480090041000600580490012053c01084e1003e016c08483e103de0f44015898103fa00044a080f907ea043c2e1854d1482025403684ef0136083a010c0a90086015c1cd400b80b60024005401f8092053c004805b001614b2009c01305be0b743f740138fa60b84415400b859e0b2c16082c70fde21442e0882a8013012402d802d0382002c03583ab086e004c0108017003203442ff8a4103fe080400f829312a60a8c01a8909026a04c44aa88c500560cb40588008806b25041928101037d00861d58021023d004e00583ab0092004c010c5ff002d004e00580490026034400b401385a200b2004c3ab135a0ebc009843500120fec1a78079004100261e5831306220022009c01302be0f22005c437093a00b40e0805b00a610ec0a78055006a002c08f80590b4a17a411c841b14ae077c4394059829e10ec0e0805b127607a42f785e911d628740498253100620ec1658072801700b4029814f00aa070402d88050b4a07a449d814f08761d9c02c800b0a01016613e8a40806b070402d888910e2024c0ef82cb006a210c40281e912761d9c477405580a6043402b405380b601240298113111a1484444405380a62234016805b0876015452b887680a71484029405588360092029c02d00b60124444816d14ae10ec439402d805a12ac24e87e8805b10dc2908053095e016c024814f09561fb43f2802d100a10ec08987a90b4a07a4150893b12d21d9c13c800b94860f9400540538a42016c257805309561fb416084370069014e024806b048d01260248731011e02ca024c049093a06d2028c08301c60c64046404f8a4214a4024c08f0e69010638c852900821c8424e871a8083145c38c403f822617d201ec5290a46215201dc0190a0100ce08987f6805f10dc08f8056805b00b43ed85170fa900b624e87d70a521f52015c941024e244a014c0cf045900961d58a1d014e04ca007c1d50601002600780088043003c01040138146003e00780130c7e0046294805a801f00a42558051009e0534009803b007a014c01681eb001e04bc005400f8056013c007802d01120094028814d002200bc491841704f217fc06d835e805f00a425580530026013c01681eb00a2053401d803d025e098a016c0250026201402c4025804a00a608c801302aa1ada012c04f0026014c0168051009e0534008800f023600ec009803d00b2275c01488eb0066033421f8055005e10cc1d1802504c60ae4256812c80670144027814d007600f4008800f023604242848013015d00be27f801300b100a60158113022219da009c49d1402004c350849d0091009601f803b007a04f2009c9d7002201a4007811b009e01440a5803b007a03f408b81090576004c01a867a802701a411d802b022e013c028814b002201a4007811b010e010407e849b09fe275c01f8013007a01540888939123a00943498461129a11ec19480cd0c161a2c045868313e202d41e184e7097e050a012c02b002201a4007811b022e00f402780510296044448e8501051213fc20d802f0aba15ec2e981390276009406980bf01e603f427f801300aa00a413883288053275c07e80cd087e0db4305804f005601440a58117002201a4007811b0076044447580a100f600f448e8109010e140427084ff095e010401f803300a6250c2fb8303064e00a4271811513e213b427480f7065612fc110818280530a2420d803f0066014c1f683b50896066c1ab802900de139c343821f02c2068c24a81aa822f127408b40fd808600aa034c81900d2054c02880110056036c027814b001e086c04480fd052d054e2808279093a015c0ce411780a2013c0298055022d04f648f88ed027a24e2097c2d90c9e075c32f412d8386197a02cc31b00b10496291805a823314a428a86a4822f04bc02d40fd809e014c25081e68093280428b86bc80570a2c02481250022003c2cd860d024a021c09686330056054c08b85090c3e183414481250c720bbc253863109ae0f5431384ad0c420c6431183f901f9045e09281190c6a0abc171811682a7013c02a805100a6078c01d803d0c36097c2c841178c1e013c01d803d00a603ac0f381d704c500ae30681190c6a0ab430f82b10c1e068c1448125057618ac294802b09fe133c20d83a50826))) (q (q (ReplayFast.packedGroup 6 0x8c4e3816509d900be008804f0222026c08f802e806300c40b7818d009e02a4287808f006a27e42fe80e5006621a201ac17b002100ce027842d002e00940154031809e027c203811f0022013c089802f8052053c49f40218032110a008c12500220082002c4af0009001e25d800680570674003401f8086001a00ec4bd000d006624f8006801f1284003400d893a001a005c4af074100260558030800b02742848004800f00640518009000e0274002800f05ca0384005802501ce003420f80ad01c6053c497400d800e028c0048019013a001400782e501c2002c012887f001a0122007c00f007a212a007c0190146001c00484ab015e00ac027400d822615044df80328017041c0514007800e02cc051800b0032282c006827d0009003608383908017002452a800b0012291c0048125001a0484027400b816610dc0058a370011003600487ab001203841e98009003e02ec0278523087212ac02d88730fd2130c4254007800e1474004400b8a1e002600c84ab0012022400580a10082015c0348a3b001d002e006800b00a5003e21d8058801b10dc004c00d00c20164017805309b200d4004810d003a017403482cf038a151c02b86070c12129c17180bd0ad216ac01d8289028e0514113809101ba05c412781d304a6003a017c035003a017404582e5005d00d60268059003a017403080690582022401c8057006a129c255803b00a6136c2a3822700fa180c0b8808713f600dc3dc40098012022a01cc28f098500260058053003a01740308051008201ac01d806f010e018c02c89eb007201a44de806d0b6201344d982c1001101be0288041003a04a402e406d85ca041c0ab406b8016128c02940638016014c0288439008101460058053003a017452d804d00d212ac02b84110952016201bc1fb010a09741d2822f049900d60308319094e00ea017c527000a001a00ec2310016014c255800d09460292006c00b0952014a005c517011500261f18088800b0014291800500121274006800b0a4221fa006c00509521274017400b800a127425184ab0012002c290801f04d602c444b8319095208643f4805b006a024c40681f709a20a54006859f0b42076c17f81dd09a617742b480370292084c1b980d502b90016005826b001212a4255849d09461414035801d00de022c036807b000a05d40ef8083149601fc04d81f7001a024c03c401d801212a424e8051003a14a405640518a52016200ec4a3093a02d4255806b001609ac00484a90a0a0c6400e8449011a01e403980930646262c2d188fe803b128c24e80b50632002c255806b034a09ac282807905ae014404980a706e600d42d985b10b7201d44f189b30a6205742d78a2d0966021a005c50500c601e400484a909561274251806b001608c4052852900de01b4028807a80171274255806300d6141403c84a9001601c40368083003a024c10180950391002e0058063093a00f405d80a6816b14a401d40a78a520172031c523093a002c03180151095018e290805b001212a4255849d094621fc3f4889710e6014405d80e0801728cc004c00900c6002c24e803c80171414005812500f1002e0538063086e12a4255849d016602bc05a8523001502d6208887281671eac02040a78a520022031c06307ca294c03183e1014e13b2031c063016609ec52040b38946018c1fc84a9050e133410584ed07d60d8c063833880c710dc25484a3050609fc23984cd07f213a41a083ea803b018c28b8515059e0072031c0b30032008416584a10fde148c03140b3893a12ac05985230a42016c16587e8816701e4165806a810306dc24e809c806b0204525803501cd01ae057852900d502c629185210fd20afc42540af80ae148c3f440ad8a46018203cc079002312740088068815702ac28787c68157127429185210f8102a6291850f1025007e152801e80e70db40e0816908c61d9c2d1813e809f012402785230112007c0248517093a01ca053c9970c821eca051c0a300b5029603080e100d2015c02c8051007502563b3828680a305dc02840158a420252005c0150015028e00a81d8807b005401e4075802a01d2050c01502d9027e00a828c813b0054123409b802a163204ac0150639023e00a8306811b005429c408b802a2282044c0150e79021e00a881481070054414407f802a204203dc015113501e600a87a280e700543a14071802a213a037c015110501b600a887680d700543f64069802a1e7a031c0150fe9018600a888680bb00544184059802a21ea02bc0150fe5014e00a88b2809b005442a4041802a224a01dc015115900e600a886c806300543e2402f8a4221ca014c0150569004e009805a8047011c01483588043005402d85230a2e1e8a00cc105002b275c0ad801500a6140200ac03b009e008c00a8031093a1b4a00ac019004600540178040802b008c02b8021009a006403080150e39008e011801900721c8202bc0190082048c024405587f2292a00ac0150091006602a801907a2027202ac49d07a20172018c03100aa0172018c4a9006201564eb8057100a047a016c13f021211241bf82ea80570a6416b81a5084a28a200ac49d0c160a6c4eb84ab002a10ec5194015834e07a40a78399002a00b406c80d70056018a016c14f0dba0cfa00ac39903d200b400a896c80a700941d58057085e) (ReplayFast.packedGroup 3 0xc022804b02b22492003c029002a047c027800706aa10540114007802a047c027802906be001c00a8029138e002400e8026801300544e5805f00ce0df40054007802a013c04f8029023e10544e5806502ca006c0cc801702d6001c027809f005206a4004400780be01940f88007040a020200bc1bb0a12074200ac029029e01d40278011006224fc0888015002e05f407d83c30302289406280e90131005e008804f029e01d400b804b005e06044c0803f139100c60a78075009e004405b804701f6012c0c0402f802224fc0a0804b11e500560388031005e0054006402f809e005c014814f005e004402780c9082a)) (q (ReplayFast.packedGroup 2 0x1a007c009001d002e0048020800f0044084813f089200b41758445000e0faa001c00b00060014006c445011e0062001c05510ca000a005c315003d00260478005800a0032003c37b067a025a000c0130001000e0a7804f002a00a4003809f0022000c4c080fb0186249403b81588007047c20a801106be) (ReplayFast.packedGroup 1 0x13c0028001036e00940064001800210540054001829e002400f8005001e000c015802105e200041fc83b301be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15613 : (runProg 6 (evenMask 217) (s15613,get4 s15613 0) p15613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  intro h16 h32 h64 h78 h79 h96 h106 h111 h112 h118 h119 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15613 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5359,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u121 Z1271 121),(R u106 Z2282 106),Z3882⟩,⟨⟨Z250,(R Z5799 u112 112),Z250,Z250⟩,(R Z1496 u125 125),Z2716,Z4420⟩,⟨⟨(R u68 Z583 68),Z7004,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u32 (R Z1627 u16 16) 32),(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128),(R Z4824 u78 78)⟩,⟨⟨Z967,(R Z7444 u16 16),Z967,Z967⟩,(R u119 (R u111 Z2020 111) 119),Z3533,(R Z5008 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5477,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1325,Z2352,(R Z4008 u78 78)⟩,⟨⟨(R u4 Z335 4),(R Z5848 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u32 Z1514 32),(R u119 (R u117 Z2836 117) 119),(R Z4668 u112 112)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z7190 u16 16),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,Z1815,(R u64 (R u32 Z3279 32) 64),(R Z4875 u78 78)⟩,⟨⟨(R u53 Z1027 53),Z7582,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2081 u112 112),Z3595,(R Z5054 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5555,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1370,(R (R u111 (R Z2450 u79 79) 111) u112 112),(R Z4118 u79 79)⟩,⟨⟨(R u65 Z415 65),(R Z6764 u16 16),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1556 32),(R u57 Z2917 57),(R (R Z4736 u78 78) u79 79)⟩,⟨⟨Z719,(R Z7298 u16 16),Z719,Z719⟩,(R u68 Z1854 68),Z3376,(R Z4902 u78 78)⟩,⟨Z1129,(R u106 Z2173 106),Z3725,(R Z5174 u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5679,(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1442 u96 96),Z2623,Z4250⟩,⟨⟨Z506,Z6827,Z506,Z506⟩,Z1573,Z3052,(R Z4785 u78 78)⟩,⟨⟨Z877,(R Z7411 u16 16),Z877,Z877⟩,Z1965,Z3458,(R Z4957 u79 79)⟩,⟨(R u32 Z1197 32),(R u111 Z2222 111),Z3801,Z5254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5390 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u121 Z1279 121),(R Z2316 u47 47),Z3886⟩,⟨⟨(R Z275 u78 78),(R Z5819 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1500,(R u53 Z2732 53),Z4510⟩,⟨⟨(R u68 Z590 68),Z7059,(R u68 Z590 68),(R u68 Z590 68)⟩,(R (R Z1706 u101 101) u113 113),(R u119 (R u111 Z3257 111) 119),(R (R Z4842 u78 78) u112 112)⟩,⟨⟨(R u4 Z984 4),(R Z7453 u16 16),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2035,Z3542,(R Z5033 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5492 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R Z1337 u122 122),Z2364,(R (R Z4022 u78 78) u112 112)⟩,⟨⟨(R u68 Z361 68),(R Z5852 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1519,(R u119 (R u117 Z2846 117) 119),Z4694⟩,⟨⟨Z659,(R Z7195 u16 16),Z659,Z659⟩,(R u4 Z1825 4),(R u64 (R u32 Z3284 32) 64),(R Z4880 u78 78)⟩,⟨⟨Z1088,Z7699,Z1088,Z1088⟩,(R u57 Z2099 57),Z3615,(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5565,(R u4 Z156 4),(R u4 Z156 4)⟩,(R Z1389 u123 123),(R u64 Z2471 64),Z4134⟩,⟨⟨(R u65 Z424 65),(R Z6781 u16 16),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 Z1560 32),(R u57 Z2927 57),(R (R Z4748 u78 78) u79 79)⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z7302 u16 16),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,(R u53 Z1874 53),Z3386,(R Z4917 u79 79)⟩,⟨(R Z1155 u55 55),(R (R u106 Z2185 106) u122 122),Z3735,Z5187⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5692 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,(R Z1446 u96 96),(R u119 Z2645 119),Z4302⟩,⟨⟨(R Z541 u79 79),Z6911,(R Z541 u79 79),(R Z541 u79 79)⟩,(R (R Z1600 u79 79) u96 96),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4798 u78 78)⟩,⟨⟨Z888,(R Z7424 u16 16),Z888,Z888⟩,(R (R Z1974 u101 101) u118 118),Z3465,(R Z4963 u79 79)⟩,⟨(R Z1230 u96 96),(R u111 Z2233 111),Z3823,(R Z5294 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5401 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1310,(R Z2321 u47 47),(R Z3982 u78 78)⟩,⟨⟨Z281,Z5832,Z281,Z281⟩,(R u32 Z1504 32),(R u53 Z2757 53),(R Z4622 u112 112)⟩,⟨⟨Z602,(R Z7072 u16 16),Z602,Z602⟩,(R u106 Z1743 106),(R u64 Z3269 64),(R Z4855 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R Z7457 u16 16),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2053,Z3568,(R (R Z5038 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5504,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1341,Z2382,(R Z4032 u78 78)⟩,⟨⟨(R u68 Z371 68),Z5870,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1544,(R u64 Z2876 64),Z4714⟩,⟨⟨Z669,Z7221,Z669,Z669⟩,(R u4 Z1833 4),Z3339,(R (R Z4885 u78 78) u112 112)⟩,⟨Z1113,(R u121 (R u106 Z2119 106) 121),Z3682,Z5087⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5571 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1393 u123 123),Z2560,Z4186⟩,⟨⟨(R u65 Z431 65),(R Z6787 u16 16),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1564,(R u57 Z2953 57),(R (R Z4761 u78 78) u112 112)⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z7345,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,(R u53 Z1887 53),Z3417,(R Z4935 u79 79)⟩,⟨(R u119 Z1164 119),Z2189,Z3756,Z5204⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5725 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1471,Z2668,Z4358⟩,⟨⟨Z546,(R Z6935 u16 16),Z546,Z546⟩,(R (R Z1604 u79 79) u96 96),(R (R Z3104 u122 122) u128 128),(R Z4809 u78 78)⟩,⟨⟨Z917,(R Z7430 u16 16),Z917,Z917⟩,(R (R Z2001 u47 47) u55 55),Z3493,(R Z4976 u79 79)⟩,⟨(R Z1234 u96 96),Z2249,Z3854,Z5307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5427,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1317,(R (R Z2346 u101 101) u125 125),(R Z3990 u78 78)⟩,⟨⟨(R Z329 u79 79),(R Z5844 u112 112),(R Z329 u79 79),(R Z329 u79 79)⟩,Z1510,(R u53 Z2763 53),(R Z4654 u112 112)⟩,⟨⟨Z644,(R Z7078 u16 16),Z644,Z644⟩,Z1782,(R u64 Z3275 64),(R (R Z4869 u78 78) u112 112)⟩,⟨⟨(R u68 Z1012 68),(R Z7469 u16 16),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2077 u112 112),Z3589,(R Z5043 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5528,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1358,(R u111 Z2441 111),(R Z4048 u78 78)⟩,⟨⟨(R u68 Z379 68),Z6471,(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1552 u78 78) u96 96),(R u119 Z2891 119),Z4726⟩,⟨⟨(R Z675 u16 16),(R Z7294 u16 16),(R Z675 u16 16),(R Z675 u16 16)⟩,(R u4 Z1838 4),Z3359,(R Z4896 u78 78)⟩,⟨(R (R Z1125 u85 85) u118 118),(R u106 Z2166 106),Z3688,Z5144⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5659,(R u68 Z165 68),(R u68 Z165 68)⟩,(R u32 Z1401 32),(R (R (R Z2607 u113 113) u118 118) u122 122),Z4230⟩,⟨⟨(R Z466 u42 42),Z6795,(R Z466 u42 42),(R Z466 u42 42)⟩,Z1568,(R u57 Z3011 57),(R Z4769 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z7399 u16 16),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1939,Z3427,(R Z4949 u79 79)⟩,⟨Z1186,(R Z2215 u47 47),Z3786,Z5233⟩⟩,⟨⟨⟨(R (R Z225 u85 85) u101 101),Z5747,(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,Z1476,Z2697,(R Z4394 u112 112)⟩,⟨⟨(R u4 Z561 4),(R Z6940 u16 16),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u32 Z1617 32),(R u57 (R u53 Z3123 53) 57),(R Z4818 u78 78)⟩,⟨⟨Z938,(R Z7436 u16 16),Z938,Z938⟩,(R u119 Z2009 119),Z3501,(R (R Z4995 u79 79) u112 112)⟩,⟨(R u57 Z1248 57),(R u106 Z2271 106),Z3873,(R Z5333 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5366 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u121 Z1274 121),(R u106 Z2284 106),Z3883⟩,⟨⟨Z251,(R Z5800 u112 112),Z251,Z251⟩,(R (R Z1497 u85 85) u125 125),Z2717,Z4484⟩,⟨⟨(R u68 Z586 68),(R Z7038 u16 16),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u1 Z1663 1),(R (R (R Z3208 u118 118) u125 125) u128 128),(R Z4825 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z7447 u16 16),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u119 (R u111 Z2023 111) 119),Z3534,(R (R Z5022 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5484,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1326,Z2357,(R Z4016 u78 78)⟩,⟨⟨(R u4 Z341 4),(R Z5849 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u32 Z1515 32),(R u119 (R u117 Z2843 117) 119),(R Z4670 u112 112)⟩,⟨⟨(R Z650 u78 78),(R Z7191 u16 16),(R Z650 u78 78),(R Z650 u78 78)⟩,Z1816,(R u64 (R u32 Z3280 32) 64),(R (R Z4876 u78 78) u112 112)⟩,⟨⟨(R u53 Z1032 53),Z7599,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2082 u112 112),Z3596,(R Z5056 u79 79)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5559 u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,Z1372,(R (R u111 (R Z2451 u79 79) 111) u112 112),(R Z4120 u79 79)⟩,⟨⟨(R u65 Z418 65),Z6768,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1557 32),(R u57 Z2921 57),(R (R Z4737 u78 78) u79 79)⟩,⟨⟨Z722,(R Z7299 u16 16),Z722,Z722⟩,(R u68 Z1860 68),Z3378,(R Z4903 u78 78)⟩,⟨Z1135,(R u106 Z2175 106),Z3726,(R Z5175 u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5683,(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1443 u96 96),(R Z2634 u55 55),Z4254⟩,⟨⟨Z512,Z6876,Z512,Z512⟩,Z1590,(R u64 Z3070 64),(R (R Z4792 u78 78) u112 112)⟩,⟨⟨Z882,(R Z7412 u16 16),Z882,Z882⟩,Z1968,Z3462,(R (R Z4959 u79 79) u112 112)⟩,⟨Z1205,Z2224,Z3803,(R Z5261 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5393,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1280 121),(R Z2318 u47 47),Z3891⟩,⟨⟨(R Z276 u78 78),(R Z5820 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u32 Z1501 32),(R u53 Z2735 53),Z4592⟩,⟨⟨(R u68 Z592 68),(R Z7069 u16 16),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1715,(R u64 Z3265 64),(R Z4845 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z7454 u16 16),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2038,Z3543,(R Z5035 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5493 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R Z1338 u122 122),Z2368,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u68 Z365 68),Z5863,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1531,(R u119 (R u117 Z2847 117) 119),Z4706⟩,⟨⟨Z660,(R Z7196 u16 16),Z660,Z660⟩,(R u4 Z1827 4),(R u64 Z3285 64),(R Z4882 u78 78)⟩,⟨Z1098,(R u121 (R u106 Z2112 106) 121),Z3619,Z5069⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5568 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,(R Z1390 u123 123),(R (R Z2476 u16 16) u47 47),(R Z4162 u112 112)⟩,⟨⟨(R u65 Z427 65),(R Z6782 u16 16),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u32 Z1561 32),(R u57 Z2928 57),(R (R Z4749 u78 78) u79 79)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z7303 u16 16),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R u53 Z1879 53),Z3412,(R Z4918 u79 79)⟩,⟨Z1160,(R (R u106 Z2186 106) u122 122),Z3738,Z5188⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5702,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1447,Z2649,Z4310⟩,⟨⟨Z543,(R Z6917 u16 16),Z543,Z543⟩,(R Z1601 u96 96),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4799 u78 78)⟩,⟨⟨Z911,(R Z7425 u16 16),Z911,Z911⟩,(R (R Z1975 u101 101) u118 118),Z3467,(R Z4965 u79 79)⟩,⟨Z1231,(R Z2239 u123 123),Z3826,(R Z5295 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5402 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1311,(R u111 Z2322 111),(R Z3984 u78 78)⟩,⟨⟨Z301,Z5833,Z301,Z301⟩,Z1506,(R u53 Z2759 53),Z4632⟩,⟨⟨Z603,(R Z7073 u16 16),Z603,Z603⟩,(R u106 Z1755 106),(R u64 (R u32 Z3271 32) 64),(R Z4856 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z7459 u16 16),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2059,Z3575,(R (R Z5039 u79 79) u112 112)⟩⟩,⟨⟨⟨Z88,Z5505,Z88,Z88⟩,Z1346,(R u106 Z2391 106),(R Z4040 u78 78)⟩,⟨⟨(R u68 Z372 68),Z5871,(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R Z1547 u78 78) u96 96),(R u64 Z2877 64),Z4716⟩,⟨⟨Z670,Z7242,Z670,Z670⟩,(R u4 Z1834 4),Z3341,(R (R Z4886 u78 78) u112 112)⟩,⟨Z1116,(R u121 Z2121 121),Z3683,Z5098⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5581,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1394,Z2576,Z4190⟩,⟨⟨Z440,(R Z6788 u16 16),Z440,Z440⟩,Z1565,(R u57 Z2955 57),(R Z4764 u78 78)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z7353,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,Z1924,Z3418,(R Z4937 u79 79)⟩,⟨(R Z1176 u85 85),Z2198,Z3758,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5734 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1472,Z2669,Z4366⟩,⟨⟨(R u4 Z548 4),(R Z6936 u16 16),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u32 Z1611 32),(R u57 (R u53 Z3110 53) 57),(R Z4810 u78 78)⟩,⟨⟨Z924,(R Z7432 u16 16),Z924,Z924⟩,(R (R Z2002 u47 47) u55 55),Z3495,(R Z4977 u79 79)⟩,⟨Z1235,(R Z2266 u42 42),Z3861,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5430,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1319,Z2348,(R Z3992 u78 78)⟩,⟨⟨Z330,(R Z5845 u112 112),Z330,Z330⟩,(R u32 Z1511 32),(R u119 (R u117 Z2833 117) 119),(R Z4658 u112 112)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z7109,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1808,(R u64 Z3276 64),(R Z4872 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R Z7477 u16 16),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2078 u112 112),Z3591,(R Z5047 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5535 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1363,(R u111 Z2444 111),(R (R Z4094 u79 79) u112 112)⟩,⟨⟨Z384,(R Z6733 u16 16),Z384,Z384⟩,Z1553,(R u119 Z2892 119),Z4730⟩,⟨⟨(R Z676 u16 16),(R Z7295 u16 16),(R Z676 u16 16),(R Z676 u16 16)⟩,(R u68 Z1848 68),Z3372,(R Z4898 u78 78)⟩,⟨(R (R Z1126 u85 85) u118 118),(R u106 Z2167 106),Z3690,(R Z5158 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5660,(R u68 Z166 68),(R u68 Z166 68)⟩,(R u32 Z1407 32),(R (R (R Z2608 u113 113) u118 118) u122 122),Z4234⟩,⟨⟨(R Z487 u78 78),Z6820,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1569,(R u57 Z3013 57),(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z7400 u16 16),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1942,Z3428,(R Z4952 u79 79)⟩,⟨(R u32 Z1187 32),Z2217,Z3787,Z5234⟩⟩,⟨⟨⟨Z228,Z5748,Z228,Z228⟩,Z1479,Z2703,(R Z4396 u112 112)⟩,⟨⟨(R u68 Z574 68),(R Z6941 u16 16),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u64 (R u32 Z1619 32) 64),Z3158,(R (R Z4819 u78 78) u112 112)⟩,⟨⟨Z940,(R Z7438 u16 16),Z940,Z940⟩,Z2010,Z3527,(R Z4998 u79 79)⟩,⟨(R u121 Z1265 121),(R u106 Z2272 106),Z3875,Z5338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5369,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 Z1276 121),(R Z2293 u112 112),Z3884⟩,⟨⟨Z254,Z5811,Z254,Z254⟩,(R (R Z1498 u85 85) u125 125),Z2718,(R Z4486 u112 112)⟩,⟨⟨(R u68 Z587 68),Z7044,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u65 Z1689 65),Z3211,(R Z4838 u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z7448 u16 16),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2032,Z3539,(R (R Z5029 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5490 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1328,Z2358,(R Z4018 u78 78)⟩,⟨⟨(R u4 Z347 4),(R Z5850 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u32 Z1516 32),(R u119 (R u117 Z2844 117) 119),(R Z4672 u112 112)⟩,⟨⟨Z657,(R Z7192 u16 16),Z657,Z657⟩,Z1818,(R u64 (R u32 Z3282 32) 64),(R Z4878 u78 78)⟩,⟨⟨(R u53 Z1038 53),Z7634,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2083,Z3613,Z5061⟩⟩,⟨⟨⟨(R u4 Z151 4),Z5562,(R u4 Z151 4),(R u4 Z151 4)⟩,Z1373,(R (R u111 (R Z2452 u79 79) 111) u112 112),Z4122⟩,⟨⟨(R u65 Z421 65),Z6770,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u32 Z1558 32),(R u57 Z2922 57),(R (R (R Z4744 u78 78) u79 79) u112 112)⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z7300 u16 16),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,(R u68 Z1862 68),Z3382,(R Z4904 u79 79)⟩,⟨(R Z1151 u55 55),(R u106 Z2177 106),Z3729,(R Z5176 u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5689 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1444,(R Z2635 u55 55),(R Z4286 u112 112)⟩,⟨⟨Z517,(R Z6886 u16 16),Z517,Z517⟩,Z1592,(R u64 Z3071 64),(R Z4795 u78 78)⟩,⟨⟨Z885,(R Z7414 u16 16),Z885,Z885⟩,(R (R Z1971 u101 101) u118 118),Z3463,(R Z4961 u79 79)⟩,⟨Z1212,(R u111 Z2228 111),Z3806,(R Z5285 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5399 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1288,(R Z2319 u47 47),(R (R Z3976 u78 78) u79 79)⟩,⟨⟨(R Z279 u78 78),(R Z5821 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,(R u32 Z1502 32),(R (R u53 Z2736 53) u55 55),(R Z4594 u112 112)⟩,⟨⟨Z599,(R Z7070 u16 16),Z599,Z599⟩,Z1724,(R u64 Z3267 64),(R Z4851 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z7455 u16 16),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2039,Z3550,(R (R Z5036 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5499,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1339 u122 122),(R u106 Z2379 106),(R Z4026 u78 78)⟩,⟨⟨(R u68 Z366 68),Z5864,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1533,(R u119 (R u117 Z2848 117) 119),Z4709⟩,⟨⟨Z661,(R Z7197 u16 16),Z661,Z661⟩,(R u4 Z1828 4),Z3317,(R (R Z4883 u78 78) u112 112)⟩,⟨Z1100,(R u121 (R u106 Z2115 106) 121),Z3620,Z5071⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5569 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,(R Z1391 u123 123),(R u57 (R u53 Z2512 53) 57),Z4166⟩,⟨⟨(R u65 Z428 65),(R Z6783 u16 16),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u32 Z1562 32),(R u121 Z2944 121),(R (R Z4750 u78 78) u79 79)⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z7305 u16 16),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,(R u53 Z1883 53),Z3413,(R (R Z4930 u79 79) u112 112)⟩,⟨Z1161,(R (R u106 Z2187 106) u122 122),Z3739,Z5189⟩⟩,⟨⟨⟨Z175,Z5703,Z175,Z175⟩,Z1469,Z2666,(R Z4342 u112 112)⟩,⟨⟨(R Z544 u79 79),(R Z6933 u16 16),(R Z544 u79 79),(R Z544 u79 79)⟩,(R (R Z1602 u79 79) u96 96),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4804 u78 78)⟩,⟨⟨Z913,(R Z7428 u16 16),Z913,Z913⟩,Z1977,Z3488,(R (R Z4972 u79 79) u112 112)⟩,⟨(R Z1232 u96 96),Z2242,Z3827,(R Z5296 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5413,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1315,(R u111 Z2325 111),(R Z3986 u78 78)⟩,⟨⟨Z304,Z5834,Z304,Z304⟩,Z1507,(R u53 Z2760 53),Z4646⟩,⟨⟨Z609,(R Z7076 u16 16),Z609,Z609⟩,Z1761,(R u64 (R u32 Z3273 32) 64),(R Z4857 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R Z7461 u16 16),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2060,Z3577,(R (R Z5040 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5521,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1347,(R (R Z2398 u78 78) u112 112),(R Z4044 u78 78)⟩,⟨⟨(R u68 Z373 68),Z5872,(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1549 u78 78) u96 96),(R u64 Z2879 64),Z4718⟩,⟨⟨Z671,Z7248,Z671,Z671⟩,(R u4 Z1836 4),Z3351,(R (R Z4887 u78 78) u112 112)⟩,⟨Z1119,(R u106 Z2163 106),Z3684,(R Z5108 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5582,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u32 Z1395 32),Z2582,Z4198⟩,⟨⟨(R Z462 u42 42),(R Z6789 u16 16),(R Z462 u42 42),(R Z462 u42 42)⟩,Z1566,(R u57 Z3003 57),(R Z4765 u78 78)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z7366,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z1925,Z3422,(R (R Z4945 u79 79) u112 112)⟩,⟨Z1182,(R Z2210 u47 47),Z3763,(R Z5228 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5735 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1473,Z2693,Z4374⟩,⟨⟨(R u4 Z554 4),(R Z6937 u16 16),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u64 (R u32 Z1613 32) 64),(R u57 (R u53 Z3116 53) 57),(R Z4811 u78 78)⟩,⟨⟨Z930,(R Z7434 u16 16),Z930,Z930⟩,(R (R Z2003 u47 47) u55 55),Z3498,(R Z4978 u79 79)⟩,⟨(R u57 Z1239 57),Z2267,Z3866,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5450,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1320,Z2350,(R Z3994 u78 78)⟩,⟨⟨(R Z332 u79 79),(R Z5846 u112 112),(R Z332 u79 79),(R Z332 u79 79)⟩,(R u32 Z1512 32),(R u119 (R u117 Z2834 117) 119),(R Z4660 u112 112)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z7173 u16 16),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,Z1813,(R u64 (R u32 Z3277 32) 64),(R Z4873 u78 78)⟩,⟨⟨(R u68 Z1015 68),Z7490,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2079,Z3593,(R Z5051 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5538,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1367,(R (R u111 Z2448 111) u112 112),(R Z4106 u79 79)⟩,⟨⟨Z387,(R Z6749 u16 16),Z387,Z387⟩,(R u32 Z1554 32),(R u119 Z2895 119),Z4732⟩,⟨⟨Z716,(R Z7296 u16 16),Z716,Z716⟩,(R u68 Z1851 68),Z3373,(R Z4899 u78 78)⟩,⟨(R (R Z1127 u85 85) u118 118),(R u106 Z2169 106),Z3719,Z5161⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5673 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1424,(R (R (R Z2611 u113 113) u118 118) u122 122),Z4238⟩,⟨⟨Z493,Z6821,Z493,Z493⟩,Z1570,(R u57 Z3014 57),(R Z4780 u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z7401 u16 16),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1961,Z3451,(R Z4954 u79 79)⟩,⟨(R u32 Z1190 32),Z2219,Z3789,Z5247⟩⟩,⟨⟨⟨Z248,(R Z5789 u112 112),Z248,Z248⟩,Z1485,Z2707,Z4408⟩,⟨⟨(R u68 Z580 68),(R Z6942 u16 16),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u64 (R u32 Z1621 32) 64),Z3183,(R Z4822 u78 78)⟩,⟨⟨Z941,(R Z7440 u16 16),Z941,Z941⟩,(R u119 (R u111 Z2011 111) 119),Z3528,(R Z4999 u79 79)⟩,⟨(R u121 Z1268 121),Z2276,Z3879,Z5352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5383 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u121 Z1277 121),Z2295,Z3885⟩,⟨⟨Z264,Z5812,Z264,Z264⟩,(R (R Z1499 u85 85) u125 125),(R u53 Z2724 53),Z4492⟩,⟨⟨(R u68 Z589 68),(R Z7053 u16 16),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u65 Z1700 65),(R (R Z3237 u47 47) u55 55),(R Z4841 u78 78)⟩,⟨⟨(R u4 Z982 4),(R Z7449 u16 16),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2033,Z3540,(R Z5032 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5491 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R Z1336 u122 122),Z2363,(R Z4020 u78 78)⟩,⟨⟨(R u4 Z353 4),(R Z5851 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1517,(R u119 (R u117 Z2845 117) 119),Z4690⟩,⟨⟨Z658,(R Z7193 u16 16),Z658,Z658⟩,(R u4 Z1822 4),(R u64 (R u32 Z3283 32) 64),(R Z4879 u78 78)⟩,⟨⟨Z1076,Z7656,Z1076,Z1076⟩,(R u57 Z2095 57),Z3614,Z5065⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5563,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1379,Z2465,Z4124⟩,⟨⟨(R u65 Z422 65),(R Z6780 u16 16),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u32 Z1559 32),(R u57 Z2926 57),(R (R Z4747 u78 78) u79 79)⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z7301 u16 16),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,(R u68 Z1864 68),Z3385,(R (R Z4914 u79 79) u112 112)⟩,⟨(R Z1153 u55 55),(R u106 Z2180 106),Z3733,(R Z5177 u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5690 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,(R Z1445 u96 96),(R Z2639 u55 55),Z4290⟩,⟨⟨(R Z540 u79 79),(R Z6902 u16 16),(R Z540 u79 79),(R Z540 u79 79)⟩,Z1594,Z3098,(R Z4797 u78 78)⟩,⟨⟨Z887,(R Z7423 u16 16),Z887,Z887⟩,(R (R Z1973 u101 101) u118 118),Z3464,(R Z4962 u79 79)⟩,⟨(R Z1229 u96 96),Z2230,Z3809,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5400 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1302,Z2320,(R Z3980 u78 78)⟩,⟨⟨(R Z280 u78 78),(R Z5822 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,(R u32 Z1503 32),(R u53 Z2756 53),Z4618⟩,⟨⟨Z600,(R Z7071 u16 16),Z600,Z600⟩,(R Z1734 u42 42),(R u64 (R u32 Z3268 32) 64),(R (R Z4852 u78 78) u112 112)⟩,⟨⟨(R u68 Z1002 68),(R Z7456 u16 16),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2044,Z3563,(R (R Z5037 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5503,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1340 u122 122),(R u106 Z2380 106),(R Z4030 u78 78)⟩,⟨⟨(R u68 Z367 68),Z5869,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1535,Z2859,Z4711⟩,⟨⟨Z662,(R Z7198 u16 16),Z662,Z662⟩,(R u4 Z1831 4),Z3337,(R (R Z4884 u78 78) u112 112)⟩,⟨Z1101,(R u121 (R u106 Z2117 106) 121),Z3641,Z5074⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5570 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,(R Z1392 u123 123),(R u57 (R u53 Z2518 53) 57),Z4176⟩,⟨⟨(R u65 Z430 65),(R Z6784 u16 16),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u32 Z1563 32),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R Z4754 u78 78)⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z7343,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,(R u53 Z1885 53),Z3415,(R Z4933 u79 79)⟩,⟨Z1163,(R (R u106 Z2188 106) u122 122),Z3741,(R Z5201 u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5704,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1470,Z2667,Z4354⟩,⟨⟨(R Z545 u79 79),(R Z6934 u16 16),(R Z545 u79 79),(R Z545 u79 79)⟩,(R (R Z1603 u79 79) u96 96),(R (R Z3102 u122 122) u123 123),(R (R Z4806 u78 78) u112 112)⟩,⟨⟨Z914,(R Z7429 u16 16),Z914,Z914⟩,(R (R Z1998 u47 47) u55 55),Z3491,(R Z4975 u79 79)⟩,⟨(R Z1233 u96 96),Z2248,Z3830,(R Z5297 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5424 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1316,(R u111 Z2334 111),(R Z3988 u78 78)⟩,⟨⟨(R Z328 u79 79),(R Z5843 u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,Z1508,(R u53 Z2761 53),(R Z4650 u112 112)⟩,⟨⟨Z615,(R Z7077 u16 16),Z615,Z615⟩,Z1765,(R u64 (R u32 Z3274 32) 64),(R Z4868 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R Z7468 u16 16),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2066,Z3579,(R (R Z5041 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5525 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1349,(R u111 Z2439 111),(R Z4046 u78 78)⟩,⟨⟨(R u68 Z377 68),Z6469,(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R Z1550 u78 78) u96 96),(R Z2882 u55 55),Z4720⟩,⟨⟨Z672,Z7259,Z672,Z672⟩,(R u4 Z1837 4),Z3355,(R (R Z4888 u78 78) u112 112)⟩,⟨(R (R Z1124 u85 85) u118 118),(R u106 Z2164 106),Z3686,Z5134⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5583,(R u68 Z164 68),(R u68 Z164 68)⟩,Z1398,Z2602,(R Z4226 u112 112)⟩,⟨⟨(R Z464 u42 42),Z6794,(R Z464 u42 42),(R Z464 u42 42)⟩,Z1567,(R u57 Z3010 57),(R Z4767 u78 78)⟩,⟨⟨Z811,(R Z7398 u16 16),Z811,Z811⟩,Z1937,Z3425,(R Z4948 u79 79)⟩,⟨(R u32 Z1184 32),(R Z2214 u47 47),Z3780,Z5231⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5736 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1474,Z2694,Z4392⟩,⟨⟨(R u4 Z555 4),(R Z6939 u16 16),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u64 (R u32 Z1615 32) 64),(R u57 (R u53 Z3122 53) 57),(R Z4812 u78 78)⟩,⟨⟨Z935,(R Z7435 u16 16),Z935,Z935⟩,(R u111 Z2008 111),Z3500,(R Z4991 u79 79)⟩,⟨(R u57 Z1242 57),(R Z2268 u42 42),Z3868,(R Z5320 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5460,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1322,Z2351,(R Z3996 u78 78)⟩,⟨⟨(R Z333 u79 79),(R Z5847 u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,(R u32 Z1513 32),(R u119 (R u117 Z2835 117) 119),(R Z4666 u112 112)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z7189 u16 16),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,Z1814,(R u64 Z3278 64),(R Z4874 u78 78)⟩,⟨⟨(R u68 Z1016 68),Z7515,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2080 u112 112),Z3594,(R Z5052 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5552 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1368,(R (R u111 (R Z2449 u79 79) 111) u112 112),(R Z4108 u79 79)⟩,⟨⟨(R u1 Z389 1),Z6755,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1555 32),Z2904,(R (R Z4734 u78 78) u79 79)⟩,⟨⟨Z717,(R Z7297 u16 16),Z717,Z717⟩,(R u68 Z1853 68),Z3375,(R Z4900 u78 78)⟩,⟨(R Z1128 u118 118),(R u106 Z2171 106),Z3721,Z5168⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5676,(R u68 Z168 68),(R u68 Z168 68)⟩,(R Z1441 u96 96),Z2613,Z4240⟩,⟨⟨Z500,Z6823,Z500,Z500⟩,Z1572,(R u57 Z3015 57),(R Z4783 u78 78)⟩,⟨⟨Z864,(R Z7402 u16 16),Z864,Z864⟩,Z1963,Z3456,(R Z4955 u79 79)⟩,⟨(R u32 Z1191 32),(R u111 Z2220 111),Z3792,(R Z5251 u112 112)⟩⟩,⟨⟨⟨Z249,(R Z5798 u112 112),Z249,Z249⟩,(R (R Z1495 u85 85) u125 125),Z2715,Z4418⟩,⟨⟨(R u68 Z581 68),Z7002,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u64 (R u32 Z1624 32) 64),(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128),(R Z4823 u78 78)⟩,⟨⟨Z966,(R Z7442 u16 16),Z966,Z966⟩,(R u111 Z2012 111),Z3531,(R (R Z5005 u79 79) u112 112)⟩,⟨(R u121 Z1270 121),Z2278,Z3881,(R Z5356 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15613 ok15613)
