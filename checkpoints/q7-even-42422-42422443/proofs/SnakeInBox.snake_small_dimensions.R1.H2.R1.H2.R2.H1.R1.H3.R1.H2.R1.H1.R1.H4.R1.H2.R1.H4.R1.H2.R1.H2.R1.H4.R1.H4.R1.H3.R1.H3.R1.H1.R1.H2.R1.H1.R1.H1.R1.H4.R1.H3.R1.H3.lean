import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s29913 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 108861986488346) (lf 90117)) (node (lf 30239724216359) (lf 1117018060839911524) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854107422429315212) (lf 113258154016822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941707) (lf 124809334964250) (lf 1941707) (lf 1941707))) (node (node (lf 1253521) (lf 112159112134684) (lf 127554489745446) (lf 1253521)) (node (lf 11142328842871013457934) (lf 8456159260) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14430134467) (lf 123152819290170) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 1044959920737026108) (lf 2056371) (lf 2056371))) (node (node (lf 5570256915) (lf 1116991671687872519) (lf 1818844) (lf 5570256915)) (node (lf 16711622809) (lf 136347898544156) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 8412724221582542372950) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 7231952416195958210572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15944730714125) (lf 1117004866700378188) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 1026919677798334516) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132933) (lf 1022418279878557708) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211569) (lf 7674566191972782178324) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138823) (lf 3359083) (lf 990888685782564896) (lf 1138823)) (node (lf 3825541159) (lf 8456634373) (lf 3825541159) (lf 3825541159)) (node (lf 122609439695047) (lf 1135030259721961526) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389501029) (lf 138003474546720) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 126452897726492) (lf 999902483717783608) (lf 10403045515)) (node (lf 98968060313746) (lf 1026932871938015260) (lf 98968060313746) (lf 98968060313746)) (node (lf 990910679371776148) (lf 1135043453861691450) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549861) (lf 15235416144) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836931263069331460) (lf 126450682740741) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16980091061) (lf 125351036928046) (lf 16980091061) (lf 16980091061)) (node (lf 1558312547386998810) (lf 1117015860944044122) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3514795) (lf 127552744914956) (lf 3514795) (lf 3514795))) (node (node (lf 14966595735) (lf 1135020364117164037) (lf 14966595735) (lf 14966595735)) (node (lf 7047159881) (lf 963869282344288308) (lf 7047159881) (lf 7047159881)) (node (lf 128108608413863) (lf 1022413881966198798) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 7305793440084505690132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3375481) (lf 8560226086891635212320) (lf 1155205)) (node (lf 15637815465) (lf 6040174620) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412305) (lf 1008918473160097850) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735119) (lf 1022413883576811558) (lf 8523735119) (lf 8523735119))) (node (node (lf 43433863553039) (lf 112155286683653) (lf 990910677894496316) (lf 43433863553039)) (node (lf 99517816152213) (lf 1026938369496236060) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419007622332438) (lf 1035940071998275660) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986667575) (lf 16846225512) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797335) (lf 117656804573242) (lf 2214797335) (lf 2214797335)) (node (lf 13356277955) (lf 117656200593454) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 1026943868799320160) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326223) (lf 7305658328797149446158) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777241) (lf 1117010364258517078) (lf 53328528777241) (lf 53328528777241)) (node (lf 6107521091) (lf 1026919679543509044) (lf 6107521091) (lf 6107521091)) (node (lf 62129454227529) (lf 1022407285298987028) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 7969741119849947774998) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204805) (lf 3441023) (lf 114360215797796) (lf 204805)) (node (lf 15906250917) (lf 1035926877187244060) (lf 15906250917) (lf 15906250917)) (node (lf 123709085556881) (lf 117653784674362) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 11811971120) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 98964972421172) (lf 127556503011396) (lf 5436088337)) (node (lf 11437512781245968695318) (lf 1117015860944044060) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076798002144061571222) (lf 113258154115150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521933528) (lf 82472767504396) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416458905) (lf 8456192005) (lf 12416458905) (lf 12416458905)) (node (lf 1630279) (lf 138546787516462) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 1135033558256975974) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490077) (lf 118756785979406) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 138547525812314) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301387) (lf 7516667958) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117020816129196200) (lf 1022418280549646358) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342673) (lf 127553416003606) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155655) (lf 3490145) (lf 122060555894810) (lf 155655)) (node (lf 88858040197222780681601030) (lf 125352782102533) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 43435743043599) (lf 117655261069366) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958091) (lf 15234973722) (lf 1958091) (lf 1958091))) (node (node (lf 1646745) (lf 117653515763719) (lf 999902483180912688) (lf 1646745)) (node (lf 62125695688721) (lf 6040272924) (lf 62125695688721) (lf 62125695688721)) (node (lf 14564352149) (lf 1035953265466703930) (lf 14564352149) (lf 14564352149)) (node (lf 9224480056518695862450) (lf 15235317828) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 9060171830) (lf 14161191059) (lf 14161191059)) (node (lf 11585104750433446281258) (lf 1026919677798285358) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123709622509721) (lf 8486529212276024311894) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548160517701820) (lf 999902480764993548) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537319477269) (lf 112158642372615) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489772093574) (lf 1135006070465839156) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229092) (lf 1022435872064864268) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 990882087907393556) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3285391) (lf 101165807632416) (lf 1204363)) (node (lf 7046766629) (lf 1135043454465704056) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297862) (lf 1117019159478976566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941733) (lf 15235022880) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 136348368306204) (lf 990910677626060856) (lf 1155085)) (node (lf 33538930286613) (lf 112158642372636) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269854576788) (lf 9150512914241415659596) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16443547829) (lf 1044959922616074328) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 8926396470) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548449) (lf 8456192046) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 125352782102618) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 6493929531958414721038) (lf 3227913) (lf 3227913))) (node (node (lf 10403111055) (lf 113258758389838) (lf 10403111055) (lf 10403111055)) (node (lf 15638012103) (lf 963869284760207412) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 1022431474152505358) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 118757188632596) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122887) (lf 3187075) (lf 122060555943968) (lf 122887)) (node (lf 3959808043) (lf 7516569628) (lf 3959808043) (lf 3959808043)) (node (lf 62127843418129) (lf 1117004865827602490) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040902862) (lf 1022425978204897318) (lf 16040902862) (lf 16040902862))) (node (node (lf 13892722831) (lf 8926216238) (lf 14765490236) (lf 13892722831)) (node (lf 134702591025317) (lf 1135024762163740700) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 112158642667596) (lf 122610110881943) (lf 122610110881943)) (node (lf 136356019618006) (lf 990869992742436876) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 3825410069) (lf 125353386082362) (lf 3825410069) (lf 3825410069)) (node (lf 1613893) (lf 138546787336238) (lf 1613893) (lf 1613893)) (node (lf 123710025212065) (lf 1135030259722092640) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277077) (lf 7674638246268285353998) (lf 3277077) (lf 3277077))) (node (node (lf 10625756950164750401552) (lf 117656200593413) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13893198019) (lf 1135006070466281524) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642281) (lf 1130511268542185492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 990893083158052886) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598033) (lf 9060139013) (lf 8560081975002093977638) (lf 598033)) (node (lf 15906349221) (lf 98964502642716) (lf 15906349221) (lf 15906349221)) (node (lf 1008921229322190992) (lf 1117010363385823290) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 111830139851395718072385586) (lf 1022420481854636088) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 963869282075574277) (lf 14899789894) (lf 14026940559)) (node (lf 66524279136309) (lf 125351842578460) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 9298185947122674466894) (lf 1777753) (lf 1777753)) (node (lf 1121531562716496056) (lf 7674539165976971395084) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269787) (lf 927853678659469317) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 138546921832494) (lf 56630687948871) (lf 56630687948871)) (node (lf 811075) (lf 1135033558391292006) (lf 811075) (lf 811075)) (node (lf 3244321) (lf 5903633724897170210836) (lf 3244321) (lf 3244321))) (node (node (lf 10773348921001831055364) (lf 1026943867054456837) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306155323589) (lf 927853678659469366) (lf 130306155323589) (lf 130306155323589)) (node (lf 893003) (lf 1022435872735952918) (lf 893003) (lf 893003)) (node (lf 3178841) (lf 990879889286758426) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 127553684439066) (lf 286731)) (node (lf 92370185240710) (lf 126452897808486) (lf 92370185240710) (lf 92370185240710)) (node (lf 12322920480632667160590) (lf 125351037190198) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056395) (lf 1022413883174158368) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 9060433948) (lf 108863462883376) (lf 1006739467)) (node (lf 1450129) (lf 7516667932) (lf 1450129) (lf 1450129)) (node (lf 14832836757) (lf 125352782102586) (lf 14832836757) (lf 14832836757)) (node (lf 8121131061) (lf 124809469542470) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013756563) (lf 117653515976709) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 117653515976750) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711885001) (lf 1035945570495938646) (lf 16711885001) (lf 16711885001)) (node (lf 210015244730486) (lf 8560172032700990390284) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 10478020865789331144716) (lf 1008919575289135182) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5436416071) (lf 918833286070501428) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 15234859020) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 7674638249566820237332) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3457393) (lf 999902482107170848) (lf 1597587)) (node (lf 11342766245) (lf 138547391611004) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125265038) (lf 138546787516470) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1022418281489170468) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 138546786828295) (lf 14899675192) (lf 9887797105876965343236)) (node (lf 93091568025198314593337380) (lf 1026933971449659420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 9150548943038434689100) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147495) (lf 1802339) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777027746147745798) (lf 138547391594550) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685090993) (lf 1008919572671741998) (lf 12685090993) (lf 12685090993)) (node (lf 15101321423) (lf 136347495825498) (lf 15101321423) (lf 15101321423)) (node (lf 3195149) (lf 6493974567954688507918) (lf 3195149) (lf 3195149))) (node (node (lf 14966546575) (lf 1008923973335646294) (lf 14966546575) (lf 14966546575)) (node (lf 14564335817) (lf 1135006070466101300) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 9530269710) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 84672461881366) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 3416479) (lf 127554087092256) (lf 1171591)) (node (lf 1400971) (lf 98959670804508) (lf 1400971) (lf 1400971)) (node (lf 101553901283135817486237712) (lf 113255738097722) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 1044959919260631078) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 126450682675205) (lf 108864805060676) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 126450683035676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 963883575995449422) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466164312) (lf 5903624713299868942348) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5973155865) (lf 126452897726522) (lf 5973155865) (lf 5973155865)) (node (lf 11953940561512800755716) (lf 1135030259721961518) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123709890961617) (lf 1135030259856408672) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 7674674275065304383502) (lf 3211543) (lf 3211543))) (node (node (lf 15100813457) (lf 125351037190149) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 1135006070600597556) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 124809469132820) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457357) (lf 7305793441184017317910) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187975) (lf 138547525812229) (lf 999902482509824038) (lf 1187975)) (node (lf 1062946280492531852) (lf 117653515976732) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 6107619411) (lf 125351037190202) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 1022435875017654328) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 1026919680013271092) (lf 122060556337232) (lf 11879587985)) (node (lf 94300641405253634983526424) (lf 126451354222620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882073) (lf 9298276019115222040654) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007707) (lf 6936696424625011425292) (lf 1007707) (lf 1007707))) (node (node (lf 50031738707987) (lf 112159112249420) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217821735768226848774) (lf 1116991671687888948) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859779) (lf 1135043453995942008) (lf 1859779) (lf 1859779)) (node (lf 3260709) (lf 6493947549655459119124) (lf 3260709) (lf 3260709))) (node (node (lf 12148056227) (lf 123154363039840) (lf 12148056227) (lf 12148056227)) (node (lf 130306155323533) (lf 1135019264605519926) (lf 130306155323533) (lf 130306155323533)) (node (lf 909355) (lf 15234940950) (lf 909355) (lf 909355)) (node (lf 3342681) (lf 7674638252865355120666) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 990883188224344096) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 1135033558256893957) (lf 126455045701766) (lf 126455045701766)) (node (lf 131405666967751) (lf 8456454198) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 1022425977802244128) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 125351036682245) (lf 14765391920) (lf 9597722763)) (node (lf 3959873587) (lf 927853678659469340) (lf 3959873587) (lf 3959873587)) (node (lf 14832672917) (lf 126452293746746) (lf 14832672917) (lf 14832672917)) (node (lf 16980582645) (lf 124809335406672) (lf 16980582645) (lf 16980582645))) (node (node (lf 29139004497941) (lf 123154228576310) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860061) (lf 113254932627502) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150593986187843141784) (lf 1117010363788755030) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3195139) (lf 118756651761676) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 113258624057422) (lf 1319067) (lf 1319067)) (node (lf 5973286981) (lf 927840485325258804) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 1022401787338113038) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211577) (lf 7674692292762348781588) (lf 3211577) (lf 3211577)))) (node (node (node (lf 106501) (lf 3391859) (lf 107762877497376) (lf 106501)) (node (lf 11879653541) (lf 3892690972) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434573) (lf 138546921832502) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 1022435873675477028) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758472331) (lf 8455946247) (lf 7969930291925018607676) (lf 13758472331)) (node (lf 101716973740197) (lf 1135020364117164060) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419557713788998) (lf 9150593979034708475980) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800663) (lf 1818723) (lf 8523800663) (lf 8523800663))) (node (node (lf 14429642899) (lf 9060728886) (lf 14429642899) (lf 14429642899)) (node (lf 103366442483872) (lf 1008923970718318638) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332287299617) (lf 136347898544218) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211535) (lf 87970459942926) (lf 3211535) (lf 3211535))) (node (node (lf 1826967) (lf 117655261069317) (lf 1826967) (lf 1826967)) (node (lf 5302231115) (lf 1008905281033994292) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243913) (lf 1022399588717477908) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227973) (lf 87970996813846) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204807) (lf 3539325) (lf 96768029491236) (lf 204807)) (node (lf 11476967565) (lf 963869282075574300) (lf 11476967565) (lf 11476967565)) (node (lf 114912858316945) (lf 113257214492730) (lf 114912858316945) (lf 114912858316945)) (node (lf 958547) (lf 1022431476434206768) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 138546786975749) (lf 8560262135479863541828) (lf 2214731789)) (node (lf 31339772796951) (lf 8456454172) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976533143) (lf 9298122896727891165262) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456473) (lf 7231790286609372577804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877015) (lf 136348502523962) (lf 14563877015) (lf 14563877015)) (node (lf 13758963909) (lf 125352782102574) (lf 13758963909) (lf 13758963909)) (node (lf 1013431976714764496) (lf 125352782200932) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326231) (lf 103363622961166) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 8926396506) (lf 2617548835) (lf 2617548835)) (node (lf 100344827885064449117683724) (lf 6040272950) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1117020816129425608) (lf 1022401787874983958) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440975) (lf 118757322850326) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187973) (lf 3624108039) (lf 118758396592166) (lf 1187973)) (node (lf 26941189349391) (lf 126450682740764) (lf 26941189349391) (lf 26941189349391)) (node (lf 12470404365078690807826) (lf 138546787336250) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023635) (lf 1022425979681292348) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 98963563118597) (lf 127557308317776) (lf 1204243)) (node (lf 16711622837) (lf 136347495825436) (lf 16711622837) (lf 16711622837)) (node (lf 12691900403601495359512) (lf 117655261102166) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436586065756268) (lf 7231862344203410636812) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403070090) (lf 1035940073407561804) (lf 10403070090) (lf 10403070090)) (node (lf 127008023060679) (lf 927840484519788596) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280644) (lf 1022401787203895308) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260711) (lf 84672327663636) (lf 3260711) (lf 3260711))) (node (node (lf 15369314469) (lf 125351842578437) (lf 15369314469) (lf 15369314469)) (node (lf 8707854109071898132676) (lf 1008919572671742006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133264657432618) (lf 1022420479841370138) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473755) (lf 7674692296060883664922) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 990906277566218266) (lf 155653)) (node (lf 56628003282983) (lf 1117018059967332359) (lf 56628003282983) (lf 56628003282983)) (node (lf 8707854109071898083468) (lf 117653784674358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941675) (lf 138003474497562) (lf 1941675) (lf 1941675))) (node (node (lf 1384593) (lf 112159246352412) (lf 8560118009296671146032) (lf 1384593)) (node (lf 11142328842320922066958) (lf 112155286781980) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 1117015860944044090) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 15235252284) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1135006071070359604) (lf 15571058792) (lf 10134659219)) (node (lf 1116994424494424216) (lf 138546921832476) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711885015) (lf 1008923971792142422) (lf 16711885015) (lf 16711885015)) (node (lf 139104127525053) (lf 101164465455116) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537051025429) (lf 1135019264605519877) (lf 33537051025429) (lf 33537051025429)) (node (lf 7896134315035445444742) (lf 1035926877187293236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644005) (lf 1022420478901846028) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244337) (lf 7969714097152671875092) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3391851) (lf 96767761055776) (lf 1204359)) (node (lf 7046766631) (lf 8926511216) (lf 7046766631) (lf 7046766631)) (node (lf 131406606491847) (lf 123153758814262) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389501005) (lf 124809469231136) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476885643) (lf 8926396444) (lf 103366441533496) (lf 11476885643)) (node (lf 1482805) (lf 112157702848540) (lf 1482805) (lf 1482805)) (node (lf 1098999269854691476) (lf 136347898544186) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2072821) (lf 16846028880) (lf 2072821) (lf 2072821))) (node (node (lf 10268876947) (lf 126452763508790) (lf 10268876947) (lf 10268876947)) (node (lf 2072765) (lf 7516667950) (lf 2072765) (lf 2072765)) (node (lf 12765696388194831515674) (lf 1135030259721961562) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 81373390077966) (lf 3383707) (lf 3383707))) (node (node (lf 1319055) (lf 1135020364855738446) (lf 1319055) (lf 1319055)) (node (lf 13490512069) (lf 963869283820683316) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 1022418280012775438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 107762072190996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3408249) (lf 114359947362336) (lf 1220741)) (node (lf 15637881001) (lf 123151745138716) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434513) (lf 1026932871938015290) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 1022418281623388198) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961448974183116652550) (lf 117653515911173) (lf 118759872987196) (lf 9961448974183116652550)) (node (lf 103916265447589) (lf 1035945568885194780) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 9150621000632472748108) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 5903597691702104670220) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 9060433978) (lf 3825410071) (lf 3825410071)) (node (lf 13624713411) (lf 123151745499182) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 9298194964217533874272) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 91268994875406) (lf 3178773) (lf 3178773))) (node (node (lf 1297054836503805968) (lf 1117010364392734806) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13893214411) (lf 1035926877858742324) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738633) (lf 1022408384810631188) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211591) (lf 8560036930209727168534) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598021) (lf 3473791) (lf 14765293604) (lf 598021)) (node (lf 12685025421) (lf 98963563118620) (lf 12685025421) (lf 12685025421)) (node (lf 1008921229322191048) (lf 1008923970718318650) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811091) (lf 15235153968) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 98965106671668) (lf 114362497499206) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 1135030259721961500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 1008919573745631310) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521933496) (lf 5903651734897633214476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563942553) (lf 8926511162) (lf 14563942553) (lf 14563942553)) (node (lf 47834058006599) (lf 8456634414) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013430876934635680) (lf 126452293828710) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522845) (lf 14765113358) (lf 3522845) (lf 3522845))) (node (node (lf 8338730055520019054755) (lf 8456454149) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 136347495383094) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020815994978472) (lf 1022420479572934678) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342675) (lf 6493974574551758274586) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 1044956070164627482) (lf 286727)) (node (lf 88859811084653856798556166) (lf 125353252077668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920481182758551622) (lf 1117010363385823286) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958059) (lf 16845586458) (lf 1958059) (lf 1958059))) (node (node (lf 1646761) (lf 117656804573212) (lf 103365904662576) (lf 1646761)) (node (lf 1369121227842846736) (lf 123151745237020) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14832787605) (lf 125351842578490) (lf 14832787605) (lf 14832787605)) (node (lf 2007157) (lf 16845930564) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 112155286749189) (lf 10403111059) (lf 10403111059)) (node (lf 11585104750433446281242) (lf 98963563118638) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 136903762043081) (lf 1026938371241181270) (lf 136903762043081) (lf 136903762043081)) (node (lf 9335178535360133824700) (lf 103363488743436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537319477261) (lf 963883579015348302) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486466157489704943750) (lf 98964502691892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8707908163813707907236) (lf 124809334849548) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 90169885884436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3375473) (lf 7674692299359418548256) (lf 1335435)) (node (lf 3825606697) (lf 1135043454599921784) (lf 3825606697) (lf 3825606697)) (node (lf 8191291231262545068174) (lf 1135033558256894006) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484301) (lf 16845635616) (lf 16980484301) (lf 16980484301))) (node (node (lf 42333143965709) (lf 136347495137287) (lf 118759604551736) (lf 42333143965709)) (node (lf 31339638464533) (lf 963883575726948380) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 9298086866831360507980) (lf 1761367) (lf 1761367)) (node (lf 2007221) (lf 15235481688) (lf 2007221) (lf 2007221))) (node (node (lf 1237015) (lf 9060614198) (lf 1237015) (lf 1237015)) (node (lf 1515697) (lf 963882476215304238) (lf 1515697) (lf 1515697)) (node (lf 138553499295948) (lf 126451354222682) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260681) (lf 7305586271203111387150) (lf 3260681) (lf 3260681))) (node (node (lf 1269911) (lf 117653784674309) (lf 1269911) (lf 1269911)) (node (lf 14027399365) (lf 1026919677798596660) (lf 14027399365) (lf 14027399365)) (node (lf 8781695141208057757862) (lf 1022435872199081998) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 14765162516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3219847) (lf 1044956070567280672) (lf 188423)) (node (lf 3959775267) (lf 136347495284764) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192777) (lf 1135019264605519930) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 1022431475763118118) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706443) (lf 123154228576302) (lf 1044957171957956668) (lf 13892706443)) (node (lf 103915996881045) (lf 117656200593436) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 9298276018015710412876) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 78074720927756) (lf 2039929) (lf 2039929))) (node (node (lf 5972893717) (lf 126450682773509) (lf 5972893717) (lf 5972893717)) (node (lf 11953832472922519257092) (lf 8456454190) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025179345) (lf 123153758945376) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293461) (lf 7969786151448175050766) (lf 3293461) (lf 3293461))) (node (node (lf 1319065) (lf 117656200593415) (lf 1319065) (lf 1319065)) (node (lf 13893197963) (lf 98964503134260) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 1022425976996937748) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375437) (lf 101165136543766) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335897) (lf 8926216199) (lf 96768163708966) (lf 335897)) (node (lf 15906349197) (lf 3892756508) (lf 15906349197) (lf 15906349197)) (node (lf 1008921229322158224) (lf 1135024762163740730) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023669) (lf 1022424879901212728) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 963869285229969460) (lf 127556637229126) (lf 10805715085)) (node (lf 66524279136297) (lf 1117018059967332380) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348809) (lf 1035941172449427534) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121530463204868280) (lf 990876589812301836) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 50029725442067) (lf 927853682350473292) (lf 50029725442067) (lf 50029725442067)) (node (lf 98530627489893313900199942) (lf 98959939256372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811043) (lf 1135043453861691504) (lf 811043) (lf 811043)) (node (lf 3277089) (lf 6789077440436839301140) (lf 3277089) (lf 3277089))) (node (node (lf 88255274414891845003001860) (lf 1026943869403299936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724033677) (lf 963882476215304246) (lf 114912724033677) (lf 114912724033677)) (node (lf 892971) (lf 124809334931478) (lf 892971) (lf 892971)) (node (lf 3211609) (lf 87971265249306) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 6493992592248802672672) (lf 548875)) (node (lf 1035920284480454790) (lf 1117019159478976517) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858300615) (lf 7516930102) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056363) (lf 1022418281220735008) (lf 2056363) (lf 2056363))) (node (node (lf 1812045835) (lf 123151744991237) (lf 990906279042613296) (lf 1812045835)) (node (lf 1466419) (lf 136347495383068) (lf 1466419) (lf 1466419)) (node (lf 16443449541) (lf 126451354222650) (lf 16443449541) (lf 16443449541)) (node (lf 8389566565) (lf 1044959921408114758) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 117656670355510) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 7516635182) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 1135024762163953750) (lf 16711884953) (lf 16711884953)) (node (lf 210015244730478) (lf 107761535320076) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10478020867438799912972) (lf 1026933971449659397) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5973286983) (lf 918833287546896436) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 16845471756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473719) (lf 96766955749396) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3482023) (lf 103364830920736) (lf 1597603)) (node (lf 11879653543) (lf 138547525828732) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092016033906830) (lf 8456634422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 1022420480512458788) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797112474236461060) (lf 138547525812252) (lf 7674728343549600366652) (lf 9887797112474236461060)) (node (lf 93091568025198314593337364) (lf 1035941170838618140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 963882478899740748) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 1859804) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 138547525812278) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685090977) (lf 1135020364117164078) (lf 12685090977) (lf 12685090977)) (node (lf 14967038159) (lf 138546787516506) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 7674566188674247294990) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 1026938369496236037) (lf 1826971) (lf 1826971)) (node (lf 15638077641) (lf 98964502954036) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243941) (lf 15234875406) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 6789122477532624715798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3441021) (lf 91270471270436) (lf 1237127)) (node (lf 11879669925) (lf 98959939239964) (lf 11879669925) (lf 11879669925)) (node (lf 101553901350691461298454544) (lf 1008919572671742010) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 15235072038) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 7516569605) (lf 7969930296323065118788) (lf 2214731791)) (node (lf 9002839869819446395028) (lf 7516930076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 8265105228598277226574) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466164280) (lf 6051198665889813790732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893333) (lf 8926396474) (lf 10268893333) (lf 10268893333)) (node (lf 13758931139) (lf 123153758814254) (lf 13758931139) (lf 13758931139)) (node (lf 123709890961569) (lf 9150621013826612281444) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 101164599672846) (lf 3227927) (lf 3227927))) (node (node (lf 1843361) (lf 125353251864666) (lf 1843361) (lf 1843361)) (node (lf 44535388872717) (lf 112155286782006) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 1044959918052671508) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490125) (lf 107762206408726) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253511) (lf 9060728837) (lf 8560136018197622521894) (lf 1253511)) (node (lf 1062952877965000844) (lf 6040240156) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5839151171) (lf 126450683035706) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 124809469427768) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 1026919677798285319) (lf 14765654096) (lf 14027071633)) (node (lf 11511308765289750265880) (lf 1117019159478976540) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769417) (lf 1117005965742243918) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007675) (lf 7674566187574735667212) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707979) (lf 1026932871938015237) (lf 50031738707979) (lf 50031738707979)) (node (lf 113812943986883) (lf 1135006070465806388) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859747) (lf 1022395190134030348) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 6936669407425293664276) (lf 3309861) (lf 3309861))) (node (node (lf 15369281699) (lf 1035953265466703877) (lf 15369281699) (lf 15369281699)) (node (lf 130306960629957) (lf 112158642372662) (lf 130306960629957) (lf 130306960629957)) (node (lf 811083) (lf 16845553686) (lf 811083) (lf 811083)) (node (lf 3359067) (lf 990888685379911706) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3539303) (lf 91270202834976) (lf 1138821)) (node (lf 1384489) (lf 138546787516421) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 1026943867054456886) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194661) (lf 1022431475360464928) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403029131) (lf 125353251864604) (lf 14899609648) (lf 10403029131)) (node (lf 3691405347) (lf 963882476215304220) (lf 3691405347) (lf 3691405347)) (node (lf 16443482261) (lf 136347495825466) (lf 16443482261) (lf 16443482261)) (node (lf 16712114405) (lf 124809469624400) (lf 16712114405) (lf 16712114405))) (node (node (lf 83417800140907063963435012) (lf 123154362794038) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570810909) (lf 117653516009518) (lf 68723570810909) (lf 68723570810909)) (node (lf 50033349713947) (lf 1135024762298269782) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 122060555780108) (lf 3260675) (lf 3260675))) (node (node (lf 14966595739) (lf 113258758275150) (lf 14966595739) (lf 14966595739)) (node (lf 7047028805) (lf 927840486801653812) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 1022405085873045518) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227961) (lf 7969840197942238478356) (lf 3227961) (lf 3227961)))) (node (node (node (lf 172037) (lf 3424627) (lf 990900780410650656) (lf 172037)) (node (lf 12416524453) (lf 112155286683676) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412361) (lf 927853678659469370) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735143) (lf 124809469263908) (lf 8523735143) (lf 8523735143))) (node (node (lf 13758505101) (lf 9060728860) (lf 990906279847919676) (lf 13758505101)) (node (lf 101716973740181) (lf 113258154016796) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788950) (lf 9298167931624653324364) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800631) (lf 1859806) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 112159112134714) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1597507) (lf 117655261069358) (lf 1597507) (lf 1597507)) (node (lf 193520556769360) (lf 138546921832538) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244303) (lf 6493992582353198022670) (lf 3244303) (lf 3244303))) (node (node (lf 1826959) (lf 117656670568534) (lf 1826959) (lf 1826959)) (node (lf 5167996995) (lf 8486529193584326639668) (lf 5167996995) (lf 5167996995)) (node (lf 62129454243881) (lf 1022401787740766228) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260741) (lf 7231862349700968775702) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335879) (lf 3359103) (lf 8560118002699601379364) (lf 335879)) (node (lf 12684976269) (lf 98962086723612) (lf 12684976269) (lf 12684976269)) (node (lf 123709085573321) (lf 1117005965339246650) (lf 123709085573321) (lf 123709085573321)) (node (lf 958515) (lf 124809335144496) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 138547391594542) (lf 118760409858116) (lf 3288473613)) (node (lf 31339772698647) (lf 1026943867054456860) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 963883578411368526) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 7674512144379207122956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805780629) (lf 138546787074053) (lf 10805780629) (lf 10805780629)) (node (lf 15369576645) (lf 1117019159478976558) (lf 15369576645) (lf 15369576645)) (node (lf 8302034753247350751392) (lf 9298276031209849946212) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195163) (lf 107761669537806) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 136347495645189) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688531386380) (lf 123151745237046) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1117020816129425576) (lf 1022405086409916438) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457359) (lf 122060555862038) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253509) (lf 9060139036) (lf 122060555993126) (lf 1253509)) (node (lf 26941189316623) (lf 7516635164) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 8456454202) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 936852083230507068) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 98964972896308) (lf 14765719640) (lf 1543675923)) (node (lf 136901614280873) (lf 138546787516444) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297584074776) (lf 1117010363385856086) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020088513050675347516) (lf 91268860657676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18143888236565) (lf 112157702848517) (lf 18143888236565) (lf 18143888236565)) (node (lf 118211393151171) (lf 963869282075623476) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280612) (lf 1022405085738827788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 6493974571253223391252) (lf 3309863) (lf 3309863))) (node (node (lf 15369412773) (lf 125353251962980) (lf 15369412773) (lf 15369412773)) (node (lf 8117504253868195217548) (lf 113257214492726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 1022425977399590938) (lf 1958125) (lf 1958125)) (node (lf 3490139) (lf 7969840201240773361690) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 114359544709146) (lf 548869)) (node (lf 30239724199971) (lf 1135032458745249797) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 1008923970718318646) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 124809469181978) (lf 1958115) (lf 1958115))) (node (node (lf 1646737) (lf 113258757996572) (lf 101166881374256) (lf 1646737)) (node (lf 1450033) (lf 113254932627484) (lf 1450033) (lf 1450033)) (node (lf 14832836819) (lf 1135030259721961530) (lf 14832836819) (lf 14832836819)) (node (lf 1859763) (lf 16845865020) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 98964502642693) (lf 15571075176) (lf 10403094675)) (node (lf 33539064487963) (lf 98959939239982) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 9298167937122211463254) (lf 14564384921) (lf 14564384921)) (node (lf 1139548161054703836) (lf 7674692288364302270476) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537051025421) (lf 1135019265209892940) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486430125394151096454) (lf 98963563167796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 1022425976460066828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260721) (lf 87970862596116) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335431) (lf 3457387) (lf 7969822190140798730272) (lf 1335431)) (node (lf 3288670245) (lf 8456634375) (lf 3288670245) (lf 3288670245)) (node (lf 122609439662223) (lf 1035953265466703926) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484325) (lf 1044959918857977888) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624369291) (lf 9060614172) (lf 107764488110136) (lf 13624369291)) (node (lf 31339638579221) (lf 1117004865827602460) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098997070428668052) (lf 138546921832506) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549813) (lf 124809335472216) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 126452897726518) (lf 12147925139) (lf 12147925139)) (node (lf 1548473) (lf 136347495383086) (lf 1548473) (lf 1548473)) (node (lf 15101305037) (lf 123153758814298) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 5903633721598635327502) (lf 3178761) (lf 3178761))) (node (node (lf 14966595727) (lf 113258154016773) (lf 14966595727) (lf 14966595727)) (node (lf 14027399367) (lf 9150548929844295155764) (lf 14027399367) (lf 14027399367)) (node (lf 135805189808295) (lf 1022420479036063758) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440955) (lf 108861583835156) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 3424633) (lf 990910676015448096) (lf 1351813)) (node (lf 8560118009301034123428) (lf 125351036829724) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843418185) (lf 1035940071326974010) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449731119) (lf 1022420480646676518) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593089371192508422) (lf 117656670355502) (lf 122060556173372) (lf 9961593089371192508422)) (node (lf 103916265447573) (lf 117655261069340) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 1035940072937799756) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 6493893502061884063756) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893719) (lf 123154362794042) (lf 5972893719) (lf 5972893719)) (node (lf 13624729795) (lf 7516930094) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 1035951068054077536) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195157) (lf 6789194530728616263694) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164750401552) (lf 1135024762163740677) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758980291) (lf 9150620987438333214772) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738601) (lf 1022418280415428628) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227975) (lf 91269531746326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204817) (lf 3506559) (lf 14899511332) (lf 204817)) (node (lf 15906250893) (lf 1116991671687872540) (lf 15906250893) (lf 15906250893)) (node (lf 8265082710607389065360) (lf 1035945568885194810) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 11812167728) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 918833285130780677) (lf 122060556255302) (lf 9731956877)) (node (lf 1515577) (lf 123153758814236) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 9298167932724164952142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521802424) (lf 6493947545257412608012) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139161) (lf 8456192007) (lf 14564139161) (lf 14564139161)) (node (lf 56630151028807) (lf 1135043453861691438) (lf 56630151028807) (lf 56630151028807)) (node (lf 827491) (lf 9298276032309361573990) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 14899331086) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 8926511194) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 138546787074102) (lf 121509793849485) (lf 121509793849485)) (node (lf 909421) (lf 1022425977131155478) (lf 909421) (lf 909421)) (node (lf 3424599) (lf 6936696432321592819738) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 14765211674) (lf 548871)) (node (lf 88859811120682653817520134) (lf 125353386295396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364581849158054887438) (lf 1135024762163740726) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859787) (lf 1022407286104293408) (lf 1859787) (lf 1859787))) (node (node (lf 7379454317793767374980) (lf 6040027141) (lf 7969876242132420296752) (lf 7379454317793767374980)) (node (lf 1369155862660448272) (lf 125351036928028) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14832836805) (lf 1117018059967332410) (lf 14832836805) (lf 14832836805)) (node (lf 8389599349) (lf 1022431477910601798) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 113258623778870) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446215706) (lf 1135006070465789998) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 136903762043033) (lf 1035945569556414550) (lf 136903762043033) (lf 136903762043033)) (node (lf 1720444884832141422) (lf 7969876222341210996748) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537050976269) (lf 113255738097669) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 7600977391653600460852) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 124809469067276) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 91269397528596) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3408241) (lf 7969840204539308245024) (lf 1597579)) (node (lf 7046832169) (lf 136347898544133) (lf 7046832169) (lf 7046832169)) (node (lf 8781587041621250719886) (lf 126452293746742) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2072813) (lf 1022408385884373028) (lf 2072813) (lf 2072813))) (node (node (lf 9887580933094851559428) (lf 136348502523932) (lf 14765457464) (lf 9887580933094851559428)) (node (lf 64325255864341) (lf 113255738097692) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 927853681880711244) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 16846094424) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 136348368306230) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515681) (lf 112156226453550) (lf 1515681) (lf 1515681)) (node (lf 123710025162959) (lf 1135033558256894042) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293449) (lf 82472901722126) (lf 3293449) (lf 3293449))) (node (node (lf 14966546583) (lf 117656670388310) (lf 14966546583) (lf 14966546583)) (node (lf 14564270277) (lf 98963563429940) (lf 14564270277) (lf 14564270277)) (node (lf 9076843046387410583718) (lf 124809334865934) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244349) (lf 14899380244) (lf 3244349) (lf 3244349)))) (node (node (node (lf 319495) (lf 3375485) (lf 14765260832) (lf 319495)) (node (lf 3959775243) (lf 138546786975772) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192721) (lf 112158642372666) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 1022435873809694758) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927820697673220230) (lf 125351036829701) (lf 14899707964) (lf 927820697673220230)) (node (lf 6936804533563976614036) (lf 123151745499164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1117004866230616140) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077785) (lf 5534689831825006821388) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3825475609) (lf 126452763508794) (lf 3825475609) (lf 3825475609)) (node (lf 97926681079912863791333380) (lf 1035951066443415598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179297) (lf 9298276029010826690656) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326229) (lf 8560081961807954444302) (lf 3326229) (lf 3326229))) (node (node (lf 15100813465) (lf 123154228576346) (lf 15100813465) (lf 15100813465)) (node (lf 1679437) (lf 9298276004821570879540) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 1022431474555158548) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391821) (lf 999902481436082198) (lf 3391821) (lf 3391821)))) (node (node (node (lf 598057) (lf 9060614149) (lf 8560118003799113007142) (lf 598057)) (node (lf 846773498378748044) (lf 112155286749212) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1008921229187940496) (lf 117656200593466) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056437) (lf 1022425979412856888) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 98962086723589) (lf 8560262142076933308496) (lf 11879456909)) (node (lf 66524279136281) (lf 1135032458745249820) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769431) (lf 1135020364117442638) (lf 66526963769431) (lf 66526963769431)) (node (lf 1024123) (lf 84671790792716) (lf 1024123) (lf 1024123))) (node (node (lf 50029725442059) (lf 963882476215304197) (lf 50029725442059) (lf 50029725442059)) (node (lf 98531217785703672605851654) (lf 1008905279020384308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876195) (lf 136347898544240) (lf 1876195) (lf 1876195)) (node (lf 3178789) (lf 82473304375316) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927599102173188) (lf 1035951068658057312) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 130306960662733) (lf 1008918473160097846) (lf 130306960662733) (lf 130306960662733)) (node (lf 909411) (lf 124809469149206) (lf 909411) (lf 909411)) (node (lf 3227993) (lf 90170288537626) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 90170691190816) (lf 286739)) (node (lf 1035920284480454790) (lf 1117019160351539302) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858300559) (lf 136347495645238) (lf 114912858300559) (lf 114912858300559)) (node (lf 1663147) (lf 1022420480244023328) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 123151744991239) (lf 114361021104176) (lf 1812062219)) (node (lf 3691421747) (lf 138546787074076) (lf 3691421747) (lf 3691421747)) (node (lf 14564237461) (lf 1117019159478976570) (lf 14564237461) (lf 14564237461)) (node (lf 8389566517) (lf 15235334214) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 6040240133) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064504349) (lf 138546787041326) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904298930377) (lf 117656200806486) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884832141422) (lf 108861046964236) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805797015) (lf 1035941173053407310) (lf 10805797015) (lf 10805797015)) (node (lf 7047028807) (lf 918833288486420532) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 1022398488803180558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522871) (lf 7969822183543728963604) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7969876233336327274528) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 98959536537628) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 1135043453861691446) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 1022425978070679588) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731940491) (lf 8455946245) (lf 107764756545596) (lf 9731940491)) (node (lf 93091568007182266614972436) (lf 113257214492700) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 47834326425623) (lf 1135019264605634636) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 2056412) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044238889312262) (lf 8456159237) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685025441) (lf 113258154016814) (lf 12685025441) (lf 12685025441)) (node (lf 123160269340878) (lf 8456634458) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260685) (lf 7969714093854136991758) (lf 3260685) (lf 3260685))) (node (node (lf 1237135) (lf 1026938371845161046) (lf 1237135) (lf 1237135)) (node (lf 15638143177) (lf 1008905280094470196) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 9530466318) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 7969714098252183502870) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3473789) (lf 6789194542823244169252) (lf 1368199)) (node (lf 11879669901) (lf 918833285130780700) (lf 11879669901) (lf 11879669901)) (node (lf 101553901350691461164236816) (lf 1026933971449659450) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974965) (lf 1022418282294476848) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 8926396462) (lf 8560226106682844512324) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 136347495645212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 963883577471844430) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466033208) (lf 6493920523659648335884) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780631) (lf 9060614202) (lf 10805780631) (lf 10805780631)) (node (lf 125907840311491) (lf 1035953265466703918) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 9298194966416557129828) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 990895281644470286) (lf 3277079) (lf 3277079))) (node (node (lf 15100813457) (lf 126450683035653) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531386436) (lf 113254932627510) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835899593) (lf 15234924564) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359055) (lf 108861718052886) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384583) (lf 98965106622492) (lf 103365233573926) (lf 1384583)) (node (lf 1062952877562298508) (lf 123151745204252) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6107586627) (lf 7516930106) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 1044959920468590648) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 1035926877187244037) (lf 1044957173300133968) (lf 14027202705)) (node (lf 11511308765289616048152) (lf 1135033558256893980) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 1135020364251758670) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072827) (lf 990879888347234316) (lf 2072827) (lf 2072827))) (node (node (lf 10404224881745549475850) (lf 1026932874152804428) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 118210990497987) (lf 98964502659124) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 1022398488668962828) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 7674539170375017906196) (lf 3162407) (lf 3162407))) (node (node (lf 125906229436579) (lf 1035953267547095140) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793800333) (lf 963883575726948406) (lf 121509793800333) (lf 121509793800333)) (node (lf 811051) (lf 1022405086678351898) (lf 811051) (lf 811051)) (node (lf 3391835) (lf 96767358402586) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 7674638256163890004000) (lf 1204357)) (node (lf 2751782949) (lf 138547391594608) (lf 2751782949) (lf 2751782949)) (node (lf 122609573945487) (lf 123152819290166) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389533805) (lf 1022435873407041568) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 125353386082332) (lf 127555160834096) (lf 11476770955)) (node (lf 12148170915) (lf 112156226453532) (lf 12148170915) (lf 12148170915)) (node (lf 16443285653) (lf 138546787516474) (lf 16443285653) (lf 16443285653)) (node (lf 2040053) (lf 1044959922079203408) (lf 2040053) (lf 2040053))) (node (node (lf 10182728842672787832836) (lf 125351036895237) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1423205656064065564) (lf 6040272942) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1558312547387064394) (lf 1026943867054456922) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293443) (lf 14765096972) (lf 3293443) (lf 3293443))) (node (node (lf 10805764239) (lf 1117005965339246597) (lf 10805764239) (lf 10805764239)) (node (lf 5973352521) (lf 9298086853637220974644) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 1022407284896333838) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277113) (lf 999902481301864468) (lf 3277113) (lf 3277113)))) (node (node (node (lf 303109) (lf 3539315) (lf 108862389141536) (lf 303109)) (node (lf 15637749925) (lf 113254932529180) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434569) (lf 963882476215304250) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 1044959919126413348) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 8925954094) (lf 999913479102660668) (lf 918813498284261508)) (node (lf 103915996995749) (lf 117653784674332) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511405016791359471638) (lf 1008918475173527628) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798679) (lf 2056414) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 112159246352442) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 1117010363385823278) (lf 4765294659) (lf 4765294659)) (node (lf 193520556769312) (lf 8486529217773582450784) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260687) (lf 90169483231246) (lf 3260687) (lf 3260687))) (node (node (lf 999887088542466190) (lf 117656804786262) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 6107537483) (lf 1026919678603984948) (lf 6107537483) (lf 6107537483)) (node (lf 66527500754985) (lf 1022405086275698708) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 90170020102166) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598023) (lf 3383707) (lf 101166076067876) (lf 598023)) (node (lf 12685025445) (lf 1008905279020367900) (lf 12685025445) (lf 12685025445)) (node (lf 123709085573265) (lf 1135020364117164090) (lf 123709085573265) (lf 123709085573265)) (node (lf 974947) (lf 124809469362224) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 8456093701) (lf 14765555780) (lf 5435957261)) (node (lf 65424633159703) (lf 1035951066443415580) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 113257214591054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 990873291277369356) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416393365) (lf 138547391594554) (lf 12416393365) (lf 12416393365)) (node (lf 15369609413) (lf 1135033558256893998) (lf 15369609413) (lf 15369609413)) (node (lf 1013431976714764448) (lf 1117018060370149476) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375389) (lf 108861181181966) (lf 3375389) (lf 3375389))) (node (node (lf 12013838499) (lf 136348368306266) (lf 12013838499) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 125351036928054) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1049465172316979368) (lf 1022407285433204758) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490127) (lf 14765178902) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384581) (lf 3892543493) (lf 14765309990) (lf 1384581)) (node (lf 25841409253391) (lf 136347495350300) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728707) (lf 1026943867054456890) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 1022431477239513148) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 1116991671687872517) (lf 14899937368) (lf 1812111379)) (node (lf 136901614280857) (lf 8456634396) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900407449987383320) (lf 1135024762163773526) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1711436586065756220) (lf 7674638245168773726220) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 18143888236557) (lf 112159112429644) (lf 18143888236557) (lf 18143888236557)) (node (lf 127007486173379) (lf 98962086772788) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678058756990325784612) (lf 1022407284762116108) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440943) (lf 6789122476433113088020) (lf 3440943) (lf 3440943))) (node (node (lf 8412526037914533249156) (lf 125353386180708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707800064226900869260) (lf 1117005965339246646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 1022431474957811738) (lf 1941731) (lf 1941731)) (node (lf 3539291) (lf 990895282449776666) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 118757591285786) (lf 90119)) (node (lf 56628540203047) (lf 1135032459349426276) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523106831) (lf 1035945568885194806) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056431) (lf 1044959918455324698) (lf 2056431) (lf 2056431))) (node (node (lf 1384601) (lf 117653515763717) (lf 990895283926171696) (lf 1384601)) (node (lf 62125695688745) (lf 117653516009500) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564352197) (lf 123153758814266) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 1022425980218163268) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 98964973010996) (lf 12013707411) (lf 12013707411)) (node (lf 33539064422427) (lf 963869282075574318) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930391) (lf 1008923972731666518) (lf 136904298930391) (lf 136904298930391)) (node (lf 1139548161054703804) (lf 990895281510252556) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18143888187405) (lf 112158642372613) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 1116991671687921716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 1022431474018287628) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 7231862348601457147924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3539307) (lf 990893083829141536) (lf 1597575)) (node (lf 3825541157) (lf 1135043453861691397) (lf 3825541157) (lf 3825541157)) (node (lf 131405532684431) (lf 125352782102582) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676941) (lf 10738229280) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 136347495137285) (lf 114361557975096) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 1135019264605519900) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269451923604) (lf 927853680941187148) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007269) (lf 124809469689944) (lf 2007269) (lf 2007269))) (node (node (lf 12147957909) (lf 7516635141) (lf 12147957909) (lf 12147957909)) (node (lf 1548465) (lf 138546787074094) (lf 1548465) (lf 1548465)) (node (lf 16980386013) (lf 1135032458745249882) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 6124994650483552600078) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 113258154016775) (lf 1826977) (lf 1826977)) (node (lf 14564270279) (lf 9298122882434240004148) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394310) (lf 1022425976594284558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 114359142055956) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3449251) (lf 118757993938976) (lf 1613957)) (node (lf 1400875) (lf 126450682675228) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 112157702848570) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 1022424878693253158) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593105863934074886) (lf 6040174597) (lf 1044956072446328892) (lf 9961593105863934074886)) (node (lf 101716973625493) (lf 1117010363385823260) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1117004865827897420) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 6936615359831718608908) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 125353251864634) (lf 2214797333) (lf 2214797333)) (node (lf 8338874188302428700867) (lf 136347495645230) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 1117015860944175200) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227925) (lf 7231916388498450808846) (lf 3227925) (lf 3227925))) (node (node (lf 1297089471455625232) (lf 1135024762768031830) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13758980235) (lf 1116991671688364084) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 1022420479438716948) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260743) (lf 96767089967126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335889) (lf 3539327) (lf 6789194543922755797030) (lf 335889)) (node (lf 12684927117) (lf 1135006070465789980) (lf 12684927117) (lf 12684927117)) (node (lf 941365585509941392) (lf 117655261069370) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 16845766704) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 918833288956182580) (lf 14765572166) (lf 11879456911)) (node (lf 31339772813337) (lf 1035953265466703900) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 1008919574685155406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9187586568371679461560) (lf 6936669403027247153164) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7969822190145161576596) (lf 9060728890) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 56630687899719) (lf 136347898544174) (lf 56630687899719) (lf 56630687899719)) (node (lf 843875) (lf 1117019159881777254) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 127552879132686) (lf 3211553) (lf 3211553))) (node (node (lf 10773132748219717271556) (lf 8456454151) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 121510062301381) (lf 8456192054) (lf 121510062301381) (lf 121510062301381)) (node (lf 893027) (lf 1022431474689376278) (lf 893027) (lf 893027)) (node (lf 3473751) (lf 7674566195271317061658) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 14899429402) (lf 155659)) (node (lf 127004935774371) (lf 126451354222597) (lf 127004935774371) (lf 127004935774371)) (node (lf 12322920481182758551566) (lf 123151745499190) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859755) (lf 1022408385615937568) (lf 1859755) (lf 1859755))) (node (node (lf 1138699) (lf 6040027143) (lf 107763951239216) (lf 1138699)) (node (lf 1450153) (lf 126450682773532) (lf 1450153) (lf 1450153)) (node (lf 16443482329) (lf 1135032458745249850) (lf 16443482329) (lf 16443482329)) (node (lf 8121131109) (lf 1022435875957178438) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 113254932594695) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 98964502642734) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711950553) (lf 9298194958719975735382) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884832141422) (lf 990899679556829196) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10478020867438799962132) (lf 113258758094926) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4899528773) (lf 7896125296833490157620) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 1044959917515800588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 6789194534027151147028) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3441009) (lf 990895282852429856) (lf 1335443)) (node (lf 7046897705) (lf 138546921832453) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 136347495825462) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941709) (lf 1022413883442593828) (lf 1941709) (lf 1941709))) (node (node (lf 81000833945388945089052676) (lf 138546786828293) (lf 1044957171689521208) (lf 81000833945388945089052676)) (node (lf 33538661720085) (lf 1008919572671741980) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587159) (lf 963882477960216652) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 15235530972) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632912558071889926) (lf 138546787041285) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1450145) (lf 112158642372654) (lf 1450145) (lf 1450145)) (node (lf 15101321431) (lf 126452293746778) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 84671925010446) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 1008923973201428566) (lf 1269903) (lf 1269903)) (node (lf 15638012101) (lf 1116991671688183860) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 1044959917650018318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309885) (lf 127553281785876) (lf 3309885) (lf 3309885)))) (node (node (node (lf 581639) (lf 3391869) (lf 14899478560) (lf 581639)) (node (lf 1400995) (lf 8456093724) (lf 1400995) (lf 1400995)) (node (lf 101553310987325458780586000) (lf 963883575726948410) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 124809469280294) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 125353251864622) (lf 127555966140476) (lf 1187857)) (node (lf 9002857885867424759972) (lf 125351037190172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1135019264740130892) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 5682263784414951669772) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 126450682773511) (lf 5972959257) (lf 5972959257)) (node (lf 11953940559313576148996) (lf 123152819290158) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025113761) (lf 1117015861346893920) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 96766553096206) (lf 3162391) (lf 3162391))) (node (node (lf 1319057) (lf 123154362794074) (lf 1319057) (lf 1319057)) (node (lf 44535388921925) (lf 1116991672091082804) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835916005) (lf 1022435872601735188) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440973) (lf 103364159832086) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605869320014184452) (lf 136348368306183) (lf 101166210285606) (lf 79791760605869320014184452)) (node (lf 1062952877965000868) (lf 113254932594716) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1728595) (lf 123151745499194) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 1022431476971077688) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1026919677798285317) (lf 118761215164496) (lf 14026940557)) (node (lf 11511025036863824265240) (lf 125352782102556) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348761) (lf 113258154295374) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040507) (lf 6493974566855176880140) (lf 1040507) (lf 1040507))) (node (node (lf 50031738724379) (lf 963882479369502796) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821732469624815622) (lf 98963563135028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 138546921832560) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 5903651739295679725588) (lf 3195173) (lf 3195173))) (node (node (lf 11342749859) (lf 1135030260460388448) (lf 11342749859) (lf 11342749859)) (node (lf 121510062301325) (lf 112157702848566) (lf 121510062301325) (lf 121510062301325)) (node (lf 909387) (lf 1044959918186889238) (lf 909387) (lf 909387)) (node (lf 3277145) (lf 91269800181786) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 7969741125347505913888) (lf 548883)) (node (lf 126455112851590) (lf 1117019159478976519) (lf 126455112851590) (lf 126455112851590)) (node (lf 122609573945543) (lf 138546787336246) (lf 122609573945543) (lf 122609573945543)) (node (lf 9224444023323630321834) (lf 1022424878290599968) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5033385995) (lf 123154362794012) (lf 118759067680816) (lf 5033385995)) (node (lf 3959857203) (lf 8456192028) (lf 3959857203) (lf 3959857203)) (node (lf 16443449493) (lf 1135033558256894010) (lf 16443449493) (lf 16443449493)) (node (lf 7852564533) (lf 1022435876628267088) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 9060433974) (lf 1220629) (lf 1220629)) (node (lf 68723570860085) (lf 112155286781998) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904298930329) (lf 9298276023513268551766) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162371) (lf 114358605185036) (lf 3162371) (lf 3162371))) (node (node (lf 10805797007) (lf 113257214492677) (lf 10805797007) (lf 10805797007)) (node (lf 5436416069) (lf 7896134304032744914996) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 1022399588314824718) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178809) (lf 101165002326036) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1089541) (lf 3359091) (lf 8560172043696106668064) (lf 1089541)) (node (lf 15637749927) (lf 3624255516) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412365) (lf 136347898544182) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 1022431475628900388) (lf 7584211023) (lf 7584211023))) (node (node (lf 112709673787531) (lf 8926511132) (lf 108864268189756) (lf 112709673787531)) (node (lf 103916265447603) (lf 1117005965339246620) (lf 103916265447603) (lf 103916265447603)) (node (lf 65426780905495) (lf 112158642487372) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800679) (lf 127558584352872) (lf 8523800679) (lf 8523800679))) (node (node (lf 14429659287) (lf 8456159239) (lf 14429659287) (lf 14429659287)) (node (lf 12416589985) (lf 117653784674350) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 1135043453861691482) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 990879888481452046) (lf 3162383) (lf 3162383))) (node (node (lf 14966513807) (lf 1035945571099918422) (lf 14966513807) (lf 14966513807)) (node (lf 1663051) (lf 9298167918430513791028) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 16845488142) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 990879889018322966) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3506557) (lf 8560081973902582349860) (lf 1630343)) (node (lf 12684976293) (lf 927840484519739420) (lf 12684976293) (lf 12684976293)) (node (lf 123709085573325) (lf 1035941170838618170) (lf 123709085573325) (lf 123709085573325)) (node (lf 958563) (lf 1022425978875985968) (lf 958563) (lf 958563))) (node (node (lf 5435957263) (lf 136348368306222) (lf 114362363281476) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 138546787336220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 9150548944137946316878) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543862660726840) (lf 6936642381429482881036) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416393367) (lf 136348368306234) (lf 12416393367) (lf 12416393367)) (node (lf 15369543875) (lf 1117018059967332398) (lf 15369543875) (lf 15369543875)) (node (lf 123709622460577) (lf 1035953267077333092) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 999902480899211278) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 7516930053) (lf 1335331) (lf 1335331)) (node (lf 12248998395249496195084) (lf 117653516009526) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136904835899561) (lf 16845537300) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408207) (lf 114359276273686) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646727) (lf 3624108037) (lf 114360350015526) (lf 1646727)) (node (lf 1062952877964951692) (lf 125351036895260) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6107586579) (lf 136347495645242) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 15235219512) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252850316) (lf 1035926879268028468) (lf 14899871824) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 126452293746716) (lf 12416622761) (lf 12416622761)) (node (lf 12691792317210438467608) (lf 1008923970718351446) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 87970325725196) (lf 2072701) (lf 2072701))) (node (node (lf 10404368996933625331722) (lf 1035940071326973957) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 118211393167559) (lf 918833285130829876) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139018789) (lf 1022399588180606988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 990876590349172756) (lf 3227943) (lf 3227943))) (node (node (lf 12148088997) (lf 1035953267681312868) (lf 12148088997) (lf 12148088997)) (node (lf 130306960629901) (lf 113255738097718) (lf 130306960629901) (lf 130306960629901)) (node (lf 614443) (lf 1022418280818081818) (lf 614443) (lf 614443)) (node (lf 3440987) (lf 101165404979226) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 7969786161343779700768) (lf 1597573)) (node (lf 3288670247) (lf 138547525812336) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967695) (lf 1117015860944044086) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 124809335013408) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 126450682527749) (lf 7969840217733447778360) (lf 13624254603)) (node (lf 12148170899) (lf 1008918473160097820) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691524) (lf 8456634426) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712114357) (lf 13959454800) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182836929063844724740) (lf 125353251864630) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1548469) (lf 123151745237038) (lf 1548469) (lf 1548469)) (node (lf 1558312547387064346) (lf 123152819290202) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3416479) (lf 14899314700) (lf 3416479) (lf 3416479))) (node (node (lf 1319063) (lf 1117005966346223694) (lf 1319063) (lf 1319063)) (node (lf 7047094345) (lf 927840487741177908) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288167) (lf 1022408384407977998) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309881) (lf 103364025614356) (lf 3309881) (lf 3309881)))) (node (node (node (lf 565253) (lf 3252619) (lf 990906277968871456) (lf 565253)) (node (lf 12416589993) (lf 117653515911196) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192783) (lf 112156226453562) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 15235055652) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 9060171822) (lf 114361826410556) (lf 1171471)) (node (lf 103915996995733) (lf 1008923970718318620) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713690646) (lf 8486529206778466173004) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986798647) (lf 15571116136) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910037) (lf 113258757996602) (lf 1677910037) (lf 1677910037)) (node (lf 5570601027) (lf 1135024762163740718) (lf 5570601027) (lf 5570601027)) (node (lf 193520556703776) (lf 9298185957018279116896) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293455) (lf 6936723447322287325198) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 1117010363385823237) (lf 1318945) (lf 1318945)) (node (lf 6107553867) (lf 9150611980239078457396) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642341) (lf 738671709393289236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 6789149499130388987926) (lf 3342661) (lf 3342661)))) (node (node (node (lf 139269) (lf 3408255) (lf 103365099356196) (lf 139269)) (node (lf 11879620749) (lf 1026919677798285340) (lf 11879620749) (lf 11879620749)) (node (lf 123709085556937) (lf 113258154016826) (lf 123709085556937) (lf 123709085556937)) (node (lf 974931) (lf 1044959919931719728) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 8926511150) (lf 14899773508) (lf 3288604689)) (node (lf 11437512781245968695334) (lf 123152819290140) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8191327264458147414166) (lf 1135020364117262414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136904835801273) (lf 81373255860236) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877013) (lf 138547525812282) (lf 14563877013) (lf 14563877013)) (node (lf 8412634141899923931268) (lf 126452293746734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714698912) (lf 1135032458879664228) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473693) (lf 114358739402766) (lf 3473693) (lf 3473693))) (node (node (lf 11476983971) (lf 138546787336197) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531337228) (lf 126450682773558) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150634525732254580904) (lf 1022408384944848918) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244369) (lf 14899396630) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646725) (lf 9060171804) (lf 14899527718) (lf 1646725)) (node (lf 11142328842871013457958) (lf 138546787041308) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1728659) (lf 1035951066443415610) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 124809469460540) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 1116991672560844852) (lf 127557845188696) (lf 1812127763)) (node (lf 16711622825) (lf 1135043453861691420) (lf 16711622825) (lf 16711622825)) (node (lf 15101272279) (lf 117656200626262) (lf 15101272279) (lf 15101272279)) (node (lf 1711436586065690684) (lf 96766418878476) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 33537319477275) (lf 1117004865827602437) (lf 33537319477275) (lf 33537319477275)) (node (lf 127008023044291) (lf 1008905279020417076) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 1022408384273760268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 6936696429023057936404) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 1117018059967332357) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 1135020364117164086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056429) (lf 1022435873004388378) (lf 2056429) (lf 2056429)) (node (lf 3318163) (lf 103364428267546) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p29913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490e10e8e50a443488403747f38fe62174400853aa4831b1428386e0902f205c42387d8a47f140c26e48119066204291ec50f094948ee31d8594a47320fc394806ea46f114c506ca0d00dd482e037920b03cd48d6407884710a548ce0ab808ca42f071c90b84faa4631fa43a7c8490e9d20e642888390cd148be259898aa45b071490ad2150ea548ae912811d24531fac3a2c84b0e89489e3c0828ca44b0e6427e522380de02b4910d2110e4d487e3b481c88e7f1e1c3ff873ea2e703ec0984731a2e61cc23c8c8470f21487634b921b908e20ee41d86688fdb20fc3f652198eca1cde4248736a42f1fb490ac83f0ed1484e40c87a68fcf1af425c87e70b294846425873081e3058c078808ca41f0ec4370520d8e62212c3a8520b8ede1c9a904c8190f19481e27e872b80de1cac3f74a0d941a1ca2902c7ed141b20fc3ef4a0b94162834046520381d202323fdc165011912a635c84710a3e1fec40587a910ca0c342f887148943128433884a8a4031eac3d987fca3ff1bcc8ed51858dea461242dc85b170d1f9642387e490b7216c3168bcca3fb202c3ee51c98c6a1ae48e451f781ea02328a0c6f302de45025b8c7b30f55216e5e791f7109a217442d8b71233a2f1a40cc8331031462e379918aa3f7216c3d0870f8dde1c3c3308308a3f344e442651f78de6186437c86930c522efa8fac85110051f5642e87d4a323159c8c851f386d216528d7c809235d47c61d7808ca3df11c428e51ed8ed647ae395806e8f3720fc3cd479f8ffe1e7a8f4c4710975479627f91e4a31b1c8c3864825904a17e238fc71f109d1fd621c86528e471bc442d885f0e461c7c42687f5231a17a437f519f8de20ef4311919ea3cf0d741fc51c38de220248e191aea3cb11ec27051e38ce61a1c25151e189d2128a8e1c7f30e1a1c8c32a91c2a3bf21743f951af8de2148428f85ef235d1c4e3778712a3bb190438951db8d761c42404c6ed10b6217c391871f109a1fd48ed47218e4220228bdc06f22f60bd28edc5210a3e17a432c86f8a3b318d48d444e588fa11fc01a44df89ca19e426f51d78c8646a28eac3cb079200d28e9c6ef0df247468cc91cf8dde1adc31d870e8b33159c2cc51cd8ade191c1c086c70b5d472e11b82310b11084e2b7857304254726887870c90431c8c41085f8a38f14bc2b047018e0217e4426885d1041471639087faa387213437c51c18c4646fe37791bb0df246f642687230fe6216c89551bb877e190437786550cb21c34234851ca37321443fa51b78c3a18d48d0870ca36b0f1c1e28034a3671c34234c4690fe946c68cb8860a35f197c38651ad8ae215cc01a51ab8d721c323e8c8330fa146a635d870ca34f19448d2c84f10a220b28d1d109105546861de86ef233f217c38f87f510b61c8c42686f90cb214728cec6350e19466e426872310b61c328ccd17f10b5465e4238816a32b092413f4823904617e28c9c3230e0d46461b485988fcf206441987e696e31aec5b8518f8bf21fe44198824a26344c438a513382de44ca8c6c6f10a3a196437e518b85320c228c4c5eb0bee194c13c840ea30f092414c83108e1b1bbc38651858a4e1a8c38251838a3a0f6c3f9885d0f9546063f9917f90ba21323bfc8330efd45f6179806f22f71e74395c8290e5545e61a083848b3b01542ce821285af011411881db03f90b36166867305ad45de02a8233042145d63a2917390961d9a8b8c0d90385042608481070d1145be1d2841908cd45b633d868709b941061d0839d208145ae021815d011945a62d083a922a9459e2b785a30c2d459602b834507860e0a8b1c233046209ba8b0c6270bb9176e2ed916107120e1c20b834107f145861d183a507f1176e21085daa2bf191c8aec3c30c2d455602a9154a02708b41149012a2b7015411a808ca2b304140945157820a05740945155842a00cc1c344d189ae13443445153874a105c235515180ae0ea4046514f8606173c0fe514da0a21934821514b817a18bc137476f90961dba8a4c23100aa076c10a400780aa08cc10b40018026001c000806f06d61c943e0c8490f81451e22f808ca28b1c8c4268700a2871bb43d087a90e461c8442687fb0a3e148432c85e90e01450618786670a451c1e37a86250d421c1a89fc2ff0602023289ec3b3011944ee89d8701109a1c8c3d08837061217d4334513b8bce17ac33483091076211c3d24d619ac234aa89cc85d0f4144de37782990d760c4488f870ea26b449c29d44698e3e217a231c463010a11a288dc43707720f6a1bdc37b006935865788d6102de324a6b0cd6315e2324c88d831306323584892c6f50d4644923d1c6ef0f461ea438f872110be1fec38685ef0a41446e88d912f1ac144ce377864304921c4c898d11f061944be37a862d0d460c8c38345878ada161a896c753107e1cea895c6ef0c820efc386865f0a3944a617c82d0a24f442440051258c5a1c1a891c1fb224315b41ae858ea2371bbc88d8723109a1bf432a865b0e220c2c88fc85f223b21443d1511b8dde1e8442d830b0cc21c4288cc2970611445e37a8706a22b10dc29d51138dea18b438551118dde1fcc3fa87230e3e213442f86f90bca1c32384c62b0dea14a4384510f8bf2217c411c8511045443634686230df5442e14c830ea213217442d51078e4221922edc345071517662ec808b0bb5) (ReplayFast.packedGroup 6 0x4b4c10852d789d21b4296ad1990df54b4e0ed8588a5a30d041c15267a51610dc9338856a59f477c28e45158a2a174437052cd88f6127a965c23704211ee63dc8350a55b4ab442f52c986361bea963c34b0f7e01ba962c6250d421c12961c80b10814b06823903d09663ee295fd1b924c920e641c885ea52b189494a52bd8e3e210a95dc3b90e014ae622b85250ab1117622e8560a56f075489f52b584861772959c68f0b6a1b4a958d12f18614abe316928ca55b46e428e52ab89721f943fb47878f0e1c9a954c15d02514a9e94f8520a393189c8e452a5821204a2951d051208e1b3c81452a183f60b3a94fd1810df54a761ae849ea5371c6439c52998e9e1c6a94bc6a70b0d4a563508586a52714941ae847b09fe1a9c24f51e788ae0f0c313852523cd4a4628786e8a51f1af4431886110321f9441384b90b6213a4374528d8646445a945c6230df1476e31391daa4f718ac351927aa513460437e528184924a02943c68d250b188c9329283a3021be2940c3190df647e4186527f8fb61fe293ec62b24f714a438251858c5a4612933c7210a7549962389251877a147291dc7db081d1c06376824906321c0291bc22b22f947ce12085dca3df0efc28e514f8522453a8edc6a723930d742c351a189da1b428c4c2490621460e12085e08fb31f643f284b8a2e7034c7b2442b8c1210aa8a7c28f0119452e1a08386a28b208c40a51418e2e1c6a89dc04f246d446637791c8a21719148c44ee78de2460a42ec23b229d2146376913a909715b493247e78ace1f9a424c3bd228112a637984a8908f01048a548458d7a47ca41fc61d2341176e02b85da8fbb159c3ee483d8dde499a41bc67924a120ce0c48ee690631bcc88c4829809645ca413c567247520963779144903f1bc48f7481d8dde476a186c6f3061915e62b28578823700ec08d45958ace16520f4c03d03d107ae01e81ea83cf00f40f3434d807e0d321a5c03f06950d3e01f834e816300e405840ad807202b2057c039015d02ce01c80b28267012c0994131809604c209ac04b026904be025812e823f00ec08f40c38092030a062c0490189031e02480c684170134105420d809a0832104c04d0411048601d812086a300fc1a841ed807a07b208ec03b0239204e379910a86db013c1b6436f809e0dba1b5c04f06d50dc602783708e231bbc38845978ace165a3e6c8510f992036428880c8e5b2174396480b90ba204a00cc82900311eee41487ba8ef320a43bc477190521dc239ac8290e691f1e414881c8f0b20a43c2473d90521cf23e2c8290f8d1ee641f87b88eef20fc3bb4753907e1d4a3a3c83f0e8d1ece41f87c48f2b1ecc3ca47638f661d8a3e9c80b0fa51d864058760901f20cc41247ff906620c23f8c84710891e2e423878a8f63211c40744798f6211e23dfc7b10f7d1f8e3d887f08fc31ec43f047c98f621f223dbc7ff103d1ebe3ff87ae8f0f1ffc3c3477b8ffe1dea3b9c7ff0ee51c6642587188eeb212c3db475b90961d6a38bc8490e2d1cbe42487748cd320f4334472d906e19a22fcc8270bf111e63f1847880df1cbc03747278e5a01ba392c72700dd1c6e392806e80331c6c00c471d8e3a006238cc719003144c632186ef02de092489847ab8f561ecc433870ca3bb1bbc8ee43098de60c22188c6f306210c2e379830a861f1bcc18746f98dda1be237fc6ed0dfd4436376910c8a431bc4290451d8de2147228fc6f10a3d148e37885228af715942bd457d8aca15f22bfc5650afd49be02b926e8b3b08cc2ce51cb8ada472a8bcc05722f149e632091aaa2af010c8ab5169846e45a28acc04322b1084602a8210842b015410a421980aa08621c3c057070d0e2e02b838a870b015c1c2438380ae0e0a1c4c0570711085e02a8216817b010405e41e38ae6078a1a3c571068d04a60218128819b014406645af8ade16ba09dc053027516262b685888b1b15b42c645ad8ade16b22d5c56f0b5516a62b785a88b4f15bc2d341fd808a07f21afc04706bd162e2b6858a8b1f15b42c7470b8dea1c2a382c6f50e0949ae376926aa4af011492b421380aa084a93bc31306711c5e38b8018a46f038c91b52758d3a1b8a394c06f0e5220fc3c1828ca46f0e4491b52738d12045488344818902120c01a5271a06642fc29c90c2a20f183c883522b829600fc91551078c1a029c8d647dd8c76165a38ac6ef0c82103c38a91070fb949be2098345070949b633786770dc149ae37886ef1a7549a602b84dea4cf18fc35b8714a4cb15cc30781fd04e1498e34e85130dc9498683f827b1ec9497e7fa817d1dfd497636284e10ce21b9292dc6c50d3a140c3724b5d8c8618ec5ae523d88f61292375c69d24791ba6374866b0dd549660bd81871dd5495e03a802503f9495634e85110dc1494e17c82cca48b1eac3d992448f431bb43d049e582de27928fac5670c7e1afc92945438a86213e8fa884ea4a7081c2cb4fe58dda3f92924c043008e4922928c67109861b92927c693249b188437dc6ed0df5492e82f8f9f0556428a924c50f09413f8e0c08df49ef73f8c7bd81811ddd1bf637686fca233092488c51fb9f0a060477b517f9f0a3bdc0c08feaa28b11c428f4fe58df645fc8fd47db90661f6a778cee71de206047f24ee782f6061c77347a1a28a1e82923c6f304920c22922c867239d20ee423846f1075)) (q (ReplayFast.packedGroup 6 0x202e405884ca88721543ff864ea8830e0436384dca43f48e490f543f8b7e1b428afc56f22bd49f634e927ca87b21843f886d0a87744248e751218d4e4482a1cc323284950de38685f1061150d63f8882e839b0734284856083a3074422e54338b9e1b9aa18c36924f2218c3ed840aa85f0d241ea542da3de50a68e288570dfd291e8c0851e9477293c51d86550cb2290492891c510ca46745244a458c6a187c223864e94771a2c51d942910be50b4526868d0d26292c52292eb239e291aa16ca3b0d1649f2a14d429147550ae2d882850ca150a638f868b285249f45265429917a2922a13c5b123b5206e31a86af0b7e206aa12c6a32225206e40d870ca847074c298855ea84309bc13a82910179448e3179122a83f0d4c1a3541d8cf60b3aa0dc61d0dfd5046a088862962f07ec314826e917b187445e8b17264a1be43468b24901b20344165419a7362182582c5bf0af62c143694b218b7e15e258bc8bd0c3a1be43468a4a960b203442148bd962e4a2c32a91b70c3a1bfc18986950d261a2c5209325117a22fc5828b2105f207ec31482cd0b1e0b3c093812506ae0d6c14e8035229e0944137541789320b3258bc61d162e29049928b1ca82b09dc13981f104a200d2992c3190dfd2c5e34e861d0c6a470c37c86930d2a4c9458b816f14754c96a0a932506ba505a992c62f264a505e590816f14895056582816f1469504e2d98578a8231ffc328540f8c3a1be2a06c695062e1beaa05d1a30e19502630e86950df1501e31783f8a80b0d74253532f8c524cba40dd1a30c9d1e568fa820710361e54171537788c611b40748432a2cb034c0e146dd870e0e0c8b293768db7055c36e86db021f04ec086c10f021a1a22a01c017001e101c062836b28031f243a053ff81f6047a201c5fb0c120ff21fdc4030c020fea9fec3f707ca185a9fdc11b05de1d2e3cf874aa7f30e3c19e811d27b20d2a9fbc157046a0c0a9fac74f025d160601c80dd0e350fa62c083e906bd4fce06c8039009603ec392874527dd4fc6017802b02f14fbe0c3811ca7db03f40bd811ca2c31aa42c7515d875216848b0915d07091d663e4875888630cf41a5442b885610c29f5c53921f94fa60438518a7cf03d423653e5810214629f1c3ef08d94f86077846aa7bf04bc00a8208a7bb19ac33c84a2a7b717ec30483fea7b31efc3a653d782c614629eac64d22094f4e045808308d54f462d9834ca34f18748d353cf872a48e29e6c6010c2a09ba385c6a50e154f2e113803d0096050c8f553c984860ed436f85e2890f121c2498688a78f106c066411182224f1604d8178a787044434453c181f604729dfc1dd03f94ef61608128846308c410853bb82364ee600780aca76f133409d53b58dbe0c0a9d9c0fd030204729d8c41709b20e0a9d7c09b01794eb604880c5015e1ce69088738a757046c9bc81308e1f442489c870ea753197433293a78e1a4e9688f83088903027407780bc86f712049c284dd02720dea9d1c23903f9469e8d386f8a74347549bb539f82824e3407f873b273b1d4c09851f1808e47c26e4c03b007e37229cdc7f10da54e6635984ed09714e5e35584e509494e5635a86b318194e4e91a8578a72303fc097538f81aa034c80e538d812a03129c5c0e101ae3cc2846c39d072e42329c4c39d1d394e1e7478e4d0b263aa22e6c7270f6e17329c2c48109c14e0e35b91cf2362209a9c0c67b0d0e13828a5c3a322954dfe3f88860a6fb07640f351278e26449c29f537ba3321bfa9bcc7450ea14dde3238616a6eb190c3865373845247aa9b8c68d0df91cd639a8748a6df0ef41ee5369a3d64da29b6d1df0eb94dae3578710a6d31fbc27c53678c461bfa9b2c65f26c717bc28e536190ca215c38987110bca195437c535f98b210dc623535d89d24b6a9adc6ab0d114d6632386c70702169a9abc3b50bc54d5614a921aa6a718846455351862e20c23d7c7af0e394d3e358921aa69b0c6418b8a62a69707ec16a534988d21482950c6a925414d1e37c9345a3321c42986c31902de4c329a1c507266d4bb632392eca3971a6c8e553418be6147299fc5b123e94cf604c8034a6770c64254c16f09514ce6361869ea66f1b1434f52c98d2a4b2299ac47b09c54cce35d86b51ad94a7e311929e8d3f1a7c17c86e4a66344448d7532f83f61622996d1b123e916a636385a8a657159c35f921a9013202438853298b6216a2993c3bf077a329a891c6a722454c960fd858ea6470c6c990c6950df9179e2f386f8a63f1cb4426531d8632450c37e8813109a17dc98dd1df0a414c660709317a3da070a98ad2390e754c4e346928aa2531a7c89453118ad61c5a987c29906154c368a1830aa6174c2c5e4831519394c2e18d831917094c2611a8216a60f02141af530588f6128a981d1810a414c061a9849ea5ff0204236426984d2185a97ec7450e494bee0fd8a0d8c52163a228c39f045e283422852f9a38a219438852f790be1c7c37c52f58c421a4c37c52f383e209ba978c6c7070211ec27f84dca5df0d8426e51cb8d86472a976c38108514bae2e791c8a5d3173c37052e788e21ae434692e2a5cb08fc18152e3a22214742f485ef23361be2970c2f90dc54b7e38f91090df2179438652dda21214742f7870ca5b716c437052d980560a828e5c5cf23954b4e8e2851ea397169c2d685fb2396) (ReplayFast.packedGroup 6 0x4eea3a5c74b024153fe0259316a9fb0ec4079846486870d0c1af54fb801e02baa7cc1290d3a0422a7bc6c50d860e1aa7ac04f067a4b1a9f6c14727d9027e0898178813b027404f8616a9e700ec0e487670ed21d1491c8009023953c62c2835ea9df101c06254b5807652d2a76c03b02960e74a5a54eb867a164c1b654e988f6139a20fc04101d6023220ac415083e185a3e1c38f067a0dac1a587750f85539e34686faa9cb12cc09854e3810e02242d085e08b07160c16b54e18e4e1e7c17754df823a48a427b54dd805a0332a6dc21d03b207aaa6cc24304761622a6bc47b0a061a7425254d5a6f20472a69c7c523d600141b54ded81be37b2a68c1c522ea0472a67c3a3084a4b4289ec0f52279533601f839923d5532e04a80c2906720cc767817f1dad532635286a103f94a36316866f2519360e6c1818b02fe35e2a63c1fd04dd53162598dee814302848d6539f81a64e7aa61cdff0a7237f2a60cdc11c6239a41578dc4a97f034c6d454bd8c9a386aa5dc6830cde0d2425254ab8552052408d524381f604ba5dfc56d0ade2eec5df85b7177938f6a5592431c7952e6157937ca96f053c0a38dcea96b47ac3a4811c9b0737e40be8d82a96701140208274a9630364719c0930159371e07180d51b512f1e294835e978b2f1c5e24dc19c66371c1538dc09c670aa41558e32a95f03a404c94ad87de02f2a55c229044638b2905c1d9241552a6a54818902fe36eaa54cdc702f637e2a53c0d901c2361aa45d48b15c14eee3a293baa94b008403880bca94709bca50c2c71201527e74e85391d51458e04c80cc9cbf458c10a4e419c82397c10f8e509c8308b41118e40a8e70e9ca39549d9d3614e4753549b9b9e14e46e654999c3605ec6fe4db99b9612cc6dc522b82f603f49155497901e1e9c18754958fa20f6aa49d45f1d7d206e30d881aa8bf15b42b7945ea8ff15543825231826248c427b545fa8be51fca48c5b70b7e2b9a5e3c5b3178d055e0a98156a91f1cc40e2548da7ea1d92480c56d0ae62402a45c56d0ade2b742da8ada9c2f15dc70b5489828204c2a43c0bd005204a2a42c6770d0615bc2b884e309c2105c1c254839d7e3aac3678e76a903447c418547f8ada15bca3ecaf10b6a2ba2a3dc5f70a4551e62b68573047a07f2a3bc16f28eb11c428f47b78f6e1c9aa39c56f0ae213141c354719d563a8429c8e28a8df0f9c1d5835ea8d70b6c6ed472b80861caaa30ce3d1ba60aac73a545f8ada15bc9f1caeb15f216cc57947bf80de1efc1a8532f875603bc1f5846ca48b4474185520fa48a20c2735ce310aee39aa89dc0ef27c537b691c94668f0f1e1c1454db78cee19bc1d9920e920308ec0fe48f39d223a9c2598dec8f8f101c89d472b820a026c8d646db8ffa2dc418545a5877e148226ac3b301ea11aa24ec63502ab1abc386405d8d524cba02cc04b00b23cb202dc72b09ed01666db8db3009e01347ae8f4309aa16842d2849d00b21b8437184cd0db501666d98db7009a3d0c0278f5d09aa169424e810d00b221bc7b0405991e615d402c804d1e864fdc7a98db31b6e013c7ae84d50b4a127408685a11ece164402e805b0d9e172c3e387ef28c2055409d48f380b201347a193f71ea636cc6db804f1eba13542d2849d021a16847b382d71e7a23cc7b086cf1202517ca34c2ab276f04a479153b183c20a82479c04d1e8636cc6db804f1eba13542d2849d021a21ba24ec04f1eba01347a184d50b423d9c2d280591b6e36cc339869d0d4e4fdc16b8f531e7a12747b08487092e3d6c4798f22a2ab0b5c3f5c6290b0d13560268f43009e3d746db8db30fd6085401781e1276213548aa813aa763013c7ae804d1e861fac10a802f10de3d848a48f3d00b21a7435393f71ea612747b383a90bbd1276353869d28de1b3c7ad8901093a0aac791486f82b24eda3f5c04d1e86452479e804f1eba022c04387eb1ec213341c3803102751fae0268f43046a3d4c11b8f67010e016427486cf0dd224041558f2302af040c0944059809e3d74a34804d1e86013c7ae805910de055c0ac91551ea63d842d086cf1ecd0166151800900b221bc09381551e461fac3a2811e90df21bc355804d1e86013c7ae8db71b6651aa0aac05900ba05540ac8f391ec24ec427e5461809e3d7402c805d0956133427c8f6090df21bc0278f5d074e0e8c04486ab094a11ec23f813a90df0224355804f1eba36dc6d9810310de3d4c15d946090df013c7ae83a70116022404286ab10dd51be3678577140551b63dd87ee91e70aac2bb88f2a8d704ec018810d0b4a0e1a437c04d1e86013c7ae8db71b6621bc10a802f03c2518626a813a90df3d840268f43009e3d740298db71b6616842d294611ece0434367813b10de0de404644d589aa136c344546989b23d92a33c769038d4556044808722a9519611a8214a8c7040c0a9813aa8c316842d286e0a763013c7ae85370a723d7c7b283a527621364018813b0102454aa2fc15302ae3c8c1558f52a73311c49cc545d8b5e4b2c2d3545b8b1e08f42c354598c5e09d2a2bc15f22b12c863478b20a8ab11c4291545389fe1582a28c503266d513e25283f509454d6e23d935aa89b1ae423892e2a53f4a7c932544ba5aa1c32a23c471288d21162b38844a893460429154478df246048f754458d6613b495ec6f9257a1b42a1ad4350c9d))) (q (q (ReplayFast.packedGroup 6 0x3e6ab02c04500860b52b01c3810d8e191ca2e510f8c76443a2ccc2070b31580690d91b9268117b637785ecabff442424e55fd8c6a57ee30e944aabf34bd456d55f788d247ba334c7a52bed17b62f6866924362dc4afbc861286d17b62fa85ecabeb024406880b0abe741347d581871e3957c6aaa95be9dc7063477155ef86fe5172af6c6250b1d57ae02380450b1d568e2d895a2abd320bc32955e783b609c2af2c6b517cd578e2b3863d077e203a9a7c567269d578608d80190e91577e12f82ccabbb16c4aee44fb874213eaaeec05d15dd576e1cf9238abb3017464855d78d86169a95dc6230c8a4aeaaeac645101d1de602a80570b5d082610487790ea956b631995acaba70ef41ed55d18b62573e02e8c8c8b2f18cc2db86b10b2d573622480d90ca617bc1ed55cba4320712a47c09301b205f4a4755c98b6e1ac436953298ace4ca2ae3c4392a8d57168cb91f4ab871ac42ca55c18a4617dc18647d38c6e56ea3c7c7d30f1d56fe0898178a6db4db40c855bd8c3616fc32755bb8872193a406cb21101a193aadcd1df0a4556de29185f324354ca635e921a83ff1dfc3ff827f0ca207fc994471d8ee61c72adac5b100b9565614e9594ab671bcc3fb87fd24362dc42fa8310ab2b093caca534b808a010413646a98d524d2a9aac6b526a956c61dc83dcab5f0efc29147f58c6e1fd2961c207258556b62db8650ab5716fc6b24b058c362c12ad4c3bd0a45569e04e80bcab4b17ec30483f8ab4750bc2c355a18b6207942c4437f80ae0dfc01a518fa31e148aacfc5b71aad516ea2d85e10b0d4b0e35886330b6e165c96186d28bf30ef42fc880f16e21fe4424559da35611c495646a58d4a4aba3c9c2df04fe1dfc3c9541d8cd65072979c24f25e5566e064842aab331884349857aab2f18bc2005303877a4c0c97a559583e2078a8a3c461228d564e2df9419a8321272ac8c2490c7e525e3799496a82318d430d849d0b7e5042ac7c5b523e956361d48382ab171a5c2df9580a74718bca2c93a304e54a9e1de92a6ab131bbc3218249101e1e9c3fc83110cce148aa10c02b049e5082ac3d58126fe1272ac2d40d23f24d42ac1c5b323e9560617486b50da553ce0a394f2a2bb08dc8ae53a18ade4e821bdc53306f5443e377910ea35318748d452d58c3a4b52a92c3992a4953460a394d0a453052c91454f5871e53d2a69c04f29a54fee0a493fa9dcf0ef4773485d808a217297bc6bb25ed51b61c9946ca45b03fc91655398d5e54e2a01c0d728054fce0a093f2a86305348b253a98c8250c23cac6bf0f2917b62f693a8909717f442555638742558aa97c0d72a5d53be06b94eea9d70e6ca7554e5828a5392a5cc21d29714fbe0a393eea75b03449d64431872610c2abfc14527fd073629781cc83a314c40e845158d861452959c6b12565559e11e956687d30ecc1f4555187525542a81c3b323054f0e0b19502878f0f1c9e1401d824a00729dac243276953c61d794f0aa4708dca9154fd8aae53f29bec21d26f92c8630d8b20a96305f4a5848458c7a21129c7c0d7271d4e2e071938aa5d71a6c97547dd8d6e1f72414c13f1051209e35b8826a30f1bcc8c34059809201628b1c0e522c54bee35492faa5a30e8c968526f874a49ba8bcc3a322f14bde3d5918aa21f159c88791cea3534bdc8d4554f853e553a96ad2d52351537e0a594deaafb05bc290557ba38a1482abcd201061d46ce8d98520aaef17942f593a68ff708fc3fd546d828a0cf4259834f28da13e22c6c6a70b1955d61d28417071155ce36385acaae3012c0a29238aadf088c2bb81d903d155b634d8588aad714cc26f46018c0210baab4c50709bd559e2c281fcaacb054491c556382a21b3c27e55618c161854219555f8e6245c2aaec0ef07de4ebaaadc767038555662fd860b04dd555e3c2876aa27b090489e5555814a028c30b555381e611b2aa8c59b08320e129cbc0ef272d553e14e80348463076c118554d883a552e0748464aa93188c1de83d4aa4b54941a5554787720f52aa2d2c9052a4c7a41bc4df0d8a20dc26e5543874a0e12896d38d01fe44b2aa0c7370e9e0314007812ea7cb02149f242818c720a02a9fc855102215faa09c61b282554f618a830aaa771874a0655398d1a512a9e1c0b904a2029a89bc249226d4f0633c86710dc1490e07d92428f6f04fc9e044fba3d61fbc27d45cb8f6e172a089c113278554de0489536a243189c890553781a202baa9ac39b23d554ce01f839723d5523ea4780aeaa630e9c046552f812a53baa96c17d00720384a7fc14129fd544e027921ea95b0e9420d8382a453047491484f8a72f0fac05e522181de52b213bc18101260374910951284db09b43018276803b00a4011801d005e4e5aa95c2a3023d44b6896812eaa53061ca93c1c927761d9aa92d46d09ed4ed60b293b4aa47168410a552183025442a8fc3a9070d54763f581fcaa370fd405e548da91a070aa8cc0eb0179545e08d9515a2ea070aa89c0dd07a602baa88c093015d48b60a0922d0261543e121808c85e704bc17994d58f3e1d5a921c13f29aa490aa86c6010865542e04880d1018954263b381c6aa0f026407280bcaa0b08f48a8486f820621baa81c3b10aae1462a80c09b108d4f3e02793ce85930074011808c83bb0774150401b8036008404642b985920ae434453bba422) (ReplayFast.packedGroup 6 0x1ad4897830723fe162440d88610f220b8c334830703d244bcb2989832cd5206e69387a315d919a669987a315f5162614c86b5225e07a41838609226e190c8ff885f223a218c3ff87d10c521a9c2c4881b224619a40b78cb52cbe34ca334cad7154e568c57d4609949a1e8c5a445898d4e21843f88791060e07a429b912f0d6a0a6417486912b020b7c36a85b1044613b48ed85890cd214ac0f286091591206e5d887a314cd182623d878b0fe2478415a43078d6a1a3418396652ca20c640f48537225e14ac304934c860f1a3435a883b060e5994b28831915465994b2883190d1a1ad4304d12315d218849a34307aca20c5c18c8a5514b6594418b83190d1a1ad49a392e30c121884237830714bd182642192df10810d6eaab81c2860f1a9c8ed835d0b624b5c24f41e9a25e1ad414c86f314921274430885f0f161e443f8871f05c60c1c30482e90d22562cac082e105be1b542d885c90b8e05140f4953b1a7e18a435391db0b12161c65d81e506b60ad407d94b529be033c22484af08da3a7c9aa4609a25e0c1c3048d23225e0c1c3048b51226e05bc5714609860e292434692d506322b343468a4925aa0c6418382990d6a1274430879105c620ec52e8893153e18248918ada8f5f0514918471d8886102a2f6c03d0e3a536a171c04d00960b8a1dbc05d28562c5a183ca492cca0edc524849d10c644bc35a82992cda22c445785ed02e605c41838a670c122bb48918aa7149a187c1de93a72ce60c742b4856b0f5d182624e88610fe2218c40886b505321bcc2b2868f2822564c40d8b21287e486c07182ed05d60e64238805a860f05c40b988af1162127443087f10f221e2c35a829905d21a44ac5958105c21b5457685b10b8e1a9c31491db0b122a9c0f2861f077a0ad415894df0f6e0c1c88c87430ad24c422f6d12f226e29321e7c6ab093e128c1ac9662876f2924b32912f15ae29242f6912f25661ad414c964d1692127443186ab0ffe1f4431a86f304924e9c0c283cf1a4e448c02e81fb25f632d42d883490c3e193c32883dd086a10e414283b719be09b4aac85312a0e10ba1e7c49d10c6204443086350aca186c40d8b210c12203c29283cf196959368979137169117b689796750d221274430879105321ad417482df05c21fc4ac085c915ae07a643087f10daa1e2c18a93a7056217b415981e9095e5932b3ad12f176159963469626aa7b05bca9e4a49acca594418c868d0d6a4d345248ad310762a8c8918ae90aca188414c86f326ea44dc431967510c159de0ed9566accb44bc69986b505322bec0b791ff10be4474b325675a436146cb39483b8c464d1a304c7f1107510063048400ace71bcc3218249101d20ee2b2868f1076599ab38c5332881568e30f83bd088e568c327566f8d2256020f8c1f1284159b624e885f223a1ad414c816f2cc9597e31a82990c3e111c32785b10b0e0d241ef83d50bee4bdc0c283108cd321843f887910f161ad414c82e90d220c5433482b305be0b849d3965f0561505e0fd941725f559ae24e88631022218435a82990de6159434794112b26206c590921b01c60bb4175844b067e4b1ab34c2990f4705bc3d19664a3bb44248ee5667964250fc1a484e9093d50fe347943e8cd31ad414c82e90d220c5436a87f10cd157deafb9610accb0c442f885f72365598e093808cacc30d242535349877e55f2987d3492c21082e21b820aa5670c4cb28832325664c3c8ff52b386260a6435a92b30cd21fc43c8878b274e0ba4348958105660ac417082df0daa088cb2fc4ed03d259363ab882883d307640f4511b89da14ea105c20b22354ace189965125661ad414c93a706465974b26816f1499593618982992c9a0c2ab2ec31f17614c3e42f911d261e0c7cb2b565b96e2219c3d491c508e21c342f78522acb313843639178acaf2ec40b78a66acab11ec27f84df09c219ac36391790949594635a9650a5fb4bf408f56518d1a462a959c6912ca11dee2db8844841705f429f41e98ef61dcc10592b303d1478636a811723c1594e223881aaca30c4c35a82990bda19a43f887910f160ba4ac082b30daa0b8407d813f074212bc918564f82de56a2b26cb7110ce47fab25c721222959261c084e6ac8f10fc29d56398c822e6aadbc16f2b6d462e14c95770df6462cb1c4b0d862a2c32b22c08301020c0ab21c25304c2185ab20c1851ded58fe8bb8338ac7b458c0de51378c8644dab1dcb292c42326214dc56b05361cb21aac627236a00d41aa83f8ac7355dca25518b909a17c489c918aac6f0924b195635aaee512c2f896338f420c22406c5bf10194b5631a92d4ac6308fc8b5531f8aca4c7c97a562f8c6a1904671562d808e010420052c385d24b0a3d2c2070f4a1e4416f562b90c212723d5c7ab0621484e2db9187242647d2b14c3b308c9589e31a91a890430924410562582de51eea3d8310a683214c426921b23be4d02b11d5b523e958861038596ac3f16dc2ca4825904a587623491aaac3718d48d55555aaaa05e2b00c6f10e1a2184b00885eac3315bc2ec8ebeaa33026ca8c53a78c8609249d348218c8a0ee441055d5877e5752b0bd2150269585600c876aac27182c13956118c821c32b07c249061d34f62df8d3cac1b186c40755918ace5642b05ccbb19ca10e46a45609a186433c36790a2857b0af4344560782f6)) (q (ReplayFast.packedGroup 6 0x119c20986169937015ca984c2f8c2a180cb164af99a622be46b68c9b185e44646b58af9193605bc6634c2f993635b48e2886523fe30ba93fc2972a79331e29083bd24f6331a6a7c6431a9d464635c965a9a9b0efc8f7927f082111e6238965b08f20c4442f85f10e19348623895ae8fbb473c8d887dc99730e941c34ae195c23482641c6bd23211e9635f87a495c3307c6a68323183e35343848cb915c20ef4641816f2af559362b786c70702191c2be86890b5e04349d8560d8aca5832b24c84d0dfd57363d0830e90a3198c32b865d0cca2142abdd57b2b990f7e5b888590dfd0f5e1ef85e907ad4e962b7856d0bbd351e31195d2983f307c6a34fe5aa1e21326a7cfe51a9e196c9d24d4f8e1a19547f24c1f9a9e307c31a861d0d761c3442f871f15c24c9464155cd9a9e351c43295cd2339588e30e86faa86f1aeca1b51918c7a4642b0cc623259157ae04d8034a5f34be429055cd8d76307aadec6ab008a010c16942d9897247a41b682d90eb204ba905c04d241556ee18c963290431594410882b29bd468635991a0a9bf18dca6f55a387520e12410c6f310414e4e310939325e95666847857720b1142629786710cd6142409b84e0ab1f411c0c58f18ab0331acaa4c0c1181930ae61580b6aa8b0d84a8bc5b5104d543e88491d6a9bf16fcadd52d78fe24b5aa1fd0f70aae413aa01c52f09b94dfe63c93618182305a615c0c118554b768ef92dca5df31740608bfea50732740608c3097e303045f851af8c82190c58c51a9818229fa8c5c6af093a4dfca1f511982de46ba6adc6b9158d326612495d4992f0a242248652992b18d43894c938b662112644c0f508cd31fe07e8c73828e545a1bec37d28b9319635d918a98af1ac430e85b72579311630e859710161be259ac6370c722cd25efc5b70b66356a5c1c50f0d3a1b92547c49d088e44d24a8c429129f0e9c1c3494d8d8a1b9a4a5c349093d224e311865f0caa4a0c928481fa33e4d8438891c50cbe49422e5c3b32a1d13ae1de959c816f324c63984eb016e319493291c510ca586c64c44eb988a49ec4498c7f016e31944a684ed09d613bc4a88c97112631fc64c894f1296207c400882b109a14fc97a8c930c6a1874329864f045a037c2e54951992e224c63f881f109a4bd46448c930c3a111c37c8c450d2a0d7497d8b82929b325c4498c7f193202dc63286b9192618748ce885f10ca1c7c39092f50df214ec6448695088e537c5c1481f993202dc63286b923be442438685ef103e31ca427c43f0c3a14ec42786f89127326405b8c650d72224c2928c73188a49948e28865233a324a449c89318ae14c4880489398e602dc6328377877e1904ace40b7816e0ddc63f8c9912a2322463986a71126325c8e08c450a4a4462449c95119121a9c1bb8c7f09fe11ec4a68c95016e32642939119093e324c6228349093a187c21c889310c525466398951192e188464c91bf016d25461bb8c7f0a4e324c30d91a886ef32641bb8c97016e500c4a68c9518e6254493d8c4492a31abc1df8a8f192525361bb8c970d331a649574377816e500c64c8377109a442438686bb17bd0dde1bb91bb18e50dde37c861d192507d6977840a816f2f7c8978c971926326435d80b7188a46dc63940b798ae14cca01912f192e324c64c9545192a1b1423d850309ba0ddc270813717be1aec30e894d12a24674431885f0ffe1c7c97a86f919121a548ed9121170616c42eb81f50ca2193c046837b050a10d406481cf016e03daaa2d66517bd537e8918c44951f187c223870d10c6217c43287d123721c841ed85210a7e05f4547543582c602341d383b1085546a68d4852f1932324ca0181d3258a15742af8c8909d2141c21a8c950d5e50fc2df9434a353324c64c8c972806537c5c186952351537e6498c99192e500ca6f91a9a3522f7aa6fcc970d1a4d0c64a547b8736036ca18c14f045a4c5a9edd3db091a100aa15c47b0a061382a01cc930c6a32629efd37f2355482e10e920a8eef1d4c3bb93dea757024406147058d321c1297ec14b01fa4bf29aac749023d45168a291f4a69b18cc2ca51ef88e247ba988d599246a4bd2978c0fb29694b8e1de880ea5bf1f44aa452d58ada5862959c39128054a760bf9430a46314b49784cbb8d2a551217bc2f71975478604185e2a23311ec27f929c9a7f16d46ac47a585321e9438a45f58fee1ff490d8b710bea0c3a65dc23d05992c860c393ac9493037cae649df8b6e16d45de48938fa2551a25ec04f009612f2420c8192c4520ee31295ea8e170c84385481b8ffe1faa3fac8030a751fae31b843f0c9d1e8e319864e8ee716fc5774727869216c494a47158532491a334c0fb2755182630f87f48b1318dc21f95bc8afb1b1cb24451b86820d7a23cd11d237251ea220c6a70fd50cfe3a387b6860f16c402e8d2684ff032407b41e9887e194a080c6350c9d030618381e9225e1ad414c86f30b1247fc304881b10c62184432864304924e9c89b85650d1e20443bf88190f221fc490d87210202563c171846f10760f3433495810da61b4417682eb09d213cc27680c10f4605fc4ef8d2d19fa59acb388cdf0a7e110403787290e4e11e413f8773067e4df42be40c188de22bc56b8af5063a2b2428d87ad2ce248e455c80c108821c52334c2990d6a44bc1838589103616fc334483b8532) (ReplayFast.packedGroup 6 0x1b8a5acce531c251e8630e86211ab10b9e94682e7062634fc2b68b5916d21a4c310831f161e2ca452787a1052a34fca9e8b4a85cf34fc5af9247298e39a472786850cde39146f182e72b7a0b4408181ab033e06d48d68df91c2a3694047814d01a6030c5948b4b0e6e05bc73cc76503850b9e1738b0e9c8b531c734856f0ae60b6c72242e78ade15cc1738e4584323912173d4c71cd20b9c151856d0ae60b6c6f18e792b76021c0a981fd1b8139e615194c71cd215b42b785730ae2040c6e0947903fa3a0404585931cf204e41c355bb8356067c0da8df91c2a369406994cb0e6e1d940e181292951393e02980551c9d51ae9268bd117160c64534524da49a0c6c18a8ca4a49b2c0c18b8a96a48f34fc9234de59bbe37bc2c98de4a48f4a345b48b290632293a729d46b1c1d2d7e2b78b5f1a7f34fc2b785730432597c7294e4f9bc60b6c7224d3f9a7e0a642b7856d1c9e0c4c92387a716e2206442c91f51aae4a34b434e4f8cde531c12482990ade15cc10c856d0bfa445c9268339034e393c1038d571ad22bdc3499682a49b19bc33b94c7249a1b8c37283b523e715bc2b691f2a49b15bcb42967d0ada081c6ab868f04920a642fe866f249a445c6b486212b762bda926c56f2d0a59f410382990626491c5b8885924995a1e9278d68a49b0c4c2b7856d1aae1a3c946924d1ad15a162b785730432394ab41c6212b7534fe33b866f298e16c43718d3eacbf02dc1038b28a98f597c75f83250c1e17f419594c6ad030be4480826ea98f15b42b98d3f05fe0be4a63567f85f215cc2b682ff03fa0c941959662acfb359c61b820716cd59ee287926caceb59e47465193acea386269fd1930ada15bc57c8d3f1ac54e269c483a1073e3a5a9c4d3891d5151be2b6857128dd59e674e85931c9559d670785931c4959b6b368ebeaa7f1884349953f25e93a1e2b7857328c938d674385771c6959b672985931d2938fe75f8e890aee38fab35c6830dd5598e30785fd04dd597eb29860f0bfa0be4195832528f209bab2dc56d0ade4ad2b29c56f0ada17627f1cfe32ca3061c0be8dbaac9718342b685fd0ae22f1c1ff835eac5b513c1af55af858609ca7f1cfe31b79084e1198212ab4719dc33786e4ab3f390c2c98e6caa1b0fac1af4e478ade15c426683869c5b38b42bb8e46a97b14941af4e179c2e38329d4c6330c6e33aa9b1ce3f1cee0aac6ea52c58ada15bc93ec08501061772901c56f0ae2568a8c9c56f232616fc2d98d66a32715b42b7959f1ab944563268e62a1cb3894a5e8e10a0f7003c9f74fdb8b6a4b5262bc6e5076a47ca050c10b014125261da85dc92870ec4235493d81b2051c0c381c291c70ec490148bf8c3a46fa421d04d21f614e487946018bf61802416c39b25311fd631485cf2ad91fce28186e08daf188c34685b728864a2a2d5c66b0ce235b21bbc5fb2a1909f63f9805100ae09f41bb89450b561b5c204893e8fe70ddc4a2855104fa440236bc457085518ae3468c568b57255449e8377128a09f4038805700a201dc2d5893f0856154488045ab880a10e423390f6881343dc87484071ec90dde4b3827d09d216ac4a08377127a015c0298fdf21d212d44a1925123be2004204437786ee49ec4af45ab84fa0ddc4af85ab0c561bd4010805100a61b5c6b686710d0656fc0de8329222d1b5e13e805700aa014c27486ad0d8e1b1405b89591212473c294886121ca41ec7ed87f10b260b6c36b45ab927a09f402984e91286102440188010b5646e4884893f24a2473c237857d016d102602b80510a76445421a842b127d0dde4a18377127a09f402b805109d2102449f842b078610d4219853b0c8e20044168966881313a42d584090a7516ae401880123724424895896686ef09f402b805109d216ac215893f086e0dda2d5c4e9086a0dde42187f484fb13a41bb894504fa24fc3f9895f128616ac49e8843100614ec2238954908746e438f92510cb24a2a2d5c05700a20f0c4aa861d108610b421a853b100e200c3ff91b90e3e1be432c93630b55210e4aa861d0c62191c4b380b72386473c42f88650e3e1c8437f853d02fe21fa2d5c95500ae0154028842d086a193c2d891db0b5656bc4a4482da87602da3f9c94312aa0ddc4a284e9105a2504421893d088e1fcc932484386ee01dc039927d0a3120b64aa9193129213a44b3918b0a06256213ed62d04f9206e1dc93a8881310fc4aa427d84fa0ddc4a284e912b210244af868d24ce24f48ed835d0b62206c36888430e3e21fc99192fb11c5206e3578966881301dc202894500e2008c01092c524f6124449e8465294a21fc0bc84371e2e40140c08fa684fb1014038837700ee11acb25895f04fa2564204884d2212259c2d6c64102a9102697a894884fb2524b25895f0c421bb42b28377128a015c02a805112aa18dc21f8967103602dc36185ad0b621fac7af90e320ee22fc416840904fa208a40dc621239e16cc40d8862ac97259c3208377128a13a4b1689590d5e49ec386893d2c962192b16c40506ee140c29a55af8b6602da1bbc3770a6224fa1bbc52f12ce25041bb8942aaf70efcace5531874e0ec421455058636588aa10d26518ea586c63d529b808a541211ac235042107ce31481f3284135b6029805709cd26664cd8999006935ae94d80c483c719cc0f14d3189663f7a663c3a522de)))) (q (q (q (ReplayFast.packedGroup 6 0x376405386770cde1b9c65f8e891d6651bc9c48e7f06f612646e7437b814e036401c8e890ada15c43678ae106f61264903804f1b9539fe6ec80a701b200e433b866f0dce32fc7448eb328de4e240c38ea71cfe1b3c455921e9cff39fc7474ea78ada15c41d1835f0a4a522a6ecc0a7197e3a24759946f271215bca4e949f248e526c6ec8e71045e39fc747914b09b24fcc6f44e7f845e029c0c380d90072013c9e787250e661d149dc93ee9bb3029c7448eb328de527c923949b030e527406c8039197e4e2429c8e6f045e37647248e8d009e1c943a287b7035a379a724c0a71d1215bc8a584d927e6379a6ecc0a7030e3a24759946f293a0364054856f298639247469179084a3762724c0fd009e52d2509ca13185a27fa722c731016535f66be94a11b0138ee0298e449bf30e74227920509ed378eaab828a9987053c0a08de89983013c0268e48997f053c0a68e70978b0384a5f44298c0a18348b181bb08512f0e75494c51d252efe2b6856f1982330c2df8cbe956729c40608a868cd315bc5df8669185a16fc5e14a3d81fe1eba19fc3f52a0d029e053833f1c512036121916a833b445475f41978ae615c40288099006a1a0c342819d032e0452334c56f178a2efa1bdc3a329790cfe6d98103834a3aea053ce8906f6029c19f8e89020615bc2029179034e54f22dec87f115a030443d41039d12040ca3783ab0b79177e09f86688b7b03cc20286830cde128c2ab846a8af3530443a41039d12543405f80470af2014c0818195220d15e674484950ade10148bc86830cee138c2b683ab086a17f4337857911e616f4a3f8de32cf60b9c32085de8f8f59b44db45df95822b245628ac70c4220322dec0f3080a11aa2bcc3ab01e6153c235433f8ade10148bc80470cee1a0c2b685711c32101c70d8e23075651bca86835f1af60f3401c80d12a6e1ccc3a387ed067e125470e83930af2376c27184b32ae20514561821b09f216f436593a51c4915e605f8053020606b4883433f8d0619bc6de84a30f6e152c6ed84c90a69029e1bd8e890af2029c70c85df0ada15c41d1835f0ade452c8bc80bf0c0a183421784d91bb60cfc1fa8e1e867f0f3430685fd1af60ffca9b84990e660cfc6de45df9c3215bc8bc84171c45029e744856d0ae2177c1d5950d06be0f3405393ad1b09029e2b6857107560d7c2b7917922960f34a8680bf014e06549d694850a061764a2f8d8e8bbf02fc74486050c1a15bc6fc80bf0c0a18342b6842d1562183430280bf085a15b474487c7075e19dc2b78a3d0bbe596c9318e89075e22142d8841f2c9638ea51ec241046e395c724827b14791f1e05f86050c1a39fc2168e930ada15bc55987c7156139fe302860d0ade45e4217947324da524a2bcc37b1d1215e4750856d0ae20eac1af83cd275a39fa748c13f25e139fea868d909bc719dc2b6856f0cde155c2ec92b50dc92f1e1c995648af30d841bd80bf0c0a183421a842d0af23a2470f856d0ae22ac46f185b1075e2f1c71dd3931571378e2b78ab30ada2ac43e38e248af318341b08605017e10d4216837b1d1215e475986770d06123424c83f5267a2a649468ab91bc6152426e926d155a2aac17392e7156d378e5578447156915e61bd8361017e10d43068605085a15b4558928d15721a4c310856f1566378c18986fb10aa20443e385789bc74a3455c856d1562183c2fe8de304e91f1e2d98ab486f73a24a63837b1bea1f1c70f950d1c36035c024848d0932387499e8dbd2082052c712803b0306385413382631c22404c87287288f8f35ec7f184991c3d0deea638e890f8e3acc24c837a9c0b3afc88a8ea086f73a2405f8eb31bb20dec0d38dd1030236326ecd46f008e181430686830d0a15bc02b91792296441c217849909b204521bdce891d6651bc6fe848d1bfe02fc02386770c0a183434186850cfa19bc2168dfb080e12641bd84e324e648bc6ec437b83423812053c60f0c1a029c02386770d061a1433e856f0ae619bc02b914b220e04e41bd849524e51f1e05f8e890c0a18342b7950d0f8e37e68bc914b0a6610ba3e3d4c70f8e3a24759854907ea37e23e3ce892a1a38147488e9b2ca639fcb168dd100763abc24683f5267a3a9c75b814b251a099c131852b1c76397429b82250c9a1f1ab29c1831ba258b624c8eaeabd71b94b2955bb8ade1762a86c56d0ae20eaca8654c7a98e3aeaa9ece9b080e3a429c9c69327254c1e2b6857101360fd4983951a9a7f014c0858d3ea98f066c714533d8d0615b42b8866f075e58b2923ce8909323aca39cc7390159391e1d38e46a2fb19dc341805300ae138a7edc051267939a619995a29ca7057c727c3b10a31391608191ac9bf34a342954de383ca54fa65cc56f0ae232e269fc5730ae20104af54c578ece1dbc3a28149044e0aac08d801503cd0d6e06f835b051530b62da85b315f124de32891a52c450b9e94682e7187215b41738d3f18ae378c18986770cde531c37186e5076a1b2c2b78935126e30cc2ee821b1bf230b47228b83184539167318e771c523a8406f814d089645f2616c56f185a18cc2b68c270c4216c421a9443249d37e669f8c570652378e33b866f298e1b8c37283b50ada183c2fe856f0bba369611e826e98af15bc1738c569a7f0b9ca638b5f0ade315e616856d184e3f6c61b4b5f8cee15b42b7866f18ae) (ReplayFast.packedGroup 6 0x1440208099235a033c3418685022a090402086770d0615bc2b884290376547c8a8815f09c1046e07080cd06e2097c71b8bc50426392c0288041013246b407c826300ca1db43b887490236379c9fa82db065639ba08dce7d008234fc71d94a91b9a0abc08d473586e20cac06680e106e2084c72582631cfa15b412f8e3700ca019c342856f0cde39bc16782a71776536c3b7879905de081c58440cd81a603346d946cd8836115227cc005069238d42c98e2c89631aec14c847888ab15bc2b8954288a70ecc8f940cd81324884066437b867a0daa066c0cf06f60332104c209025d0dee20e8eae86e3037c731433f845a08bc11483711ca900167448005091a3aca0e2d2110e8a0dea090c0d9014f4fb439a8cbe80df0e448f5406b872a47aa002ce89000a0ebc2b6856f256a001433b866f2bd5001619f800500d63aa41118e871c9901ae002833f038a0014037822302420cfc7448eb328de029c2298e4b0a7201aa229ce87067d0dc630785fd1c5e56bc480406b80d6019c7438dc31afe38f448082a32a5101be090800500d6019c19f8e891d6651bc053949f1ba601bc48082a305863a040c483712a4e363a1b8c33f000a0716037825f1d0e3902090c005067e5284037ce871c7900167448eb3093200146e780a7296e0cfc09083711d123acca378e9701c24e2450b8dff00de4c1c6c4406f800a029c7448eb328de52dc6e78e9701c2048401d8ea91d1e4f3c3b4806f1981048603780a71d123acca3780051d2e038419f82e5271215b42b7857122f20e8c202835f093214941e683f5296e373c2278d8913d2061c3ef8895247101be7448eb328de029c0df9470800b3a24759946f014e284c05380050a720cfc7448eb328de4e245018371029e15b42b881c500761c9403792110e8a1f243f1845306be02146c08a1709f2530c3658121275e361a090ce8d030e4fbc9f98121002e379c151836f27ee59d2229ce891d6651bc0538539079a0fd46c3818706f741ec05741c5814e00147448eb328de1264a4d41ad8e4a484465f4005867e3a24759946f2712280c1b8837b014e053c1728005079a126422a845313d248e402d8769096235d46dc8dd1035a59440e244b186e2053c17289e9240e016c50b8e090962061c6c284b31aee06b46c644b18d96517a229ceb31d1251bc9c4833f140615c42b68005079a126422a8bbf06be02141b8837b014e053c17286050c1a4c1ca8380bd085a023c229803b142e48e46fd8d990e7653ba229c14f0ada372c6dd8d95080e54bc39d87410fda48e43f084f709fa00f44c9845309621b345824bbf86e2029c0a78e8928de36046e6803b00b51156744946f014e2f14a8394a6800b3a24759946f014e284c7598e8928de4e2419f837b140600141b880a7029e0b9422a8bbf13d236443929211197e35f424c8dca9afb51bc24c8dcd1b76101c6ca81b11ba12efe744946f09320fd46e68dcb080e541c6ca44559d663a24a379389067e0dec5018371014e053c01d806f24721f843b48d7d1b220fd402d92071b021b2c22a85b7177d35f60538cc1830e072265fc17d2a2127a601d803d007235f46ba43719d0e3302002c0a7029e3a24a37856d06e232fc6c0844f0fbe1fb427e8e950f664f3c002836d0b6a27a429289729b03029c0a78e8928de3a3402784b31d36379c0d68dfd142e12646e64a1782f6285a65fce8928de029c509c0cf178a529c04c951a86e3053c27b87e90f82284c07080df1d1a39641b882132cf1284e27b87ef1bf2534c7464a039d123acca3780a70ada15bc2b891790746452c202835f095612641e683f50a4a284ca538a0294273acc744856d0ae20e8c1af83f5093251bc053949d0a72526c7248d869407053c27b8df90fc6361c6e68039030e2254037437b814e053c7448eb328de15b42b785711d3a527c070837b22f20e8c8a5840506be12ac1e68df886f7029c0a78e891d6651bca4f837b1b1e39fc74e80e127123a4c0278039243d0dee749804f014e3a24759946f1d3a0384a4f814f271212646e9803b14050cfe7448eb328de4e24053856d0ae232fc6ec837b067e3aa474e8d8f293e038424c83f51ba60d7c01d83a31d26013c501c05b0e4a2f0c3a28d3f27da381a19fce891d6637641bd80a7197e51bc9c4856d0ae2126419f8e711cde36046e2853901c20fd401d835f074639b4027805b0e4a12cc3a28de127da34fc6fb433f9d123acca378499140637641bd86770cde1b9c0538cbf27120cfc7598e89093251bc0538a131d2e373c6c480e1260e38c439294c30e8a4fb2509ceb31d121264a3780a7037e1b3c50985392936361c1fa93072a0e5264a618bc5142f03f4a5a4a139d663a2424c946f014e38c457080e1178a1494a838d86940719dc33786e70ada15bc01d8dcf0d9e284a19fce891d6637641bd86770cde1b9c2b6856f00920cfc3678a03185a285a19fcd89067e36aa718ceb3014e3a24392806f0e8a1f8cab18dcf1b124fb49838dfe9bb3183c2fe856f0ae63764116822f0452088c72a8e311c86097472f4dd9843615bc2b98e7504420854728437b9bb2029c06c8e891d6651bc9c4837b1cfe1264a798dd29cff029c74481870932374a1bdceb3014e3a241bd8e7f030e12646e24e7f9d123acca37837b1bb2029c06c80390cee19bc3738cbf27123a9ca898e6c86f7)) (q (ReplayFast.packedGroup 6 0x22544bc88c523ae244cb0d88d4918b235431a88c509d6232244ac84d22122354355869d093a23fa435c53713b226ec35388cf10a61fc442a87ff11aa187431a80371192277443589ad112a1abc25586510c9e1b4436982870512111446bc15100b5233e4ec89bb0d4e2434426910910a61fc446a91d7119e562c46b490d91aa18d427591c113761a9c338866b13b2215440c891309fe2434918852d09ba0d84496891f2a2e248a4ddc84d2212235431a8979137526b6426910911aa18d44d649d9909a442446a86350086011ca6b89bb937626b68d589ac9377213488488d50c6a13ac494c8c523ae244a46ac9bb15f21a3435788d50c8624a48cd928a9377235432189290086011ca6b89bb09d627624fdc6870dd525f602180470d5e1ae446b94d7118924a6494804512fa23ec89089fb0c422354ac28952984b09246a749298086011418f8929059a0be46124cc18d1a1a5447f4cb98626494a612caf90182254a5e2c29510752efe8ce8b59a332503a584c8630ffe0402509c6350ca1283634e8047008a2832501c04b1d2127d60be817b1dbd27a6349928a930b13a437049798086011c23d84ff094925be3578043008e128435184e912de4f7c36845c98086010401b801f008a011c03e807f2242149425083fb0d4610d42a584570bc627ec1c18f1f287e44147d690df21d2051c06c85c929e925ae3478043008e12842938971130a4b9c31086f912de46fc42a847b12d6206425292310a5a19ac4bc954509b90ac61748295056123de2d6919926252386aff884c912b27642df89d29077159490e47e988e250b23f0c623254d1f2634384a48db71b6c28f47bd9dae3dfc0be8f728edb05347ca4741928e19a44ae47358d1a5112366c09101a21ce49d546a38086011c27f84a08d4318748e946698d4220ea2c9cde3038d146e1d1851a89f303a41d2841b29ba0e12244c141291910a690a81c287f3122424b8688871746a457f4371a5ea2a320cbc6bb14d5056e54886ab14a61a9c34e86a3151a2a4c54a92f510a61fc4ac58a6a82072a148df8a88819b59bc53540659be210a4081838b032e040c21480cd008200141a486830d0a19bc1b883f90762058c253806504be098c8a782cf00d3008c094406586e210a41fc8103019a019427c93c30956164c09887510eea01a4366815a80d3040c2148069000a19dc34184e7034a14cc33494fd067a0f341a5459381f2046c0ad44f987f2040c2818cb909f219a436581970cee19bc2c986e28cd3395c06a8da68b27065c214810300ca01a403380050c0a183430785fd067a069c194843304de53f4a3c83cd05460d2c3de879f05ea39ca27cc1a308510fe61b8800506921a0c337849e86e34a3408183350199065e0818429019a4a340cb8555066b0fbc295419788520334020860f0bfa0ccc19b826f2942065c0adce5b01aa36b2081c429019a040c0ad85930082065a0adc1030852033402086850cde065c27c825f066a0b4ca6084f90ada15bc5af85d90cd236bc06b8e9c820710a406683710bfa18340028349019e056c01480bd07f215b42b784910a4a040c5af85d929062b8457c844d1d41040e08184f882b7056c342866f023604a427c825f066a0b3a1b8c429019a0dc408d8593866e13e66e38da101ae39621b8d4a108520334067860f00520ccc19b8846823701042b985711fb503366c8811b01b603446d080cd1c22069472e4213a976001208dc3710236045465c8d9101a2033400283490ada15bc22984f904260cdc6ed8d9b1c3a38948c98e190966342470b81af29423f8c56144f986e2114c08d81151972364406880cd0cee15bc33786e7042613e43a085931bd237bc6f08de50e691d0633b866f0dce384c2b78e1d1c4a464c39ac6cf1851164e109867708a619bc3738115197215bca418c2918164e1c25988f3034a369a27cc213065e2d6208ac6770d060454271437186e2364208dcd9101ba3a8408d80cf076211ac27c8d9101b603446d0841d1cb913e6214811b1b22034427c86cd1b6513e619b873508a6084c6f284f90e8236bc6d385931b3d13e610986850ada011402195bd0eda13e4acf88f1066a37023b6c6852b7a010c0228e5128c239d416d88e08e6b114c1d886850ada15bc10983370e6a1d04022804313ea56f449188f728c200141a485771c5a39ac16d8ddc8e83014422983b10cee1a0c33780f10dc64f5c273841d27a51cd6002856d0ade365c6d78d9f1b460b6c4928c25124615dc07882391b3910a60668e2882373644066811b06e2155c2a88e1e86e30374750411b9b22037433b86830236138c270852d08aa3a8208dcd91019a046c1b887350852376c2aa8dea8e6b38742aa8ea4885314dc06d80cd00ca01a4002838b1c2238642298213067a12cc8c9836f0f821fa427b438b8aaa3aca1b8cd9101ba033470d8e990a923a6a08dcd9101a203742b7857119720e2c6d484251d3504561d29484819b01a4067800501b2034c1b880cd294e35cc22982131b1e35fc3668d85067a164c08a8d77023635e407f842906de1d64a4444298d9a36142598d8d1b1210742a58942823706c46c64115819a03640698d73036e3632066c37101c203345e2826300a2084c73e8e4b023610a40da81148853097c71b872b2972373208ac0e1019a0dc4002825f1c6e1cd42bb8e9d178a) (ReplayFast.packedGroup 6 0x102a00fc01f11c5028600f80a09453007c64d4a23803e50d21e7c01f079d287600f95ee86ab007c1aa437f803e0dfa50ac01f228d283600f954e9417007c89e4a07803e5052500c01f274127ee00f938493cb007c95b484b803e212a4eec01f229d276600f91d493a7007c8da44e5803e13924e6c01f22b5271e00f9150806b007c01a408d803e02324e0c643104926b610389ac9377050c47f49af8d06598400249ad990626068d8927892fb085c98482370dd125e6944851e92eb532488b4971803e0ec48fb496f828604ba4b5c61f149101be027806e9103053444041c581b20712244c0ff0911258e0278bc688f31ae423c495d807a482a4abc61b29bd254e3788c9883b301340ec491f8d26247a464c4391191251e34a950492771a3462249038d1e240a1bdc38f06f524c606994ca925b18d459a492981a24eaa167c6ab059d0b4635582d091e311ec478492380963f7a2f6c6ed197507660ec85ec923f1bb498f49198de24d0238ec6370e39244e37895d4921b1a3c58249078d5e5062481c6af2b2523fe01f94f48483187cae340f1803e0ed412080f08b071aac2c1406f81c201ba184c71f223a0a5ca0685eb061123ee7f2928a91ab11ec28188d491e3015c02985030d8a138a41ac14f029a1b523e2d1992c350b4e35582d28e7b47f441a45cb803e44fa1b5c01f0b9506b601c81ac80271cf43e280c500260daa1a7c33d071e0d3a475d39724421282473c0bd04ca027246fc47b0d8a48fa46dc0850106178240bc595102e102a46ac69d0945233e06c8cbe919700ec01c8ed091930ee431b840a916f087c1ce815101c6016a454d4d502691fce362869d0fe5228e223926523be200488d489b9f3e061c7854895805a00c40bc488182fa45c2435c0e9278d20861cc834a8ff705140a190a88e8318bc12880b904e11c3e01e9372808f05f402342d58d560a7c16a46a3828a04c230ac4470872314a198c7a916e2471442c85230bd21bfa03fc01f011a1fec12086e280fb007c07a913d0ff61b8a03dc01f00a648ca023c03901b253fa00fc331003e0a4c355831f2c09007e03d8615008e1a4c310801f11be0924b198319116d01ee00f896280f31a348d340478662007c03d8079008e01f403f92fb141519a638a91f922191856897801f1461162e30a83fc8663007c46f8963049244bc518858b062e0a5c511861d116e0cc4a0645f98c3a56122c5c01f120d0cc6426913913ca0c3a123c18702f63b92022c61b1041010e37885f8803f010c34c801f008a23fc4ab8247062a22a2123c86b00861a6400f83230c5a52cc4ab866914022be430d860b048e4d2c142804511fe190c46288310d5a1adc3d381ff1429007e02180450662007c14286a286631abc435895311f6231418a88a2803f010c33486af008a21ac00f94110e8223c4462831511350116352804390d6007c0218045066224c44ae82490182225465c8a288663007c481833100860114387858b1f151c3e00f886b12621aec462895c8b17162c154832b1191162e2c58331008a41622c5c01f10d6010c023828526960c4c2c5895c8663007c4358043008e0cc4142934b06260c7c4ae89030b1722044628a290d72535c4e343318b1621ac321801f00860114198890305f224c44ae82cd04920c4c97b4331803e21ac198824912b90cc600f8a1d0b162834503861b0086011c38788cb1056284c2bb8fa3055e0aac85a833121491c3e00f8a1d0b162834503861b10d6190c0218045008e3e4cacc82af0ca22574387882a8b17007c2c58a28912b2254435458b803e28742c59411140d162e00f8a1d008a011c31492fb0b1e162c481868b0b62561c49848cb803e21aca8789309193010c022905d055e3e5a462c297274d2256321801f12624bdc4ae48818d5e0c4c435801f274e0a5c18f890290d7007c89788da8d470c8c9a545c9862e309200fc5c9003e213488488d512fa46722e4c01f109a442446a961b23ae244c00f884d22122354021804729ae1274496401f803e235430e8045281e4bd434a85c92242226c99289468b93011c4ba92fb11cd010644a940e803f011c351801f10aa4c4c94589e919824bec500401f80f201fc00f88d5079a11b402084470d46011c86b804520c218d42e4861d0ffe193c2d885770b1a127450046a38082235431a85c92c36010c02394d712511726223861d10c6217c3ff871f0ca61bfc14283132695010600f88d50c6a010c0238041183e535c4d784eb1399010600f88cb11aa1a34a07884d2212475c48c4037888e43ca00fc043008200dc00f8045008e01f403f886b0b9225e435184a12492220489083fb0bc610d422b854b287e0e0c88290651e3e3eb486f814721d208a406c94f49103010c02386a3094213a4435924911aa18d402289810d1a25bc8c585b10b1a25d2351c86b11aa187431a8525110225c48e1816f12751726435869d0d4e1724292848f130225ac4ba45c98d3a1a2c43588d500860104022804709421a8c27488c52c460c4c2e48981185e51622e4c6a70d3a462c2e48974918b23544269109093a235431a91ab138121ae46a886b118a1a2ca0748c590d6235430e8635118a13aca07868d0d26277450689d2918b25e4021804725161bfc34686950626270447589fb2c0921ae46a884d221221ac44ac655233921ae435884d2212))) (q (q (ReplayFast.packedGroup 6 0x147247cc695062e319247ac315118921c61de861f088e21c429048ef84920c32256c6b3232e1fc49a78595095a1b422ccc63f0b3115ee34787b10fe215ec36981e505ca0b3a476c2e90d6a1b52474c6f1231d239604492fe85a708f412182d291bb1a4c94247a38c3e111c3d148d98c4650a493248d396b2586a466d2dd109920ee14b883a88a313b48d085b708a1231e20b853491870b140ab48c1859e0a74108489f81f652aa439c03901b647aa438c53f02fa574a184c3170611114607086d50da220d4228417781fe05da436d2d30f1d20fe32a865f12f11c463c787110e2647149b247778c5255b2104c03b028e037c38d4011843e1ddc39d80c3001e0044104483d81a2572c494481d8d86173c34d86e28fbf0e9420d954a86230a640b783108f9f1b0c2e892548f1f1f3c34c878e8f9f219464a936b15f11f2e333830a8f1f219464a88570f1e1c4438986550bca1be4618478f90ca20723c6c15129c11e261de94492515167e2cf91488ebf49940b795788e5b073c0e5808c8bab1bc497145cb86ae049401a448985b612222bfc039007e3c4478086cf1e1914b601c803d007e00ec7c48ed307ea3e1a22ec61d26f6586a1efc3ab08cd0f6643187db11910ad601c803f0772187c21c83d880c32604422405fa25e017c51787cb0a1e1f2c1ef912f00be15fc50280610dd224bc15a89c510e21174031c1d30a620744031856080c30ad44e285b1125e11740e98039007e14c42b0843508ae260c03083d688bb26844d688d8856b1a6c43885070d8a490437285d50bae286c18085cb13ca24bc2d88871007e14bc0e88561134228544c1824100c31f3c8cb91f511b1017e3e5857f07be00fc02f8a2103a62824439869b056a175c22e89c90a0e1b149a1852f0dca241403085610602269449a8a15052a261c296878f0481117634d82b50b6211744d28845102a46e48f789e288bb1a6c15a861d0b6224d422e87cf232e47d446e42b58ace24d435f924113924a44376803d00760b9417c89050d2a0a5415a87890e5a11c44f1452d807a00ec17282f9120a1a5415a445da3ce278c41e8986889f0a148d3406388b6172a030c69b0a0e1b1437086e50baa175c180806100ae11744e340618a0e55a40e8807a80bf0f7c2bf87cb0f1a227c35b853700be0184031803f0a5a1d7c4b489970c3a467443187ff107e16c4080844f0fbe1fb427e850f06ba436a41fc6b70ebe476c4b4475f932e467441f898c8a5b1f2c1ef857f0f1a227c28786b723ce1d7c460852d0fe625b48db89b88a5b479c3af88c10b62175446189b910da14b492d85cb08bb279422e48c38c761adc8ce8863107e20644b685950a5a0d8446f48c1807a00fc4d5852d0fe641942c290de8ebf1d7c48a89d72c36218c43088190f16230437485b123ea231a460c03d00760b9417c88c311d91d7e238875f0d6e1bb448588c111ca1a5414a932910c246744bd48c185f21ba42d8897b2c36218c40c91f51181227e35b8993123a143c47a88631032227c34a88ef05f21ba42d891f51199227e35b891d0a1e23d442f91b910c2227c1b0853113a2143c46f89b324ca4ae44b9478d8f9615fc1ef878d11a6274244fc63b0d6e00f401d878b232e16542d886e905ca0be444f88ee91a7234c48e86ed11f223bc34a88e891f3234c35b82f9268626cc238928f11eb46744fc48e9852a23a44d984712656218493c48e98c761adc01e803b24b61fcc17285b1056a48242ca48d386c20da44d9852f11bd1e361ef863b0d6e1f2c01c803f0f1a0da493c88630fa220642ca85b111a6476c48586232b61234e1ef87cb0f1a0da431d86b724f2218c40c85950b6221843c587db135a234c464803d0076143c8ed86e905ca0be447288c38d2a227a40bc695253d1e36287878c8fcf0a1493b478d8f1a205c17c86e9122216c43f38863103247d446148178f1a26e43c688e90fce217c38f8947110d1f9e35b96108f1b141c36293430d361b9417286e10b621e3430e863b239e218c5ac87ff0d2a193c21c929311c91e3631d86b70dda159c01e803b124e23e434a8295056a1e343c488190e5a1654237836128051f2e2bf83df13fe1f9c51689bf225e289c949897f0c4623d4a1d87ca8fcf15fc4ff83df225e289c3f3899d23ce25fc4ed875f8c460ef4238875f10791f9e35e863d06d223f44bf852523b6276c2d88471077e205c3f3843509d2074c2b148fda25e289c4bb87cf0fa2465c42a88450b62229cb0c805d11f925de3118a0e91eb276c41ec039007e4dba2bfc3df225e15fc51788d9107a218c40c892f2b06286a44fc295056915fe01e803f2a7d0f7e4ea889f0afe02dc1ef8a19062a1a9447a457f807200ec2bf85eb0bd202dc0b781910eba477c89c85230d2f199c187457f8afe196401c803f0d2e25dc1de83dd0ebf4b3c3e5469787be286438485290ebe27cc34b832111e91d7e01c803f178d15fe1ef8a19007200f401f803b166a06443af88110fa215fc9b789f312ee1c242948bc786ba44841338f0e966b05bc05b48d18c42493c91a88d0960b1fc48d04a0f807200fcad84921807200fc311936e91a300f401f86930afd0f7e05b8a0f0c3a24841ef88d092430c6444f48d191a21c544904a49801e000c06b9315018928c615493fa91c7085c10c808b00660e123ecc6bd06d218f41df84710fb2) (ReplayFast.packedGroup 6 0x39b67289022993332648264e6b9f5641340bd900c9cbf2474725817b1f4d285e50b8f929cbb174c0464e519f2605ec7fa4e4ba29a408a301c1431bdd162e301858a9c9339247258f0702fa3ff2725c17f1c95091e728824702fa3b526f5cdeb1cba3b6c0be8f749cbb05ec0c38ee89bd73f9c77981811bd52dd64e98b75068d396e50682d09cb34f342174e5796ee111c5bf4def85b600426cdc04b1b3537966f28def20aa08a48414e55857a378a6fecdfd207d326692c8f7702fa3b72419c16506051ef641987bd19323b8c7b74e51848e3dc2718c22b11fd35e618a831b17c934f604593e88a872f7c69e861d0a861bfa6bacfe31af60fe6b288d7502f635e215fc3f9057e38c2725c18b1dd539268178ef5030a3fa2722ce4522e12d3652e8ae3062e2a2a59ccaff15260c5c532459da8e61672598c3c32b2d1f665988b39169a1f645a14e43829a45ea13ac5fd0c1e09d271ec6a70ada125471e858e9c83095413286169c7b057c08493bd07f138eea0380bc9c6f3e640bd8ff89b9b17ecb094d9f9b3e37324b6c93512da10fc54c4e35a9224f8a134c3a70711095e12b826886bf0eb41af4e3182be4a9204fc09b013d0ffe31783fe9c5f15942b38d56977718d49d449df93be16fc5dd4347806a13941a341fdaa3a1a9c0fe427984f21b32716cd9d22ea4fb2712c1492969355630e94431c352f7e5ef95ab1aa9285e0a38a169c371a54b114e19809e01340248f409c2300ec01f80391db1378ea8e93bf1bc536b66d68e109b37013c6cd4e1787220e5c7e84dcd9b9a3da40a18f7c9c27086c10b8d089bcb37bc6f24dad81be36b2708cdad01c6036c7794d53807600f401c8ed28b8f17042e385b91aa526be33789ae9c0f02546ca4dff807e00f47dd4dfda04219348254dfb88820b5a6ecc04b1bb137e62f085d9047a57b21c3c42b07920e1a6d7c0df1b5d37de2bb8dae9b7703840698f509b3f051c6dd47b98282585c0e1457781c6367a059c39b0aee1ee40594def845a08941158de120b537ae7c08491207d37a604880392445379e067846d1b5937966f08ddc9bc715cc3444de1a2aa34226eec227045e415a3dfc03d0aee0e6c3df4dd9809a01247934dd38096374a3dcc7b90e65374e0248f248edb27cc3b64dcf81ba038477b4d3d9a7a2b826dcc0e11b7137360a48147027e3eca6e5ce671cc61a226e3cf291e9a3d1479d8f4707364f2a4d5c05113550bc616d82f09b8b371487c839521c537161cf839121d5370e35582fb0dcd36b66d680d901c23bf26d6ceef01ba4072617cdad1e62034477749a1985e26826e0cfb11fae3cb4a978fd49b7705340a08f6a9b73034c7af4dafa71e4e2c7a44d3d8b6e34f26d6c0d901a63b126d5c4710d8212e26d4c3b50a3124de30e868d126d369e31a81011372502a1d7c3af0682146c2e783849b470a7414f8a0d06fe0d1a6d0c2db29c11d2e11581490e960bd26cfc0d51e650fae1f594f08747015c1d1808c9b3b051c0e14d9b80923caa6ccc0d501b63b0a39cc7392a15365e07d81329b2b031439b8e789b1f3ebc6c08fe080d7013c0354d8981de11b209dc6e70a26140c09d4d878c52161e34d8586801b051c9f68a170e9200343dd834a9b0b051c0bd951527d9360628c84ab0f6f20a49bc87b69aff0e9c26681590a3135f601f92c69aef12cc4db4277872e09da6b9c5fd0c1a0ff26a7c4072a5e50041bd4d3f81ba1c6c91c87370e66542c21b80ae85831aac16086889a13342469f822d043e41b269fcd0920ce088c8414d09844208bc1159068998341bc10f9084997f076c8bb4cbba7b20d3a1c5c38b152932e611795da90671ef40c5883299371b1c27142ed85da0b840a286d49933060c0c28ed08f7b3bc43de401184f60042622cf4f080e4242617cf23080e3e9260fc227045641624d0cf971e463de47b68f8d02862682603c0c115f90f5e1a483d6978f0be45c14b7586a600d259ac693268d28b6429940e944f04dc0b34a1b88e24aac8f74a198a0e471a393c61f0ffe1f441ea87270c9d28560b080f306d5283e2db84ac941315b43148616940b44e48848299286d0af635582bc93ff4cb48eb401f80a2007a4fcc3ab27cd27ce0a5814f02a23df2406c6070c2210b22cec60d0c0a10b22c2c057075220321a1c1db0b3a01541d785852c86274c1a149e5846208dc460447982de11e24f1c6351221276e0b79191061d08560f0821493af05ec7d649d5852e0a645ba49d1811611b23afc2490ebd27160178128937f2bf469a875f1a2926e635d86b70d72301a4d9c5392009059e0e581669357039c04649a185b644b24cecf971f0a3de476f8f8d1eda05f42444997a05242ac29c90a6932718d4b1c498d8a0611ec362815729f250ac27185332405260e3d491c526912606400853c92ff015411b808c92f73eb40bd904e920b241442f91ce92f34b6c08049778fa246e439088708227044c34492d902f125ce9f590f692db111c21b8ab492d3061478f493595be2a7c21c8aae925f3c247ce81872061249e362942a8c2b18549af8c808c2b1854620843f187524767fa90050c9a404248ac03f007a00e477c491182de209216fc6bb05bd21b623886da859305bc436401b80360b240bc429597ce0a545c5490b8d8e15bc9ad829d28b9241688e91b90d2f05bcabe851f0bee1a5a47ec5e90cb2)) (q (ReplayFast.packedGroup 6 0x123494a852a9643132c20c95f08e1f1c3c7dc493d964241421a5c2bf06960c8c295434b9c620f3415f84ab1d4a2d5c262893d07ea124473f88291b8a3b643a8877506960cf487190eb0c9a424249ecb571d4a140c15f8e8d0a0214142488e7f127a36040cd8181123924f62558ea51cfe20a43a787651d1a24f47254f219052004c3aa4de986661b8a236ce4b1e8e10142364d09828e05347c742d7845208bc68482d720a90dee7908de91dfe4244847837b1e9d3c8679090eb21c20dec7b34de99c223bac1168de90002051c76f8fa31e460dee1bd809128020312000c0592472000438d873b0f8203141bd8f5a9bd301647d28f15105a3d740a38de896433c847d78b211ecd280e775822d01be013c708871b0e4a1f043ba8a0321bd3dde3b3893c94070cf49e8836e905b3e940c38f148e1f232c0258ef71f0a41448119039027e20a411680db1059177e0a0804b1f263bfc84e908f105203640c3839b0eaa177c3878a030546416411182d720d53dc606f8141079a44ec7bb8f211f5e061c7b84f7781be0504025913b07ce38441e6822d1eee3dec76f8fa307361c9438d92110e9e04c400780b09ef705040258829030e1d54a9a8f129eef037c0a0913b079a0f9c7bb8f711dbd3dde11680df028220a4501874f07361d948b88f129ee7099c82c4f7183863dae3b287670e9e4844a7d81309ed339d423180e90a6606f27a8c14103853d360a08f4981fe10a40984f2790524834a904d4381fe52225dbcd51190a2edc9078d4283c307841084445888a4c5a718c4c916ad37969848f268edb051c3b649d58de2578a14ac9d50529029605281789bbb18743f541c5830e07126cbc13f27fd16762ce8de49b1704fc6cb4bdf845637722bbc0df0aed07e62eb81f88143014405042d98cce0b620ffc63903fd01f61d8807c96ab14ccb264a1d80764bf20d6c0d903591b5e31986d68f871b1c50e45ab99ce10e465e449782fa362a236d03d0f8640e215fc325057d0fc620293591c6a38c479042bf96aa0fc424b8eb51d660afa1f8c32907e20a2c8268f4917bd0fc6194846d0a023624145850501de4f84299847b265e129c2d5808d043619b41f883cd135e3d440de84cd1f5600ec7a64f5184b610527a6cfab215a42647b190e721ba052406a94f498af3e9c853906118ae36727a4c0df01c2424a236c46d092e3ad475982bf16ab131c88047318c0e1844219446d86520a2c2368dad17bd11b614585010e6211b40678bde8e63326428185010a0a11ec1e68b551e9214cc39881b50afa17646c7ce351b1d3d267a387309103408c77f8f9302423fd2398cc2f201a41347d590ad1e3a5484398888092530ec439fc0f308d50a2e0d99100818f0354063873f05150d6e0e1835b0eca08ac39b8f0312523d4a2efcfc70bbe3e4a7a3c0e91285044e37a8321022537963068605085d37866f08de49e8b14cc2154f418006522279bd2112be93bd68118f3901aa004276cd0e11db2423a0bbc09502ed38c69d68f669bfb3e5c7d18e311f4926ee81490231f7240f481c822b1375355e79b93ad1de92f7e7d5904d1cd638b48064b5b8cee19d476a4b57a1ee4f5484d4b558d4e50124efc8b510ee030443e45bd8b7a22ea3bbc7771bf9216e5ef89df0b7e16cc42d8d6716b6172405b49df96ae16dc4ef8b55016e17246ab4b5790b6357464685c916ad3cee8ce91a3142525462b8856f0c1a18144a84f1795c6187478b4f33a8c606f2798d0c5201205fc8244f2ba112432c32690bc9e5305340a08fc89e373c6c804817d20913b1e06980d91d8d3c9e1188219053a0b3a3bbc777217605fc80147778eee05fc863864d210d1dde7f9864d201507e60fc87769ce740747398f909e4b502c3294f1795ca290c5718a8b0b922972788c02b03be211a787d04d1e3a05f48064f0d813604140bc4f09876a516c2ec4f0785f20ce2780cc85062a2eda774c0d701c63d3a750cee91d4137de292855e83df2dd40f78df69d030ec474040dd81b6037484a489b913640ca772cee51c953abe8bf89f593ea3abc7bc4efd9dc2061c7b64ef98c3a187c5534d99844e08848294c2f9b3230ba779c18b03123b7a778c55108c53bbe0a381411ed93bae1cd839521a120ce0a3814d1f2d121e8068fab03023c72200c605090e100211fc23f10653ba67eb907705b6429a772ce8d030e39fa771c0d301b23b2a200c689090a100276ec1871dfd00468118f391db63ee4008901a9db740a47dc82db20353b6632690d69daf05ec0c48ffe9dab18bc12d86169ce304fc0a48fca848f091c7bd4e5f9c96247472f817b1ce13b4e60f8cc084ef09dc8354d9981be36621ffc3c30c5e0ffc24683fc9da306040c18f0a9d8b18bc139499d933a3b0e0bd8eaf830e3bb2754cf211f5e414409090109d4f05040a68fca9d4b3f847e3864d1fad37de31785fb849e09c2200c5fb080136be6d78df69d43425483b90a71fae3d7c06a814300213a7617c82ce9d3708848394e99954e10e455c4e93a94a2772748d04d219205fc8064e8f892e0afa746ceff1e42193478b4e8980ee01cc28c4e7f9cfe3e4a740c8e50a3139fe7d7864d1f4d39f687990990c9a440a73cd599213939d61d8846c84ef01347088eff211e42147c98ff5044209da739ce2d1fe101fe073807e9ce33e4c3268fae9cdf410c7d3817b2009) (ReplayFast.packedGroup 6 0x3cd2472c8e52c8a27441814a6f8d3e19ec8944a03a49a29a24fbcc4b17e2332a308ca950c222bfa4faca4d161a2c9a4ebc7f111da30e24d0cfb7207612cc822483b8de620ea4cec63510491fee07b8d4a85fb3ca43fd8fb685f70bf417d493d849e00d2485c0d31c0d23f68dd944c9103318c643944d18dd10062008c8490671d045ba482d95f22a446038a7a8f4b02e45ba470f818229ca381cd4118fa030460d4611a3522c0a201cc871772308c6a2840316a510062008d508bf7352c64080c11839163e572854394ea030454544cf999210dc67742a19e4609ec7c641dd854207742fd41ef878e07ba266cf2d04f63f12261c22d045642ba236cd3726fe34ea201c2e90f4910060608c2087f332745e488c516c10fb6028805708550dfe37f88fd0df90dee62e8bff226e2cca1b7cc8516a244dc6104351a49e18844a9885485f70bec046434ba37646f437e433fa21244aa15fcbb716a10af62998462856f17ac9644277acda27da123c249008508262368f9681430284827407f80a201fa0cecf631fba40349cf904c81ef03dc2d5843f1959044e30e8c24821713348bf40a19f5a061c78f4001864e000494682bf000219dc0858e050762124489d819d000a15b42b7866f062613a408980a11d7e364419f839b0412150c6f48e28841337c49f98dd4814338141d8913b091a181430684ab0992391c050937708660f344948e631d7e38a46ea8e95028e280a089c001021638141d882bf227606742b6856f062613a4281849102220fe42a192d4822315b42b78e3525a9042e15f8001091a19bc2fe856f0a063c22000c329000103de22385aa81670e4479040018002140c05982bf0226123c246811102161b1c07b410b857e02cc28180010226123c246811108f60ed489d84910956042a088d3af010609ac133858f26ad042e247848d01360f3408881792b7e372c07c810b1b9237cc7518e2b1d16037ca44804b02820e5c3a887550eea47ac1a8821b0aea4d5a089c20901660ed415f8503091a123c0898df90a55044e10482bf08f60004363852b091e044a104c2bf091a123c00080b30a0603dc36382090806091c31795f0848f17fc30883fc84130afc0598503091e123407b83ed00021b1c0d581b329d2166c75e95f081ef17643138f08819f0dfca744001819e0afc05985030002123424783b52276124425583230a560c946cf80f71f72408c7c290292072410c0258401007608ac1cb80e3253103de77784ab079a0fdc1f28f0901ee13140dd8d9b1b5e091c3b281c3038e39447378dfd089605ec104822b1fed091e77787370e9e3704098882901fe3de207bc1bd25da458a067c2bf0166140c000848d076a44ec6bf80f7095606d406740f781660afc28180011afe13241da913b092206d42158409099a029e55d8ab7150a0304537400181660ed415f85030922000428280a71fd63e147dc91fb1b01029e15f848d000202cc2818247098e09dc05985030002091c15f848d0a0a0ed424881bb185e0adc7b480f7014e25fc4ce4247876a0afc248848d0a0a0c9412380df056e3da426680a79b3e12ac05381c306961d943a7837b07a63f4c6c08fa2856f0f34053899d046e08c48909356800302cc15f85030922133c6bf848d04ee00048118feb207a3e148148ef7207247ec07e804f029208ac06d838f2969000605984cf0a060afc24682770001091e24882470e063fd47c98de71c5909de9e493b505860adc8b085ff26b500061da82bf092205642468e11091e35fc26484c300a612ac0da8c2f04ee0af438780f712fe023470c821b047a20cc204836f105a00046f542bd879a20cc6fe8ec3057909de0da8c2f02b2123c2468d7f0992130c1da8491048e3424381870f01ee39cc4bf82768e1f39d423188db0e622d54323890a8e070f3444044cd93ae403a222c0e91ce900061c8800086df20cc6a98c2f18ae111415e435b867a0e3c1b742bd9066426c15e828706b50af6708805903864c5c3b39211057a0e3c7ad84cd1e25177e1c89316857b40047d295211e29077615e81dc8b4f08ac66044cd9e6e1d9a236c1871e050fc676e8f92819f3ce48218feb2072353c81e40a79b3e12ac05390231dee036c06740a7814e3f1c77f8ff501b23d32053c0df014e0fc40e140a781be3db47d880a71dc11006414813101fe3dba1f8c7650e9e20a40988f6b01fe3b3a1bdcedf10523b821a5cdad1fae410c7a6900483c326840bd8fb11fee3cbc6f78fee819f3e1477b8feb1e4e3ee2059c329057e140c1a580b31c6214ac38186f508c614cc73a80e90106123423d848f076244ec06784cf1afe3954ab08270819f0afc1a580b30a561c0c37a8463080a39d407480cf091a123c1d88491227612ac7b48b2106f61c3a059c2bf091a141423d848f0a060d2c1d8849122760c4c25583cd23b614a41f8846b27a6033c23686c703c21c3c2008ee11fc23f4c6f98efd016639547de4401876244ec2ef41e18d8e35fc2d395730c0e0784200446d86960c4c15f85030a0a12348ed8529079a0ec4248913b086a13a4255846d03560ec4248913b1b1e1c3a236cea913ea150a1f8c3cd0762124489d843509d212ac202935908da30bc1f8893d0a860dec2668ea488db0f341d884912276106c23689f50352363e6c78ea59dfa177e7b885de93eb3aa44fa8e349c63))))) (q (q (q (q (ReplayFast.packedGroup 6 0x422ebd25f204510be6318c4124ca31ba1f8c69906ab0d541f88c8118de318c5ed86350d72586cb13919f231a1a4c6208b4d224631f21f8c3190227314c1f8816f1a46044c5a143f198a60fc421745d38c1e57c22d5c5e50dfd12c60d9807e885f18d467b8d050c3a470a1f8c6b90c6a20943868b1f1a450fb67118dd1030e36321c3c36f01410c2e4bd900e82174dd488f88ee81930fc4811409f96d6432203fc09f064e0cac34c83050a26144434e810b01920c2c1c38f33135601fc11c941c870f577c3de430b912e2772064cb4d019109a68198ed71f3e091624890c882171444289809f064e0cac34c86cb060a05a40d781ab07da042c1518351048a0c644a289dc848b40cc8518f591d4e034c0e387690f360bd4110822720ea08c482f410b8d322d340b4810a813f0c1404f86df06720c4c34c831f0193314c6a983550c3a032437f89b9109a44248ce91d90d723012085c3ed06aa314c064c61d06161bfc32d8661109a44248ce8b532502321a04fc09f0d320c1493580c9021612441228f3115ca017441c42459e62354a085c0c9013e144434c83051e0e2d346a98c530f7a3a4489d8e5e8193027c13485110a261a64182832524ea1b0c0858f3309220144064808d063e354c094802f04323c3c133824482170c4c18f8c531aa6397c735913b0215027e04f836f8922440204fc699060a027c7838b4d035e06ac81980592116433c7cf8eef219208b401d848d1bda0e6c85a409f82d20fb434e851104d20dbc04f830501410dbe1929275035e2abc215435186de354204fc4cf07de4cbc04f84a686171bfc426910922720c2c6438c8123b22f6a134c2690d320c1421a83b108c64f847a391db18360d44799810a86a31a6460d84e906a20ce47838b4d22ae24ba1a8c69918360d54189832518a649d4496861d0d5a1b0c25887d91366339c6a08e2f06a23492134c69904d20c9417c8b4d0b5509a634c8305085e09a4b1e838706710fee48e8e4b02fa3a321c3c3fb063e354c2488f1a84d310bc18281af06720c7ca2b82690d8649d2134cd9f1b5e384c13483871b3639fc725803b038e37148f645ab9e56314a217c699060a06aca31833907f70c4c18f8d531cbe340c6a58b4f176a3204671948124f10fb65728a4314ea44dc5454305865a0c121c3cd031a9630745a78ce3135a3582182c32f034e068c0b184e9060a2b849eb8d3d1d124f949e18da9074e288c19485aa860b1a6419481cf033e06640d381a302c60e1c21a83b12aa624a4182897f07da18bc1fd8b4d1452448c398956122be17721fdc5b10ba6175c60d83550632320430e83191b4e321a1f6cf5721423f34844860320e10c1693a91db0d86306c8668b4d078e27646f2941d024a56540fb8a29011a18c44f78945139e0c1498643878d320ca40e781a70346058c28883fb07da288c300852b0c0e39f42e9823d070e5564217460795be340c6a58d4919024cec68f46018c0210ac4a883c3085e181c30593db0dba00b4423929b19a50fee1fd852b218a43c430a89350632582a1fdc5111a02023466985d3047a09a467282cd059e124424a8125053a1e941fd4ce5969a4332669d1db16ae306c6a48c81183a347c14c930c8c630f0c2198b750c6226c44f88825139d180e06a86029367321464389b318dd314e6a58adf1a0632045a786b92262347a557c89529ed16ae55787070e1216aa557cae108122abc6698ce718a6338c67286b32c5e0c6434695fa9a03015c204899093b31aac168867b0dc516ae68085ab1a962b7c6818c8113b2347a680cd4115b6340468e8c7d13b358bc48845aba31616fc2d590f4868f27641a344b18c6a12c4386944b0e461a4c68e4bdf876244ea16bcbdf05ae416c1129082983749ac41c8ae4963f18749bd49b99a4a05bc64349b39372463211ac2352c7d268677180d11e7125ce1d494e312fd0b5e11682d6918f00141a48d7281030224040846a8eef26cc7f5473992e6413a210c0910e710676759819d22010bf618c90c8833b50940dd81b90366067429a840505fa3ff4860902f1eaa053c06981c724324e3217ec535036606745a682fd1c920d5418c8c63190e2f6c58f8c6f25ce2704570817f05f238847db89a1204e3204463842308420b6c720901913ca1dda1aac4b11aa10bf6202926b15ca2afc5458acd1b02290c35c937515c2270442f82f902e646e441c82fd24ca4bec9508a9f18364cbc14f829d01720d526c0cae315ca2afc9738acc969b2d347808b4d06320c6c5bf4d7f8632044a258cd231a0a3214610816f096120e65718abf151629d456f8acd15b611c435c82992c361594349883897db310465e80c117d9163e2c78ae09aaf1acc6834d539e2e2b7a6a7c317022527464e8901f1e6a40947da8603202d067688081b9033931fe06982a918fd34260608a36833b0674880428ba5ce2aca0cec8430a6a231c0dd84050516067487d8fdd0966439a60dcd571836070c3b392111b2a02bc7644cc1a2520bdc33d8dc2992b1a74603925498af03647224c1b81b2034c7644c078cf2127a5f8d0c9176f41340c58f1c96d741340c48faa96c31ae435d8a7096a30c5462e4b33a49a2e2c18c8bd0964335e45b54b0da616298c57d831715212c265848c94899f03bc9d74085810a478207bc0f7099d27464e880df01a63d2a4e8d01f01aa) (ReplayFast.packedGroup 6 0x2ecc17c86e90b62211440a911d0bd9046614c83190c3a1fa44f386950bf2386c42a88530fa220643ff878b1926211469485b10b7616e48ed86e9196e0b944ed81190565181e18c8ce108e205bca0d8331109a477c29185f710263002183c607060e33b43208c9d1a6658744204307821e181c183437b8492443a183cbbb060e3174abd8c78860f2eec35c870d10c6217c40c91b90c160c541bd88411a5a2ec40308c93060d0dee66f816f06f5182e35c870d10be46e443188190fb6182c4208d2d06d2018464988c90b62349c8ed8cb48c171ae4386885f2372337c238816f0a4617dc97b8bfe8c0f1ae40878607016e182c63a8c590c7711c4afb460b8c7646ac431885f0fb620648dc860b06d247bc03088c9192616c461f91db18e1182e8d5885f0e3e251c6288b7909d64bd461d912318a9181e08786070c160c642548d2b182626b45a2460b863212a466e460786322eec4888607163e49e2303c3190c162fda087c07f021e181a4f8c6370872255c120834f0819181e4f88c6d19fe346c18c8d150c0e336c1df816f263527c64f88cfd18d62c84aa48d16964333643208c6b181a1aec386885f223a49fc4d98ba693e327c467c8c6719aa0c641a549f18c3a145c63091bf189d145e18c85170696300c4f7c6bb13e1145e18c8bf519a21aec0b7851691df31945fa410f821e01fa3fad2ef19e1145e30e8635233a512c42f865b248914560fd87f4821f14540878c3919ea32945b482491a760c449008840821f14540878c5f193e145c30e89b31642328a28bcb8b063618744f78c5e821f1454477810f13660a64598930d1a71043e28a88ef021e145c598c68d06324dc44bdc2990d820c644268a29227217b638a8b4a8a2f2f3c5b385f915f112be5e78e1b15f1043e18c86c30ade1a742878b830dc20c0419285cf1d0a430c2f6810f095e3f3a28ac51712f6145462e8b13966249e228acb1305460a6423c80c103a634dc4f0965d0a292d660bf904e96270a6423c86b9141f2ec447a8b4892f725ec8d78b1312f646bc35c870d10be46e45ac897b136659945074b138d721c3442f91b90e3e2c4c5accc5923de31d2589c94716f247bc5be497b8d7203044bd8b4f15f226ce3618bc692f70a6435c8319169e58d49d386951615145e28b8be517fe26cc93c45178d722c4c5f08bd512f6467228ac6ab26721454783851713b92c4e18c86b9169e2c4c8988c12969f0c6430e919d184a2d0e42f871f11792cc642f91b923de31e2590c68d288e31ea557c5b10882324254fc5b10b7e476c6944a47869234a4521c5b1088128a642691df10a61bb423895b6941f316c93c885f237247bc63b49f185320c6450295772c9127be3f48c7a93b718741dc84390c120f6c0558786939f2f3447a8b649367217c8dc8841182d26ae3468d35251247ba4bdc85f237247bc5ec492fa89a304a477c319186624bc60c45ed852a1b044778b8b0bda3242477c6c1063226ac0b7897b0d2a23bc2fa85e928a925ee5e0869312f526ae5d98d290bdb159431085ec92f72464927495186360c645bc493586360c645be463197323384628831b0c6124be30e941b0fd2213460091092c35202e18c8b208ef71dec40594e685270a4c2bd43f1a272477c34b83f08f971f2cae0458f8df621348ef816f0a42147c2fb86672b9911ce2b4847324350fc65a18715181d01fe03f83f10d32163a1f8c07f07e124a62fa8522923b1b042f648ef8d2a0c6c37d85ed109a17ccadc446988d2473a3f0c6950fc1162e23e9300885f190c8c6435386a6162a089c64309d501fe03f8113190e320434c8ae1093a217c8dc927b085d1aa697d84990d511ff60b789db0be220921ffc2970d2217d2089c3ff15c2044c03f88ef1a0e26e46928471123a2ee41908709197a56a43fe8b711846461c5a9491d862a0a5c34885f52c9e49ec65e45f58de617d2477c3ff15c203042fd8c0f13c63012420c16f1a411986238964e87ff1a6403f4355940a213203fc07f06aa3544643831907fe35146a58d510c3a2d4cac288ef177235046118b530e2a21043d343ff9aa2352c30e8c8706322d4cac28bb911de35043308ae10d1a0ffcb1148efa49e0ffe426913907fd22062fd8ae0908f0a5c50748398d1a2d6424e47d98b6227fa36ec85f0db31c7c34dc3192835198635586c325d118c634a8c648c172814303c84d283512c6361869b2865044e3578d5680ff44bc03f8ae11b0201fc57084b1022626e4303411398a6044c24e8c6f0e463212303cd071aa234949b88471148d12c603f8ae108021a3418c888087ff1c54611407f8d3201fc1f8cae5157e2b8c56f961b10be1c7c31a8a8b2a76297456684eb153e448c60d407f8d3201fa182c6c10532486a03fc3ff07e2341c258807f060a181c64c84950c162cc429a460b89620ffc18283f11a0e181c64c8d51190e0c641738cbd1c9234944dc929f1c061a543498e8f1772350436c805c8c0f14442898d510c0e02a46a88c87063232f473581171a4a26e49b6926487ff0fc46a8807f0c1614ac64383190a22144c68389f10a6a26e469283ff08e2116428f808d238a07e442b924f1a81182e1f88d510a22144c683852b0c0f321c18c89f1017626e4692808d08e207e428f8d41238a215c92744979c3e125c7004601a95238520f0cf9f206605ec7ff401183c2)) (q (ReplayFast.packedGroup 6 0x1ae4368891124ca312a368ca0f18f11a6e34a8bbe8bf344242fc43d796f635fc583410b8a6e042c98583192c36234c5bb8e5710c6219434987d10ffe1c845c08a450a7e18a42d8818b07ae161a085c6b908ba2e140858b0a852b1a6459982950d1731b468d8ba919fe2d0468a82490c3a0a5c34a816f2b9917d62fa94748be72ccc5948b6916962c3c5b1941b02de11c441f82970d2a246214acb33052a1a6c368861d283621348ef91390d1617b40b784710a3a2e2c5f385f312391b4664f8d3516c630cc38a816f22851a6e6528d3b02de32944368d3a8d17477c89c94750bdb31ec2f68c188ccb032c1e3427f88b202ec13f42b7a28647141878857056d11be237870c8cc746e4ad446618d224b0a32ec5510b7511be35c846e8c971a3434a8ba48bf333fc2fc8b368c7b0874903460b8d1a503a303d44d0d2a2e344c984ea8bf3475c60145cd8c6a18744a39539175d16eeaf994571e1d156e2d885bf23b6324228bc0c1182511e6331964e808701fc8c2804288df1abc35d8c0a85ff05bc1de810f2b110a4e59689111655043e32b84408087010c149807f021e329417f8b2687bb27fc5f242ff8a62074c17f84c118950bfe635811318f10bee8198f0b02fa3ffa0b6c6ab02d90a6e78e90c9031a3eaa149c07f021e010c149853103a61302149c2fb05260d945b44293852609241ee829b1a3630e417f83108537030414d43dda6c234ea186c16f1a36333c5e886b308e2198492683fe85ff1ea48e2816f23220f7217dc50f05fe0a6c14c830d04920bec0b783110f52471423791371a3511be23c83dd8cc2333a17dc2491a76278469682fb16ba018c10380bf0dd20a0c2d895c50ef90c3614c8b69167e11e45a442fb8532074c29889e11a5a018c37485b123ea1e5440a812b223a06f40b491888537303461c8b1503a2305a149cd171ae22d9469b81d182de270203dc68d0da1010e03d8043193e30cc68a83191a6a05bc23883310e2a2d8a0b6c2fb0dc9010e03d807f021e010c5948c6d00fe31ec2388be70d82259c0e9861d0a6205b4189831b171607441498ca3189a1a3422b91e70a4a503c648855b10a616fc96b429398f60ef418d8b8b0626259c30e81d119461a34a07878910aa214c0c287d107ba0d2497d8c91123e16fc14941d18c72074c298850f03a23c1c2b09197050a10d4af4416d80fe074c29884c1189a31b403f8c7b08e22f9c360896712ca25840e986ed0a62506c42a8853109a1f4440c87ff0fe2477cad4816d02d60744651868d05360c3490d8295063e4332186c5691c4e1c644b588352a11074628782ff00c61ba499f80b6808707445a08cff02de0c6430e82490c724a044288693008611bc68541d183a2074c298851709820c3228bc29906324d9c426897b23be44e432c87152c4a2d2a186cb2f196e092418641d183a614c460c8471183205bc18c941b109a477cad484c117e501ee087807f00f607445f08b2318ce1b040e985310c86319c63a870d0982217c95f8c4683a3074460480c115f22cec18c87150f4e20644de850f05fe018c374933f1a19074635c831903a2196c9d3933b1689074618c8c65125d01ee03f810f03a201ec28b8bd72cca31a228bc5170c6a1a4c3468c8d18ee479c2dcc4eb1891145ea26962717b101ee287807b05fe02dc28b8bd71282018c37487d91635145e0e986350a621a8434985b90a2e2c722dccb591049145e5ec893518e256d44ff42ff8a1e1b0c3238b830ef2018a0e8c1d10c3a0c64612869b109a281458841d18632117203dc61d0a62074c2b081d1086a116ca0d88550ffe04042d886e900c60c0417f807b00a2006c0de44f18d5e1ae463444c188ae37da25ccd2f108e2eca257c319095e2f3c69c884d052e05bc89c960e895b1a34359829714524c8a237d1e719650b4e1698948861b0c64238816f06620c32221d427191d1106331865d0cca24a221ecb7301822f321b2cb1501822d92183cca901822fa208cc5ad23324dc2087c07f021e04641838d151a3631b44e489cb19b634445dd831906ca346467f816f0d3a143c30e83bf2836215442688110fa21ffc8ef852308de196421e8cb30a4a127c1a4835d2826342a21ec4390482193c1a485b10b66110468543658c3a1a342db86b12c4624dc42a885310321ffc3f885970b2a193cae486d1043e0d9422188d6860f0464087830719b2343c63591cf19fa104642f91b926910c1e08c810f060e319c62788bf18c10c1e28b8cf919aa343423493488233043c18381191ad233d45178ca51ade34ec1b4863d0d7a159c23883bf10821fe43fb87db10321f94208840b0e3a211425c84c10c9610f42dd957112a6275439d824d01850466183810f00fe04646778c9f063212b44d58af8895b327c18c8cef1ac60da431e86bd144228943658d3508e20efc8f78d4d14361fe43fb91c50fb620643f288570816211464184c1249e0e7c06b8223028a173208cc11918be0ace05b8c7b06d218748f787f90fb620644648c93108a511c6268c910b621a2c8e441198632046415984ad0c3a1fa43bd8d38895b18743f48d2e856718745dd86ed19d6269c4d28cf30d7a1a342db89370df6215442988190ffe1fc425685970b2a193cae486d1052e0a64110836701c613c4a7041198d96017c18c861d0c0e1fa469783190c3a1fa42878c190232) (ReplayFast.packedGroup 6 0x46fc5d0420b8226082c01b8b9d17a249e442f91b923de2ec2105c113006e010c10582b3056e23f45d6927910be1c7c97a88630ffe23f46ee85b123b62eaa15bc03702260acc5e5861d16661fa45d942b3973e2e6c4a8845c841700dc089804304160adc47e8537175a10fc15942b7972a082c02184370a6e0ace29a836484172e7c3038b988227044c159820b1a36560468b420b806e044c159804326462134884820b056e190423742b799ae127466a420b99b6082c659932310aa1ffc68a8d191bba16242d891db1a15082e99188570e4221543e8831b0c46082c3f08cfe856700dc02182b70566044c186927910be46e48f78d370d2249e443087f109da23b442f91b923de305a186c04319e233b427686912c36462c4308ce90fe246842d891db151e32aa15bc113056635c401b804319ea13b43488d3b23de275c3fb42b385661ae49a29322856700dc021811305661a549918853109a1fc48ef91ef1a7213b44768c1885671a5499188530fe233cc27688ed1801044e08982b30ef600dc021811326460acc4269109056e190438686bb0d5a215434a8c090ffe187418642b786361a544778c4e8567044c01b82b3056e2c4c35c88f5062a20445a442b798ba337c18a881085671a54991944d109a442493c863117ed044e01b8b330226346c6368cdb052e33fc0b782b72691044e5998113194a34ec14b847102de1b6a089c037008614dc29a83d116661a541eb83c105660fe469a81131ac10fe631b861d087e35543f485b11a5e476c2d98d2885670acc64f43d798be338467581138d7a044a1e8c5370a6a1a5459983c125d61e8437d884d23be44e41e891ef0bd90f4662f947719c10f0629b80f706c90c3634e830c86cb118c29590f0861b1fac9ae884e85ff4c2c5c28b0b16de1c548fc937085b311c448c429586362c3418a89f51af2328433080b685271a4447642478d5e1a445df41d18a2e31d20c0c43d171105ae2d584711199044e238829702de17d2085c365164d00de01b927b022600dc1e6810b008610140b5829303022e945d386af0c962efa0c0c2470d221abc5df8c6b11ea2cfa0b5c6b902d62be4586830d07f105ae35c86352c36217c8dc871f02d606040e892e712222e220e8cb7d0da20c642e641818d722e1c0c09119175d05aeb0d88650e42217c38f88610fe21f9431a86b9128e1b440c08471133a2444ace939909da446c3489601097a12ec0b5895b07820e4429e86d50286114416c4113806e49ec01b810b00862ccc34585f3022635bc57c8d35179612b464f41139666044c5c58bd1179e2ecc346861d0b1d044e599811303a21acc14a8d3b08e205bc1ff9474852b1a4499184ad10a62a7c58241d1895e35c2089cca3194a18742ad8734806f042c021803702260744149caf917461abc14a41d183a20a4c5d28ba1171e12a424e42938c6a0c5414986af11ea2cac59b84a902a90a4e67d8cb1167a187c17f41d189e2318461e84a92339044e149811307a22eb40e88b0a87a31ae418a829711ea1ff45a2411398ea311c0898b22852714dc31a961b10ca1c8414983d109da446c5478e5712222e421e8cb8712222eba149d61b10c21fc431a86b907a213b434888ed151e2f4c47a829287a31ae41e888f512222d1a1e8c5b918ed0c3638e92e717590a5663388f51675091e57c8c691a2e353c59e4181939e328201bc10b008600dc0c08d19175233fc68a8cb318da2d043488315052e05bc1de861f049218e42209496830306045e78bb31796228c5ca4181852a0c540c08cb7199a11c40b786b307fe147a0c0c295052e0c54191862d0dea50e40c08b63049226fa0c0c295061a1a442768297062a0b9c29b84470c3e228c5a582490c72091c32383d71d024f9424684911cf6569c8598f991e0a0f440c0949687af0f5c85c424791461bcc69784b90b6e091a1ebcc1911ca0ba484f430d852e0c5469c875f16cd0a5663d8c9f189a228c6514247905e1e8a01bc10b008614dc599852b1d620a5401b8cff1a2a32cc6368b410c3a18e41234037852a14dc29580370be50a566528d71061a34ea01bc037179e2ecc9438b94806f14dc991884d052a12bc27684ad21f634d465b8e81006d0a5688491df28423132085c29502161a641eb8ba31a2633e418d87230e210f5e34c842f07ae2e9a217c699085e1c6434c842f06361874391869523b2163c5eb442f974233f4a0485f91099042e14a810b0d321ae42218b0d07f21c745d6842f1615110e34c84430dde2e245d8965713391bbeb0d885f0e3e1a6422e831925ea22f45c092eb23b602dc2d889ff1015110eb0d885f0e3e218c40c88610c6a1a6435c86ef128e1b442388911104a1a6459380b717ca560c22191f4904b4bac6478bc517c916ae2d5918c818f09ec0634811852e1ff23c4d09b20fe42c47b286031fbd042e34c810a8953218c42f897710c9042e14a8043021612a45868cf91a2632bc6338ba302de1f82254c4a917422e9c40f8b8e895312a43bdccfd0e332cfc6358315226512a6a048855109a215c3e891df22721c84254911910e230f2254cb3726a23182085c043052a1c6458684a90e3a042c5c2816f175912a669984a919391c7635c93230d2a2134a26910926ea2d1238cd61b10be46e438f871911a61174a048659126a0c649288b768e33586c42f91b90c6a))) (q (q (ReplayFast.packedGroup 6 0x161c02c8efd105204d47cb8fa905b608ac2788f8d0a3e3eba091c0370956020429b80c7035606bc00886f500b6044c05984df019230bc6cf88cb1ba6411c77a90290a3e08ac2789050816702cc089865d0101044e06381ab006e0044040805b035e14dc19c84ab04b609ac059955d099e115c1f1845f112a4f1407c84830226139c1c28d9f2132048c06f81c70eca1d3c0988fdc82473bd4715916682271b1c26b40b380220204a298036811f410c7c2903d1e723ee420480b280b706ac37a81af0a6e0ce42559159020a515c78691e507a20224043813d0a1207340bc84df0aba30bc42586750d8e101420c841327e2084424c808f04a21784504825700be378402d81c70ab61d943b587370f0a03146e3828d0b8e3d9a02dcdd913a2016c1cc85a3206d031e09181b502ae00dc040853700220ce427f855d0ac21494109847b1d5e096c133826b01de031c26e8113198d031e75788eb011e00ac0778e6d0a1611ec33586c7094a08641ef8ed3080a031c06f8593038e0a843b2817b0e6e031479740c79e72031c80d4123806e004404080b1816206f2089cdd71c1605ec71540b189fe479426f85610d8e13e2040c03700220ce404081ab0b4e4fc408981af0956048c00082ff0382132c0ee85bb0a56123c1e6862f016208c41d1861304e10776133936303ba3eac85682ab20c5077604d848f1d7a56fa0e0c47b27e2139c36382190f11048e23d93f10956137c2cd84e10cc2129433a86c70a560d741f383f307460f341fa85d91dca02c2089c037002202040d585a7035e4564a2b847b0112021c27086c7042e17848ac8087020a4fc40bc86d5093207f4295408180220ce401b925b06160c4c01b815708f606f404081070922132c377410789c21ab436384f90e722b8422182bf0bf6100c34895fc810300dc0ab836f09bd004601b925b037202046cf81b3037600dc299852f06720c4c7578e6b07e2096c133826b0a560cd41f2847b02ce14b405d8011098a513c394866d0c0d0046737847b1cda15dc7578e6b07ea0f9402c8d9f095600442e680550a020004046821b0b71020601b925b006e11ec0d985330a5e0ce418983f1098e044c31781071e1e126c04083ff03ba1b6c71540818c5e00dc23d81b9193602043388218810306ec61783cd037206cc78784991376070401b853308f6326c32484e30cee19d4297833909561ca404083e10252095c07c9121122a3b4c2ec85f8820f14cc089852f08f606e4091808727a604a44219471020e126c1f285cd097a13422e6c4e31936135e3248b5a824714cc08980bb04b614bc23d81bb037212ac38c84d722a6210ca38849b02464a9425ecea31d5a14e4715412384ce44844cb8c1f10860f9424c849b1b5e096c3178059011204f409185e3097a1c7439493b122ce372c7518ec10c9a1732394c9971dea3a8429c8f61212e3f6430190788e3b210c1f294710c92085c76a8ef51d4214e475644c7806e131c24886ef9d661bba38cc1131936138c32482170cea19dc9fe86d48df7059c280801a87a3515c26f889507a11bd6283925c8b4f140c92e40b19b3e30bc77a80c91dfa169c14687830f021d4c90894891052003c0588ede8ddf3ad47478e6a8dab3f7483e90ad2132180c7b145f99bb230bc77a85f929121d548f58eeb0daa43fa2fccfb102fa3b821f8cae10bf2213488483f126d6321a0eec4d709a204240ee46db9c1605f46c946d587260e6486846d1a00e05f478c40119b5e367c73680111cdd1af61178e9a861b03b418643c188f60f02345c69d289d0c3618695a68ce3077caf346618b364c120b3c50502cd042e0858b688c97055c4934631926a11b22c4c6af0d761622303d16711c517e65709371080117d62cd84a48be72d34599833f0c82449a04ec213094a19b404e453d969a2ccc19f853d23ba20022e8c42f2595173614687290f06000c9ce8dfe887b4c44381431596664e0c05b8315063210f20fec1fd0e8116e614687290f060e441cb8e170ea620a47d045ab82ae1ef22d1c3a1073640d219fc95116a20cfa2cdc66b0ce213822c4c6b7185115fe02587650ed21d3c7a0923889f703a40fc44f18d9e13ea25ec4f1097a43b41cd90d280bf15fc02f455b838e1da42ad92388b0f00ec01c800302623b322adc04d00963efc7e18fc10d9e485a28fc9730b42236a237c3d708dd13c61ce84f08a171db44f9850a8a2f556472c450d8fda519a22ac45520590f468f286c72caa0e140449158819f1b1c06743a384321b1c2d183d083f3106c18d40b58682146ca5281f903e60e8c05a80348977026c25d450ba04a05240a68f8289e30e5c1cf90d8897b0e641d090d489774fc44fd813902f112e6286850b011912be2e785868953174472e414b89523dfc0a5902c895b01340248f3e8953053c0a38f9a88df38dc8154455ac0e3fea228c2112ae61922221cae117722db40608b7e8883360c70a443780ea01cc181442f83b63c421ffc455118d0fe62cd864881ef03dc3fd43d787ae05fc0c48f7487af3f9c0c18f8085ff2f2417f8af887a315bcaf843c182ae12442704365873a016a19fc95117390c6e1d2846a861b09549fe42b7887e14fc401880123720cfa159d2dd130100de8978036841716dca0791a51bb9044e29b852b08c6210a01bc11304162e8c089803704162e5c5d48ba70c3a) (ReplayFast.packedGroup 6 0x46e4d7811b07da046c0d98d748237078c0f08bdf0235082617c80068237001c08d86770cde4b820f7c4911d65046e75d81e303de082408d84910366125a104c1e30dbe496a08dc1e1000e078c0f781250236167429a41fd859e07e611e894883df078c342856d0ade0b4c00341e38cee1a7c00341e183263aea0a2ce1d028a376a0eec04d0096377a0e6c005069259aa0e0c601295237d40c18dbc8353360c2208d7b030a37d20c9c5370a5e010a0c6c0b11d2106061d0957082cb2b844f585b513d904c60588bf0820f01dc03a93a481df1d5435140e7aafe4f6421840e5a6f2365a064c68d0415031e0a1814d1f7102d6368904681630c7c00340a189ca128a047c27b20dd0226079915281031ddc803403783c202240988f84806327dc667402f8106021ca43402b83020bea008c0b907864ff4216824f00ae00d2003c011065a001a008d12f002200dc281802a8023001c0158037047e13fc0088157005e00c40d48eae806300bc01881ab002100be01b80110272055c01793c506150046015808f0b7600440728081006e00bc003915708f60c94083408f802200ac2488081835e00bc1854011800e00bc0de9157064a027c003802b02ca00bc181823b2c8a0c940de9157091e004402f93af2a0255641fb86130ba50046003802f037a455c02f802b006e132c003802f037a455c255955d1b5e0044047405ba9ae0ebc46f402b800e00bc015805b22ae028202dc0370056016c0588eae80b700ac01b802f00b61b140c6405b80563abc0158031006e00bc00381572552057426f802906060cac121886b07f61ce44404031805e001c0de83250b5500ae018802f000e00dc02d85610aba03bcaae83ef244252942409507005606f4192832b026e08d41b587f3006e00bc0de8137000e0c0c045823b04de5564233862d0c520ddc2d4836101ce078202dc031005e00dc05a9507010206a402d4081816a541c01b8031010202d4a838031018e0fbc73540c7816a541c01b8031005e001c39c805b026e4b945708007006e04dc18182431cbe17ea05ac0c7005e001c01b86c5006202d44938053097502d618081bd064a04e4a6b8081016a237a063c037005e00c40038437018e03240a5d12f0669031e01b8007005e00c421b80c701934f7425d83251d21031e003802f018e0c941958daf225e00dc017800708f62b8401884ab0a562d34200805b0246052c09b81ab27ee1c0c181846f08aa12b4468821b06c9031e880873907de2392018c02f000e00dc0ab91572552057423d864b037a137c270803106060394a8386c7011649ec1c283250982041a040c47b0d1500be0d981a7225e00dc0178157010200dc01784d90992134c0db8157026e04e4029852f000e4fdc181828f047639ac295883303de513c12781e2810314bc7578e6b08f61a74281944f0a5500be01b85330a5e001c1958325005e1ef4748852b066a0fd4a6b80c7019100be01784911d2100be00392a9005e00c401b847b02ba14cc04086c50fe6138c4c683a9070a17fc309885d04dd020601b85330a5e001c18180c927a602020c6c0371e1e0f047574181830259047f5418182fe062c776417ba0523fdc0be8f0282cf0384a99413d827a059c13190a282cf0824814413da05206247cb40b18a5e055c0584115aaba017a089c837138e1ba2044ced703063faa02fc89b1de63bdc0c68f8480233eb40c490cc800f044c00880370112074c27f85610aba14940038a2700be028204ecee313423bda02fc0f509fe11eca528e93017a0a3c1328a0b08b60e941d5802b08a20272003c08903a6044c01b84ff0aba149c29280110ac203d429b925b0956055c8f2849909be045433a86c706c245bc1d2950311ce322402f841b037a01641938007020a4564aaa813d0c52039c81990a321861af48678ec709e1039e30c831510b64c2a044c011065e044c008832701120c2c0d5912f0226004401b809f051e0a440b3847b003614ac37d83590be902260088327006e496c23d811302ae039ca2b91590b36138404486c723064abc0bd873927ce476c0828f0d27e205e412893a282f72b845a6960881cf055c193803708f606f4073912f020f00dc0ab81bd1d22124426f810703f21ce45a6413182fe3de2089d12f02260cbc008412386ba1a9c2524113806e496c00880370a5e11ec2998327037206cc74880c9018e10d407a833522a6250c17d84e319362ccc31885f30d5a0a540bf88090301031e748808104d2124498583d7087e0cfa040c081018d03265a683f0818f2be498592710bf502069388b330c620cfc21f82b702fe4012008d12f0021016e23d859b289d004600883290332016c04080b39f5640340c190c8810300440e98329033e068c040805b039e06fc3c482310a5644841e6803708f601641368f11066a0fd42e882190a2e0b5c36384e109d214f47ac908b1f9e3e7c82f90b5219e035409f87be80b744bc040805b0022055c0d1832904da08c43c44081834e004202dc037002206fc08b925b039604a40e980a90102069c017847b02ae068c3c4805b04224b2c363857d27a60f0473e408195f24c2c0c9875d0ec621649b88c31193a28146b7401186720c8c008405b842e086404389c4802300dc2558011010214dc06381ab035e1bd402d8d9f022630bc05984df0192048c0e387650e9e)) (q (ReplayFast.packedGroup 6 0x12ac29b83bd124209a411f8235063205bcb2788490322063c32f847708ea0924125824d015620d40e387650ece1cdc38b8775018627c44d380c1121d08d6346940f109a442442a87ff103211ec30e80b70d8e13741b0849d08f6317c5f3823512ae2aba11fc52f288208fa134c68d281e214c3f888550ffe1874315893b0dae56b4ae4804d043e1124134423f8d1a503c42a8819000e046c11f816f2c762f9a0e4c52f08f6001c30e8279199a46fc6549441051a46640e44295994646fc62d428da8364bd418c92fb191909e6003811b047e05bc6514277954a046c58041e18d62078213ac6b70d42467432c866310bd09c6346940f10a61fc442a87ff095618744c48987195a510466286330b6e18ac49d95ad2b9222dc327426982a20d9212dc17d292908fe1de85212606471442b940f0d1a4bec6ae4183830608fc127cad30ac2286453d8afd0a622b1435d863b1569060e0c1823f049e14bc9a1864a849f3be493585610a62093c31a81f904ae2af454e8aad2c360ee421c886310be3a7c3e887db0ffe208c1ed840f04f2182212bd1bf02362a62127c6cb15962c0c5548ad91576499494284390ff21a4ca3190ef21ae3f5c3ed946d119108fe29b80072686010a11ac7d3046a317c35f9441016d08d63e98c5f28824d3405b421da5f62bba10bca89150613ac54341838d3a48f40fe86eb0cf214dc5c185610a6206cc34e86790dc216c4365869f0305084e5818aa915962b64501881714d1060e77c8325125a060c501871310c6217c3ff871f02023a64a048a550fa6295a0fec537008507e656b81ef954e13ac56441e3a8362134884919d2c361aec5f5811b18050786319961e83bb2f8447d8c46839b127455241c9893a473c8ec8c2883831abc6ad41a9a8362a8a0c1cf9f218640cc7ff922b2169059631a8641156905160be93ac815302a44d0413b81a21082032c14300c9046e8cf8893233904460248d3e820f1ad417640f18d0e368a03ec69d027500260048a4880cb088417840298a862b82002ceb3000a01943418677020e154c014807727ae069c6b64065a51a0014032807d01e1041e002917d0052041c02b805500a615bc7558df12cda35dc74a40f18052041c02b80530cee1a0c2b6856f1ada3a2447989c3136a26dc2da8eb680fb03c4002802100fa488408840f181e20012088c00500e601c403a80770162006c0d4407d80ca00a4002810700fa02c4088849103810446014810700ae014c2b6856f22fa51c44d88165178501960148005020e015c02a80530cee1a0c2b780651ada04442a888f30f8d0446302800500a2183402b806508661a0c33b8d6d0a6e36cca9e8043110901960148005020e015c02a85450a8e0194702811103ba3afc741825f0392517a088c54700520014083854500ca381402b805504ba0772032d17d0052041c02b80530ada15bc4de89fd142230b45e140059d76069c0a281e10236001424880290222520c57c4005828a046c0f094a1005200141a4856d022201920a2c183039a1a140038145059e097c0d981a8828b0784a5081cd04ea1cac0a24183834e07340c1860f0bfa528c19c4183839a0784014856d0ade17640cd8dd51c1201f40c18e8283c3046c0e681c180fa06cc0e041cd823602c403e41c99c52062c6c841459c523a0c0bf8e08823715b401495ba80fb524c014c0290bfa1c1403e811b01e315b42b7889d114222cc349862110f60b9c35f9346805300a4078807d0922046c342856d2cfe44a40a24029865200a20a2d2570af103c633786772cfe1b9203ec1c9005207340b1814501e60ec404680f10bfa19dc307866f00fa369437141c99d6603c40e681e1023619dc342856f0cde1b8c0e485b1059e1244a608a5114c228d44ff82e683c300a419b86df023600141a4856d1c0a2ba417c89011c7d073633786770dca0516014833701e2183c2fe968081e319dc33780f1039a1b8a078c1e100521b7c07881c91d6612440a241e19cd200a20e6c333005101a60398068805300a40e68b5e83bb00141a4856d0ade38fc13b41cd865600a6014833905f200a44809662839319dc2b6856f0cde07e437140659c7e2ba2014ceb30052124433b866f00ca07340f080650cee19bc37181c90051073603286770cde1b8c0e681dd0d3200141a4860d0bfa098c1fe852a83bb143c01441cd805201940e4c1450ada15bc0fc414582361b2c33b86830d0a19bc6e58dd51cee4d8c3a540658ade15c40148503129e1b7c0a2811b000a0d242b68e872cda38fc5734029ab463acc10980650052528433b860f0bfa19bc370845304e100a6910802905f24aa2032c21300ca51c433b866f0dc216c4a50811b0ada15bc9468ae315b62b743498adf0c6607242279662839319bc33b86e1258a161434188c309c601fa0a2c005069219dc341867d0ada19bc11d82c31bc50196ad180650cee15b42b7866f0dc236dc95a40658cde19dc37281cd03c614dc17c94a10d96001401f856f0ae6055c032814528ca07740e48e1d1c1a18f470741c982361b2c002803f0392487c3b487ed244a38e410e8e4c828b330c0a241e3800a0e5c1cc8e968237001c17c811b03c619dc342856d0ade19bc0fe86e28237078c0f7811b03c619dc342856d0ade19bc199800705a61b8a105c7250eea0d3a08dc11b03de078a0f0c4530dc5) (ReplayFast.packedGroup 6 0xc42a3806300b60e2a031cafb0c6a07ba022c0110062151c02283cd07de413c87e8f1f029e315a022c0110062151c031805b008a12ac29b8213105a46fc0539231030620e45528af314960ef41bd404580b610d4580868d15520ef45408a9708f614dc57e804504ae48c4363940f06922aec26e8855109a071c31b83610fa21f6c89c8a03081a351c38a86cc80b74cdc02d4063802200c42a3821d031e085c0318164842f2e0c37486c30b622d8410b8aa3158a2bc42349264843b2bf41458acb08e22aa41de8623152e1bc421a8537043a2aec9328ee70c6e3ae482790fd0ff2254c0a7883d247508765408a9700c62e0c37486c30b622bdc3198a4f03eb159c124914480b7496c3f9864b00c6016a022caa915fa2c0436b8af68023149402280310a8e10d429b8011000e010c9a1847b13ee08743fa83bd03ea05bc64e8ca10c3e1274431825b209d07d632085a5046a1fe436387db03e908d62c48b5d2365087629b8043000e4d0c918810b043a32840b782b8843b08d410e928285730ef46508af91aca187c2b39589021500460228ccf194a30e40088cf51ade05bc30f863716d209248c387a70f5217548e284788023001c29b8043268635c40b792311ade35a49098b68800b001400842b7800a0c3214ac0051c810a360028ed484ef0014ad34275800a0d0a138c0052c8509a60028414849b001415c416d800a4d6a086c00502190466002915c821300140844117800a185a087c0050d11011629280448187187408040ab8d8a05b2022c0310a8e10d429b8043008a02ac00393370186043c18c80c106962fa408b8bfa821f001c99b80c30d1a1abc827933102fe0464391919d18b1030e57c824d0c3a217c36c82948157001c99b80c3021e05bc0558c9e821f001c99b80c30d1a043ca07884d23be44e405583190f95045e346826881571a34a0788550fa211ec29b8c4d04ee0d24055410f993e332467793270632043c95d8b628187328c6668cf315f230dc18c816f0c460ef431b8299021e525c1248b66808b001c99b847b0a8e10d429b9441008a162408b868d018605bc99841178a8e11eca208007266e10d40228af904e205bc5928be3016e27fc2d885b32b9d030ea2080b7022e030c62341178d1a1b5c08b42718a8e11eca208007266e10d4022858915f22d3c6248275016d011623d9441008a328c0b7828c808b11eca2084050a6e1a34022827104d302ac134940e808b33246b18623077a0112146cca3199a359c61b83190c460ef414c959116cd09a642a834925bd093e0938a0a8063149401841d183a22be2126c61d237e47645fe424b8632163a10bc61d0c6a4674431885f0ffe1c7c32887e72835084e30e8623154500c68e3803083f31c3c56a41e394da0304552418390fa2a0c5498269016d00c601881830ac20a2c125838a831f0a340e481f88063471c01884990306084c0c78aa715ae2b242389251238a21942b086b92c2214c455c418f8062060c24c8213049a093c31a81e3042e0c5c0c78a5509d6296a109c24d0425095e346928b10aa1f4445a84ab04d2090457b9441157507260e0828d0392217c8ce416582ca095c2f4861d2b3a2b1212bd1bf04ae2ad20fcc63503f10a365698af915f64b9c562423f8d5e1aec53e41c98e3e46e411f9313039106a69b381a885172b2c5818aa915b24a1c580427995f2305463b86dd23b109de2558c9f189a25841348241016e510462f424d863e29ba125c531049609dc346824d0b5a217c38f928b0393072454e427783822b54563863b156d09365568aab250e2a62125cb0115522b649438aca847f2a9456a9265158d063e543831714b1060e29b91c7008500c60c1803115f2063c5698afb15fa4b9c8e38ac4831f060c0188af9031e4a0c6b7418f95f207440c78cc917de030462341d183a234d20c7c68d031d077664f91bf18b1063e945884d2272477c08b83190d2d045e64f81dd164501162b38b63193e18fc3804031822e060c3088117030614dc021847b031e00c42368537008614bc00383bd0216087411a86c7288213741b0823f02de011461c8bff0d5e4c3a022c0c119ea011497d8d5e847f32945f28c5d07b2475a11acc2b1ad108761de861f0ace16dc10e816f2b12484c61c421d87ba32920c7cd37199635c461a83bd0d7632840b792f8822f045c0c1818f039b2b5441c8ad8831f471c0c741c7800a1a34a0788550ffe11ec255861d0d5612940e389df014e46fc554826912ae1f4c57b8aef0b621b1c2c692970bfe0b020e3c68d281e2134884847b095651044ef81c704d2073455441c7893a2bda0c7c117030609dc0e481c70516063c5018a4f0cd22a020e4caa925ce2a6a0e3c18f05162b2c54084710d660a6448f821c831f2a1c9738a96822f045c0c1818f03231a34a07884d227244240c88319093a17b20c8c68d17b2589c63d418f800e34e460a8c77051a0c641aa4117800e1aac30e81830a6e010c297847b247a045c0e4868d281e215c3b080ab018608d418c816f0322063c01c80d9038e46fc18341c78d1a503c426913923be214c3f8898904e22fcc1df86b51026148c41a824b049a11dc23a9615038d08d662691bf1875030e346940f109a4424202849d04e102ae346940f10ae1d84426913923be214c3f888550ffe1f6c3e880070d5648f408b847b0a5e)))) (q (q (q (ReplayFast.packedGroup 6 0x4274847909712fe41ac16d912d080a4b44262909a8223044484783e72131044609782b881bb3d3c02c8eff007e0f34004804d0436020c161814d028a523c0d6840508760c6c84a403f80120134041808b0586037402c8f4f05e200fc2328417213500fe81180d3029a05a410d8083011642540db8111047610149c6873b247200ec01f90991f2612648474111a0463bfc2eb81108477408c05e802d070612ac11d82b79f8e136484d423b81a6053407f94890afe1d5494e93cb1ee6422a0dbc397036d037606e81a3204506de847839d2132123484b40dd80120b0c3ef90952a0e3bfc10d909b036e3f1c15b952c80130024017c2f1204500260a39091009e013410d814d00123bfc92f803901b200bc2ef9094805f022c041821b009a424406e81471fea002477f925f213200bc7a782c32a9a426a017c0d90072053411d802f212908ee1c88110805f013c1618465080a4e3439d923912c60e3c84b848d211d002684c804d029a06fc06e90910436022c161913b2a0e14ac84a8f4f005e0e446228008805f0374848804f009a086c04582c32276541c35290951b5e001c01783911c4a3e4a0a3c1b32135037684c9091009e013410d823b1dfe00e4160902303423f1c0a18147212a03741c8871b05ae1cdc7fa952f05cd051e02682c1204606847e3814304763bfc1e6909107ce423c0a380d105cf090c7a742d78336426a160c23b1dfe0f34848804d0436053406c82c1212a0f9c47f908e858342440278391035a16047fa87370582542c17b8f4e85830bdc622423b879a424402683ef07ea425484782c10476408a160d091009a06847e38143028e3ba4121c1a5213508ee0a680e1028f086c47f404d810e020c0459085139a08ec121906b213a0cb481182e705f60b5c84a82ff212201341e6909907ea423c73c833d069a1ed43e094eb080a458c622404da12a090c17d823b20b2020c0458087139a41ac84c821b01064ebc7fa804d029e051c176404d81c200f4026871b0e6e54bc16042ffa10a0cb481182d7212a038412182e705f608ec82c803d0106022c04389cd20d6013410d82ff0e4a1dbc84c8301275e3fd41818499142d0c0e84e90592ade423a180d0850476090c1739099213a0c041fa95988603421412182e705f608ec82c803d0106022c04389cd20d60134196902305ae4254070821b05fe1c943b794db0546001c98b42ff8282053c0a38fc7212e21bc7c942d785ce022c16182d685f74274161839f07364254997908e85cf421419690230476416401e80830116021c4e6906b009a090c84e8eff05ce426c0dc81b303763f1c7fa8f4f05f60e7c1d0839b072a425484b908f2122131415f42fb81b2086c041808b05861c6ca9681ad0e6e42541e6950b080a1192173d023029e051c84b82e71f250bde0d8909a85cf124484c4185830a0b9a178c1a721350bb684b84911f2504be0d08fc7025e03fc0cc8ff4825f06847e38087011603cc4bf906b05b608f482c8143043604bc3ab879f05de0a9c173c32921150b5e89d909885930a8c00341a18342426a161d09905ce0b0c7e3805309d20b2400842c3a1320b0c84a854721350b0e16b9097073a0bb47a782c3213214dc0088057212212cc95987ae85af0b5c84c42ed8586426402882d700210b9e84b82d78a8a426a169c02d068a38ea164c54921350b0e84d854921310b06a838f4e857f105c96842b98736427215bc39d07220e5c84b9091211e109426292d0851703ec9e582ab26a909e612189c684b705bc164878f0cbe199c8e2957d0bee17bc3d542578d7659a2127ca7f16062b2455c89ad15e900c60188562846b143427b41118122012406c80390222487a119c3b505ee023210ecf4305b63cb210bc0110ab906a611981a883fb099415b40e581ca20a20f1c05324d103de299852f03c6085c6738d25077e352c31b81fd06421c245728cbd01ee26e429087f90ffe255c3938d40842f03042978533042e303c5fc85fb0822127210bc52f0a8507f60038ae483c7078c29781fd15ca308c6928d5113724c720fec0c10a6614bc5fc80c10a5e16b46108c0f0a8607be18c872283c714bc34684010d2214cc29781e303de001c52e41ef8d1e195c32c87030c4a1c2c29485fb17da187c0f78ce71a4a2b941df863702de23a20f7c0c1181e46ec5fc41e3849214bc5a985f70be2195432c80c10e1a4ab460741cd818229420e3ca39149e071c0e4ca41149e28e451d944d147e072418b8a35146e0304a288a4a8393293c51d8a3918ca28da0e3ca4d0d32342452541c18d0e122c16841a9846223020c8c1c115961acc58040d784a224f2009c0d7080e004a0c7c68d257904562a28010815716c43e9405b83c62a0a008c5270021011608a8036802300440228ad7008a004401885370086001c02d846108be02ac236405b8a6e010c02280110062151c02d846c830757fc415406390362b42022c52500c6011400880310a8e016c0e68ad280c700c42a3804500b600440e880630062151c022805b0022064413c416587721f44a174063808a00440188547086a32dc69a806300b634e2031c6230d1a1b5c9458d2f10aa48c43e887ff19c2551c4ab8a470fa50116292804503fa004401881c9157a2b4c3e28ad3281206a452d831305f23c1c537824f0dd101160fe8ad90023149400880451606) (ReplayFast.packedGroup 6 0x20e44cf40cf8312078c0bb805100ae04447a2802300420094029827d11e2051c20480cf063226a44ca8905131d06260f18111000e1aac02b8053064253a433d832d05a212448894045808a027a0bbc177030f008c010817882ef061c02b802100a201dc0c4873f2aa60cb40d383c3065e0ca42198177244237320c4c1870222015c02985370a9e155c26f8042830f04440038111063e3a44088831f0042488401541858a9a154c880417780aa014402986d482eb015c028840882cf0444484893904b6245a0a3c1471465056631a8f24828f24cc4af80c11455051687e8d3121d104be89a870c825301540298fcf20ea0b6c85140f781ee2512088c111225e22ca088c8bb114a18d430e811102d2470c448411190f622ec43f81110b7a23e40948875112e4d0c298888b110a07244d689b3114104a629b887f022222ec45288f923b216f443a8863103204a445088910392046cac1888322462272094c8f100ae015436185af0c8e14d2088c05500a2014c0de832f00120724024827b20fd04266ee873d1191037631b81e8818b4f7498284a109ba1a9c28d40bf8d7e166204ac6af287a127200fd23126b20ed48e682370d8e191c3bc847b0afa0564046959b08f615f40ac93590a061b1c3238779076a473411b808d08b2007c9ab93770e621a9c1e483cb01262d52035c06b25f5024e3558a0d021d021e355825101ae042472d40858a920452041c00714c901be26f859b08f65964966406b86ae035a034d1cd26b202144bf40658cd6301a026ccbb023901260248f5300a63cb40388023004201a405e806f00d63d640268f39028206247918f632552020c032406f80de01ac7ac406f80e601d40388069004202f43178023004a0c4c043812910ea3c8c1578f3d12ea01ba043c0491ea6014c79682a306560cb40048f3901be05040328f2301f631ca032c2a300923d4c02b8f5d00aa3d0c163806512ba3cf2041c3ef1b7101a60268f391d9601cc011806902523c8c0c3887500d63d641578f3d24ae1c1c037c8b3062e21fa035c049064a3d4a034cecb009a02a479c80491ea6014c79682a300d20b1479180fb030e31ca034c0491ea60be415180531e5a013479c81411d9602a402a8f431eb2062c43d88ad05ba0cac004821f04da07940fd82c7113a3c8c48693bb244d0136024832d1ea50126024804d00aa014c10e8f4304423cb40a188a905dd01961c783931eb612547b0404980e6008c15180491e7a01941338f5905524eda032c2a3004a012479e804d00aa014c10e8f4304423cb40a180571eba0164765803900ca3c8c6c582a90eaa3d6412e800901b621cc035838f1ece559c7ad404985460122026c0730046013415193b700e612ac03480531e5a015c7ae84b31ec23d942a58e4f0d96015410e891b086a21a402682a3096a12dc0a182e51b6236d402c82ab05520ab41528f3d1eb2486c92b8805103a09741338541124a00247718367246d01a6037874900ae3d747af8391009a014c7968f6500aa3d0c110814300d23c8c15582a91e7a3d641338ecb27e64ecc79c819b1e5d01a60268065854601a2026c0531e5a015c7ae8f6509663d8425580551e8601cc03b804d00de1e7403286cb0a3215147b1406f80ae3d747af839100aa014c10e88691e5a3d942598f611e8608840a1805900de47ac79c854d12361134495404d80aa014c79680571eba3d942598f6109563d0c039854b1c9e1b2c03287990e8a365c79184911ec50126039802328d100fe21494e4801300247a781bb21350066255807e801b0e7403f84ab0469002600682f1204600240bf80868013020c7e382f12046050406980090eb6556a004c2f101063f1c811814101a6070c02680831f8e03fc04a8175049205dc05f82a305e2408c0a0809301a601243b287670ed21dac39b874f0ede1e6c0628d43007e19143608471053200243608645210a1e4c1638019007a4162004c2f1204605040048e651cc212248359195042208c43be81d720b2307c90d81eb0d1e0bd205fc2f1010605a405f81bd0586037408884050a690446178902301063f1c00381411215037600382f101063f1c811814101a603462558f48812705a4178902301a63e4c7368093015f1d143b38d9c81273e4c17893ed204500662558405040208148f58019071a0d8c19d8383212101360b482f12046034c49887370eca0134178902312621cdc3b28093210a4a7484580b105e2408c49887370eca020c7e3814122c9024e17890231262020c7e381410e6e1d9406981c305e2408c003817f058a422a043c0b12115020e0dc909a809b3e4c7368d9c807f05049c8402f83b6548a004c009001b051c7fa4009805e020c01f800907de4262004c0931e9e034c041803f212a002484a83cd043614e484c909707ea423c1cb8491001a3e4a004c0931e9e0164026814d010600fc0b4800904360b0c03f84ab015e426472883f5010e12443f79097211a13da057c4ab01a648b415b4093809a06fc041803f00120b94733809322c6109c146833881270f9484c408787de0fd484a8167211d020e01f83cd02d2013477f80832046175c0a6955f119d020e1218eff012600e401f83cd0012013410d80591e9e034406e902303423f1c0a1808324721ccc0c280ae810706847e3814301a2021c041808b022242541cf8397073a)) (q (ReplayFast.packedGroup 6 0x5e8648499216a3c2c0ef90cd002e0f341e990bf057a01fa00bd0c90922430c24c90b50732077c0e48fcf2066050403f84ab002e54920efd0cd022a43220edc2bf2169005e00b87ae829f03640a78f0a83ab03640698f0b22c63d620e4c1b92199062689d8ed082cb154c8644109a146089c084905e82b309a48b1414f81c2034c86490bf295e3d62084d0a31d0a0884115822f20ea422c08490ce822f542c7ac410d853e0b3a084d67704ea0a7c09282d081f30e4c1cc90b7068242d2037d0cf0b3e076c2c182371d0a03e40868fcf021211fc0878215276a548c2c890c300de42da084ce850b3e11fc12640c5834e0ce2061c03b0ad615a4af040ab8ad615a46b5406fa9ca1d64259835a8033006427b4063868255441f495230b42077c93781168053071c54581e915be18745728c25062618d40318a750052476417c886310be1ffc38f81e12bf1018e54581e915be18748978b4d038e309457240418fe21ec435596670d0e15ea018c1eb225e0104308803123822b5453980c1151100c601881eb225e01043088b010d1a18dc30f940f10aa1f443ff954712ae193c1a48a4315dd013e27f8176808300c41e68041039201041e6804f0a1e15742ac81d5042d013e027804103d600c4287869d0c3e14bc56c8acb24ca1fe43e887ff2a8e0d2424f80ab2781013e0208031079a013c0e4852f009e0f34020850f268601ba027c0410a1e1a7489781eb0062187c0278ac924f2206c4318af50ffe1b0c4bc404f83d647040208031009e1b0c0318abc809f470455e850f0d3a49e443187ff25b6030a020c1eb0c6e00c411d804109d2140c027807f025e1954933404f8dda0ee431b861f15ca499c29d8657100e203c3ed87ff0465010611d912f03d600c40208ae5018a0d840278acb0d8a4cd499b861f079a29a40ab9409046a059442a40c5877218dc20581090fae16c43e6871f048227a41a48d8715dd013e1b0836915ee013c42a89e923962bba027c6c30d3a18dc30f87ff25b6193a020c23b03d600c402084ab00fe187c35c815924f2218c3ff80c3045a0ee431b87db081e03542058363009e1f4415a885f0e3e04bc4f4824109de082a020c23b008222244438abf029e4424062404184761a7423d81eb225e47041dc861f111e22345668189018a1f448848855008108ee89781eb00622c0c0f488af11620ee431b861f04761f5c3ed87d50f9a201c415824107b614fcb238a4528f6194a11dc8af11620ee431b840b081e29fc30f86bb23b20564097886310ca03541c987ff0e422914a18853e846b14ac25041c98392021487b4233a216071a10bc46707be0ecc64a41c988c63bc40e441eb83d60802101c50703a605da0f5caad02362aea018c4391576080c21c8031156e1a3494584390062238455b40318872080c0f58aab0dee0f344b684350a0e074c0184203887208068978ab883d710e431a84eb155907a68978ae280cb0b6456c404985f2143c5c189b30a4a29bc374941d00ca049c93e823d0091078e5658ac503c629645598ac7150e1a6456488f914e1078e0f18ab3158d078e53881e31582145402e8ac30b6227fc0e341e38d322b24349962714e1078697d81fb076e0d5ca0e80878c26021a0a7d1d914e1031641c84470c3e18d4400882b0a7614fc329864f0742053c06f822d26d101be23d806f02ae03120e4c555002106f60de912f164d06f6591861d037a1a3437c884d2212127459441bf803e59c20decb23163a2c9459481bd163606fc593861d237e2c64299847b0a06510445e91d1016d06fe34c8b24837b2c940de8b2916462d0cb0d41bd8d322c9a028c0b900a100d60db80d7006906de323837c835b09441e581168343197c28e40958d6e4dd443187ff103218742e4868d0b6e03040f085972b5a0254483820305120e4c3c6419d82b64abc54a401f8702007a0c4c3cd088e0f54295894a80d7053c9b44005800a01aa049c0050125021e0028086810b00140424187800a08ca08ac005022905de002821681af001406b4011800a00420bac0051429028600280a082cf00142544147800a12e2094c0050e590446002834681ef0014b1840f1800a1e92067c005033903260028e5a811b00145ba4081800a03c203bc0050b9501d6002897080e700141b54071800a288a02bc005079d01560028a0c80a7001420f4051800a281a024c00523e100d60028a00804f00144ee4025800a274a011c00509c90086002803480370234002c111000e1a94010805100ae05dc002842b00360444011898b1352268c22e8319127d008e002817702e90086028805702ee00142158020800b069c0d980530222006c012807f02ee01540b38005064e0cac01b8e9102523b6c248817f01010016088801b004a0144003817700ae14d44068023004e0c7c01b802b1d220ce4a5282c72ab20012012c1930221006e00d81d300a2006c2978053030e06f200dc8f1022202c400d40218812266a00dc17700a2015c01291251e8a0444039807100ea01dc06480490042006c01b404980a20444024817700ae287c4aa899b063242fc20390b6819305dc02880571e8a2b844c880f70811008689281470222008413e849105f9008623d817700a2015c01291251e8a04440298c9b24e20c6401080b701922562012c1a7019d00860118021004a009c4d189991352) (ReplayFast.packedGroup 6 0x1ae30e83bf0c6e377421f80dd23de103c205853b0a7e08b406a839500d5042e003807c81cb039416487b6821338d4a3e8af880b7016c55440fb800e1aac253847f000e0c7c14d93c5016503de0088562817f59bc54040bb86c202fa050c69b00f9020e35c816a80af1aac2c5862f0d564bcc02b825101ae049405040578c5e4bcc137827303ee02e405d802300ad01f603e8a5714b629a4531808300fa298c018927b14a9020e45f8a6680fb294c5348a5b00fa296423886b925ba213407d8a5501ee299c97392f50106297c97591db14c216c43ee81c7040e294207dca5b14d201f452c847124a2471443291ff14a101f629980fb00fa298423d81be80fb29a452886bb027204ac8e7886310c220643c8810906c2136c41385b114a6030414c808305c20b9403e410994d2294452980c111be020a07dc0fb14a5007e1c0801f2ad503ee5348a510182249c04140f98e2a071a07bca690d32073404140f3954e00c457d40ed81f628c2074c6f30609039e34882b0806700cc0db40d1878a507a057c1470225022610e8f52810b1444289801a80e729ac528831714fd01be3b98b0080db25a4807406386ea0082026c1bd0632042a023d25b28c5011633987c8807f30d418c8be2807700c402d402f80aa05b200cc6750cfe138200bc0170032053c819401783923f3c00b8f9f01f604fc0368047218607247e7804d096642dc02290bf073a005c7cf813f0076012c3a491eb007e428c1458221045e00ba01fc1c91f9e012c00b8f9f007604fc02390c3008a42fc1ce874923d6013425990b70956018c9388337001208b410f803e809b011c86181c91f9e005c7cf80fb00de01343a1406f83923f3c00b8f9f027e03ec036c11d0592047a026c74f0d45011686681c91f9e005c7cf80fb027e0134819804500e501360318537009a022485b404d80da018c29b8047218607247e780171f3e03ec09f804b072612cc03780af01e6021485a804d08c60f3416480e6809b011c86181c91f9e12cc1c980171f3e03ec09f922927f201341e685c52c52433a036c06d0392011c8618fcf01a242dc25984051eb2005c7cf8f21008e430c1c990b701a3105c866406d80da4332042c3ab01d101b60318047010a42dc068806c81d3086c08481610035034602390c303923f3c25981a5015f005c7cf81c91f9e01143db408580c6005c7cf81c91f9e02143db8085084a14dc02390c303923f3c00b8f9f01f604fc25594cf216a04743a487bb00da03a41d294ad08ca0cec1e68820810b011c057806d834a49c2031c01700da018c86680d1010a06940d88036815f005c02281b10a9e0e9405740d1808e430c0e48fcf096642dc86684ab073a0e640764085802e3e7c0e48fcf027e018c7ac806d0956011c86680d1065a428c145905f218612cc85b803b00963a1403f80850a9e02cc14d80eb2a32097c31782590012176c8af822b0c064b44903907505a6569408c960881a3005c04f811500fd018e0368047218607247e780171f3e03ec3d78047218607247e780171f3e03ec09f839d07320e841c980f9217e42d486790b7008a05d4851806302661d443a280d12496365a068d4f107d60f9c14d406383923f3c74282db00c641d2036c0d1008e430c0e48fcf002e3e7c07d813f009612ac86684b3216e04743a4806d29da5334076c1db217d01b60e48fcf002e3e7c07d813f023a1d343f18047218612cc85b806d09fa03b4819924305d6428c19b80f681db07247e780171f3e03eca68404783923f3c00b8f9f01f6011c29b80ed2066053ca68804701da005c04f8085219903de004821f045a0894017d075219e00bc82f40ed82ca011e86681b3008e42fc00b8f9f1ffe069c81980e11b0901be01d94b523d6001c3a4952a80270e440094047808e00648194047808e3ffc1d890c922763c2c05781c91f9e005c7cf80fb027e04740908743079a1cdc03740af9ffe005c7cf81890165011e00b80af008e12ac068c0171f3e07243db8fce80df0ec46c48463088a3c2c2028116808f005c057804701a201bc86640d187621a649eb40af83320112037c1c91f9e005c7cf80fb027e40cc0378072808f43340cd9033008e4322039c0af0239011e00b8f9f2aba14ac78583cd038a3dda01fd0cf22d241d200cc1a72199005e86681a7002e09148614017802e42d424c90c8802f13a481990cd00de005c0e48fcf02820d241cc803f211603b400c804721460574068827900e642dc93884b3067a28f4a928fff079a4eba068d0cf0452088c82f9075058e37ea037c0e101a642fc7ac841d03a9011e00b822704be417a01fd03301be0064115803f21450066274801703be07247e790330282012ca668755003249c4864955d1ffe44ec07f83a529ca42da00cc1c91f9e40cc0a0804b299a1fbc1cc8018807f08b4112821f20be41d4163806f2551005e86681c91f9e40cc0a08f0b01b243242488499218642d41cc801724e207a47ff802b01fe034407b8047007e42da023c0092aea011c116821f219e168483a40478392011c7e740f781a24324248801724e2430c24c90b5073240cc78580d903be43340e48fcf0282012c07a81eb096642dc20b83a509aa0e0c07b8465219e0cec85183cd045e35f20f5c0d103d200ac0f140d19e1607a47ff903303923f3c01580d9028203420f4c1b32199))) (q (q (ReplayFast.packedGroup 6 0xacc558812d089601ac10d9318812b071c124881911f201f489181c125ea025456789131562025c33280a1804204940644097838e00cc06880bb15cd023e02d8169230e071a03dc5650d2603a2002c05b038e023c53e9137053200140e980a10d72190c386885f046e0c2403e831f0e3e21843c888630ffe0924379800906720b9417082df025a03fc10f827b040a20b430e8289012e040421a80f7014e123497a92fb00f5029e0e9805b2846157c0538ad5037636c44a94097914e22ac2d8805d15d61a4cb0685c108e6025c8a0408f800a074c050805b038e1ae4321870d10be08dc184807d063e21843f880c10d1a0ce417286d3011e20b2050c05b038e1ae4321870d10be08dc184807d0e3e218c3ff8285105a187450985b100ba4bd403dc11501822baa002c0290d72016c0e386430e1a217c38f88610fe2218c3ff80a1063e08dc416861d00f64bd457581fb000a049416a4005800a0eda03dc6b9018213b4047807a8143016c03e88c50432047c10b40958cae179a030c43f1612018430d81cd0a2a053a031c61d00c5022e02e8e3480f308ec0e3405b833a016c5428a91151222fc54b40778d86059c371405b80ee00a402d850f00ee00a403c81d301ed01e603b8029152e067422b8a911506046c544405b833a2a4c346805b1506188c54b86af152218d4018944a80b7016c54b4077952e0674548861d00f22a4c03b810280f320e40ce4077833a01dc05b86b7151201e48db80fc80ef01dc546863502b64bac36185cf15064d6422381e30d7226140974079833a2a4441c8a9300ee2a34313835d095e02dc97d86b7014101de0ce8693032e2efa02dca9300f2022c03e885f0e3e21843f8805b00ed022e42f871f033a448c1b840798e222a2203bca8d23b616c4066405ba5ea0672018c05b0d9600c202dc6cb00b6277c20280950d1a1bb4114811f00fa0c4ca07885510a621343bf88190ffe1e443f8913911c222e454b8a810532041c0e3863904925884045918700f2191c56c83bd0baa05cc0b8960d0ad202ac0618aef05020a0c0fd92fb0c5207cc14281d91b7e09040d6807680f301e457b411f823e091c10a411f842a1b2c11540958d9608da03cc635018221dc43c8a790b6e58ac03c868d0fe2572435785b700f6054431a91972b860e4c2cb82210c3a02543c380e3023d062628a805d038e1f64578403f807e06240ed825b036100fe003831f002e0a1418c8ca3007e589c3498c8d0c522c5c97d81fb224607c4128800500ee0b520aec32b001104fe110813e829346e438f837e811b0a7c14e80550682023205fc0bf160101ae0948513010a009c13f4035950200a417c86cb063e1aac0d286210aca22e445a8ad925ea2154429884d10ae1f6c40c87ff0fca477c390806b1576052498881e51d3a50740868a970d020a740e382490c7247d42ea8af7155218bc01a414995b216c42d98af70d86191c9ac86e72bae2b2c27483611b55010618f857500de2c040d286210d26010451640fd97a603ae626815d0d7603ac6218693177e311a075cc4702ba03ac5bb86952c4e3132075c0eb1892145462680e7016d03ae626815d0d1a589c62340e780ba1f640de40d58d4e039a05ec52f009d014e0d3836e805b02cc735848704c603aca83800904ce09ac05e8059005a03ec75a900d1f563d8c831827701fa035411282c90486058c1af8493075a014c2ba94d903da42b43b8814926a9090e7d590fb143a0e741c990f322de439a120c5ff0c2609ba03ac15f00e908f6a2780ee809b44bc026403fa25e00fa039d12f00e503ce89780f2847744bc1274237a25e184211ad12f28d508ce897846c845744bc1c54229a25e3be2111d12f06a108768978400843344bc5864217a25e2ce210ad12f249908468979394841f44bc457420ba25e357a103d12f182d07ae8978c0c83d344bc66c41dfa25e2bfa0edd12f194107568978ad683a344bc53f41cda25e2bd20e4d12f154d07168978afa836f44bc45841b1a25e34da0d2d12f1605066e8978c38831344bc6b84183a25e346a0bad12f194905b68978cf482d744bc6b74165a25e32720b0d12f1a6505768978c4a829f44bc5764147a25e323a077d12f0a55004e2598012802344bc29584ff0021004e00992b301dd04fe02581431b4100be1ba802e81271b2404940338d8600ca090c33d1af9047e31a81830c9d039e3f8878b2cde568407341198632046208ec6fd0dfe196432d85eb06620c3a047c5b10b7e017408a408b8c72325a031c62115d100ee1d9826908d500c601d80311059007e194832d034e066408e819f03a60cbc047811f00c608c46f289e504da556446082cf283a0b34086820f003e022c34384e10f861cfc24880b91cfa43cc80681d102de1852031c19f065a068c19786d5033e0cbc0048329065a005c0e9811d034e449408f804d034613340479595033212ac23d80e50542124409284df09c2507429581f7078e018c094411f834e068c1978009038e047c930408f833e0ca408e832d224a068c00b832f0012001c08581c7023e2ce403982e9011e022208fc329034e04740e9832f039e08c413685d1085e0864108882d2c06022c39f8b56823b0cb492d4119863e005a08bc3190162005a08acc2714ee304412d8bdc80ff05dc39c807e807700ec416403180622aa2089c53311bd) (ReplayFast.packedGroup 6 0x6ec83240058042016400d800d005e053400c8327002e0cac0278d99000a00f415380250112034c98b838d004e049c03840059f7a414c79e82db01a600143dc404f851e00641938017065623040384037854e089c0f3402180320c9c19582cd00f1006e0068019064e005c19581b920ca0a9c035800d064e00641478291005e06d40dc9065007a0cac0108d9900b205340a9801b071a45cc98b4021836a06ac00b88c1006e055c0104037802e0a9c03e402f805e0cbc0dc904e805f00341979015064e005c153828f00320cac0178edb118201f2017c00d065e3ee40a19015044e0c9c00b82a700320bbc3cb87990e9e1dbc0f38015000a04ca012c2ef0f2e1e643a7876f03ce4df400a896f1f8900867f68f3d18fe3e2a00cc007064e0cbc00c802b04be008419582cf0d0200dc01285331d2200440fe849907ca192405c8080804b001c193832f003200ac12f802103260cac167829d0d0204340128327065e0064010819301de3a42012c02501e20a5421185348043001c193832b065e0064015825f059e0a740868037024e00bc799809922c6541c010808d02220dcc013402f865e0c9c00c8037000e049c195802b04be507416786811d221244008938122da06d41e3802f004d006619780190a6e06cc027804280330c9c195832f0032017c12f82cd000d006600c81af001a0c9c00b832b000e06cc0d581a92202001c151832f092201fcaae805d2b1e3c7c01c818b01523ee481c901b073204fa00cc105001a0c9c00b832b065e3c345db8491010a03d40528007036606ac00c84df27020c6c167841904e1021600b8bb70922563c2488169000e06cc0d5933727021ce457082cf0446505c36781e508790036193801706560cbc8148085027a42b40bf818b1fee3c0c0d781ab2aba12447538997214e03dc6dd800d215502161958085036642c2042c32b010e02147e5408786563fdc19790290282021c0dd8f5301a6070c3b2874f000a350a043c32b216102160dc90b080f7057c0134079864e005c195807180fa016c019831724b608da037c5b10b7e5762035c2cd00f9019600f803280c3035c762405d87ce27e202bc03300ae061402e93d7074e0cb40298007075a03ec24280d1071a058c6d48e4f1a7a0f340e7819f065e002403083c300ca02c4062406580e23af4a9880cb0c8e024a030c5351f5a39c487b90df21d2248c26180e3024101760038053039e017202bc053000e073c02b805d865a058c194818713b1015e0c293d7075a014c07780fa8093260c188404182de446401ad181023900ce00281e28063016c00281e300622c049a18a8105320c7c0e3863905f21b140d2861d0de62b6401a8aef0c5201740fd8515254216c41668af70d021a1c3ca81f51c7a04ac1df84e10a662aea018c1c715021ad402d82990d960c7c0198aef002e00c41e6806f034a1a3430e88b90c72010429291a7123e063c9c98ad900520a1c144847509ea13cc6be4033834a1a3430e805700b50016002803316022bf4024831f002e00c48918005095600cc0c88b0115fa018401484ed034a1874037818e80c300cc0028afd1602012418f8017006212ac0c891230a4a01045774057838e2a0414c9123006258da024c00515fa00cc58081a500b601f411a953b10a60124037862901aa2a02024c005034a016c03e953b10a61fc405f8033800a2a04360805b0532069401982f900fa1a5457e80652a7500ce57e8a8100662bdc361881d15de012442691390d3a1f3c9318077004e073c19c831301f1012697a81a48067069430e8a810c6600cc40a91970e3e20bca9d807d063e078497a8aee8067069430e81c72b0a47d4ac195dd00f90016002805703a201ac019814f00ba145403d81c68067015c0e881c523b2218c40c8033039a560c0e34033838e01ac002805700b607440e291d910c226cc01480490c8e1b0c2c8861b0aca101417c831f0d560a8c3f288630ffe0a640db820f0d7209249d39673006607fc18e8087050a0a1c14487ad0f6601840e48a45077616c42e086e724720db4274812d097d01863178ec525e602e40504049800a01ac17c831f0d560a8c02b81d100b607148ec88650e4221843c888630ffe206414c81b7041e1b2c35c84ab01e6080403c814f0c36324c0e686c3009200a403080dd087e16c411685c10dce13a42a080df1c8653fc17040798a2a01e2035c07d00ae01ac0ea805b038e015c0e881c523b2218400286b908e220ec0a792eb23b601ee3ec81cc80d7015c0e881c523b2217c8dc81c924ca075202bc6b900b6015c035807d00e60a5c34a963480d7015c0358a7b2246045434988d280d7015c5368a7b0c6a13ac5394057800a016c47c807d00ae084c0358aa303122b4c46e8ae880d7001402d88f900fa0be418f86b90c6a4674431886110be1ffc38f81e100d64bd4567406b88e213ac03d8aa080af016c47c807d0d72448c02b8063166a2ba202bc05b11f201f4891800505f20c7c35c84ab233a1874024886310be447438f808f00ae0a3c197829103520214aca8095019d015e02d86b9000a23e403e861d063e467442f871f05f2447404788630c5e4bcc04a805725ea01aa028c62f25e60144010406b800a1444274805b05321ae48ce88610f220b8c43287210fca23e403e9123063e01240148899159e11c447e91e90a76)) (q (ReplayFast.packedGroup 6 0x60c14c94750d1e11c4ad94009828e240c0ba40038c161a3441c831910a601bc014939a8003000c0028033000200c4185400180060014006802501de0f341f383ef00563abc1658001058a245478f80b502f6403c0a8817d207240541cc8227003613ec81e88ff00220c9c004401b80b23ce404e92390e6657d2001c025112a00340018491004e00bc04d8055002a1aa400793c90035009e012955d070d000e0128005006603bc013889500060032013c48d004d000e00e8003002a0142012c0b102620634786809e803310ac0124005802a0014104800e800b082401b8047065e001c0e781a3034e014c00280188073081c0cd89e303d500de00382f9001e001c01b80ef0d5644a417c801f0396073c02b867b0d0e01143738cc102460d640b385dc806f001c46a912900ae478a011c0ef047a02e401140018002394a019cae1043a1a340198c8717b6589c005403395c2045c10e403186de1ce2017c021002a017a012cc4f03d22fd44f78cda8043002c0198037001a016c01881f9001a00c401c8021107229f423d8025005d00860068031007218748df8020807308dc01bd451001900d600a8016805f00342c491d910c620640178b4f15e6071c4ff85b1011500be0de80b72b0657444ff40298d5e5792013c3e70e71008641c8ab68037000c5ab4015863e0032008c0db01be3bda006c0070216003418981c700b620c45b8885910ce002c70d81a523b20742006c017000e016c019810b062e000c11a80110a6614bc10081d50052002c08f80f3087e077c36283bf0c821e3c8fe847b0a061a74205836109c600340ab8139289e0182008c00b000e00cc08580650006016c18b811f03be192c00a847b124e237c46a85030d3a535c09c8011047a0d04030401992fa1e2200ac52f0405003623e80d08017002c0e98537017a010c019400b8036008457c800d000e006457e800700161a3423d8015005e4a2c97a9371062e009a017c853109a1fc4884961100161a340aa91cf0bca35840128bfb052613a40174015802a21348848155239e264c6b080258a6606fa00ac00b25ea4c4c00a400d801a00da00ccaf90d5e4ccc619400d8036008401e85050a021aac23d84ab007235843638019001a03bc75a810f053e00940168fab278a0394af981951fb900963148e3c803300640058069004a0c6401a803b19dd00e60058039008100f6010801b006e002c57c803d0083046464f403d88f6002c34680190d5e00e48888d61223259c462c8be1004a23dc00680ea806f20b4010c01b004200dc17c803d008211ec01b87f30b62140c089967106c24e0c6b040418032002c0208ae9001a012c8df881f194d012e00682130015010600c800b0c4246fc55a4025804a002a01ec50308f6002c01c8d612ce212c401d8319004b4d4c012403b8032002c1a5804118b100e600c800b239e217c0f7919f0e3e4bd4013403788f6140c34e80190016327c01b81132ce20d846b08c330d7e0a6457e831902de047442a884d05f2206489c894d061e16c42f88594806f00640058cef15fa00d61df831902de00d4abe40218036001c57e800700fa140c010800708f600dc00540218032002c2f285e90c46188400a802104324c840a4884d10be477c0d0870c806f1a54017c019001646fc37c884d2212473c6b096711569009e645800d01f9009600c81dd0015006e00d8afd1a2a006400580250042236418c8c9e804b002c00c86210d26092c64f401b8032002c00d8ac5004a0104633402580160c64633401b8032002c041803300160064a26869502164b9c57c86930632322c00d8be0804333240068d588037039c28a80b6803331d4609800b1a6a27bc5694015972600345de400f80060ce2006d1230016001c085805b14f623e457e400b838a0584958816504ae05aa002c6ab2672057c03b4003800a000c65f823900320cac14281b9052200cc09b80af004e002c0fd882d046e018c018823f1e7616c408483792ae5002e00181b9000a0cac1938019006604dc11c8291015e005c02d823500e6030410b40038036001412f832f001a031c11c8019064e005c1958021013a000c715800b1dee3ce401c8091027602b420287330e8e1d4c44f81351f0a12ac0079051002a4b041fc958d068a09c200ac3b500f5003e025822f197206048218075208d000e025825f1ea21d943a7872f001e3b2c01287b912de55040018015080a00bc2558221041a4c5c2c88367071a0e2478a402585b600ba007c76724221d943a780ad001e02444b7823101110086002825f004200dc06c8024806f001412f832f0042373c03381af0036094c1308291001a031c11c8019064e005c1958e2b00163fac82180ed01fe3e1417981bb00ea4a8c0bb803a804306bc00d800504be0064006832b065e00840058ef71fd603fc719920d12dd00860108eed091200be1188efa80433d443b392110eca1d3c05694b1001e25bc16d82311fdd006e002825f065e003406380191f723b8406c81c30ece484405694b101223ec40d78f2c801732fc76d4005851e00640068327002e0cac197802f029a001400d803d054e089c01081c30ece1da43b7879b006e07b49be82f503ae002c2ba86cb2c7e48e41c685c30bc64202010c005005e0364010802583763c7a010c02f01c20014132825503763af40ac90f68037) (q (ReplayFast.packedGroup 3 0x28c19780151d890036aae91008013000c004814b220100260368034800700041968003002a0014000801f00ae067c1978033000e0b3c0d181f7046204a40048ea0800700540028001003e015c0cf832f0006001c00782bb03460032007c29d053e1aac059800f004601441a98ec4801f03bc016400da1ee3f7c7b290fd0f122d5c009851f21d1002621f800907522d5a004c1450031000e0cc8001800a000400380b1001e0b9400b802501de448c0068533009a004400182330012096c124819b009205b2006c005000e009407791230162003c1728017001a004601f815c801b000c10882330012096c01c816f0416) (ReplayFast.packedGroup 1 0x10800b000214dc0218001017a074c000c001034e000c00f8000800700040048003000e00149e1800d220203bc1f3801d02f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29913 : (runProg 6 (evenMask 217) (s29913,get4 s29913 0) p29913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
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
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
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
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29913 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R (R Z7382 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z922,Z4682,Z922,Z922⟩,⟨Z1975,(R (R Z5463 u91 91) u127 127),Z1975,Z1975⟩,⟨(R u117 Z2740 117),(R Z6278 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4002 u78 78),(R (R Z7632 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R Z1153 u31 31),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 Z2123 121),(R (R Z5568 u93 93) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z6562,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4303,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u1 Z405 1)⟩,⟨(R u96 Z1439 96),(R (R Z4902 u78 78) u127 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2270 106),Z5796,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3183 u46 46),Z6831,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z657,Z4502,Z657,Z657⟩,⟨Z1808,(R Z5334 u93 93),Z1808,Z1808⟩,⟨Z2598,Z5986,Z2598,Z2598⟩,⟨Z3546,Z7076,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3801,(R Z7430 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R (R Z4717 u120 120) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2014,(R Z5492 u91 91),Z2014,Z2014⟩,⟨(R u53 Z2758 53),(R Z6336 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4032 u78 78),(R Z7694 u47 47),(R u65 Z212 65)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z4843 u78 78),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u106 Z2184 106),(R Z5584 u93 93),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2977 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4349 u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1539 96),(R (R Z5229 u87 87) u93 93),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5820 u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3337,(R (R Z6883 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z738 79),Z4545,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1838 4),(R Z5382 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,Z6054,Z2649,Z2649⟩,⟨Z3589,Z7145,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,Z7477,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2039,(R Z5525 u93 93),Z2039,Z2039⟩,⟨(R u53 Z2820 53),Z6402,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z291,(R Z4205 u87 87),(R Z7759 u46 46),Z291⟩,⟨Z1322,(R Z4870 u78 78),Z1322,Z1322⟩,⟨(R Z2215 u47 47),(R Z5698 u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3015 57),(R (R Z6712 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4388 u93 93),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1689 65),(R (R Z5284 u87 87) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5842 u127 127),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3390,Z6964,Z3390,Z3390⟩⟩,⟨⟨Z771,Z4610,Z771,Z771⟩,⟨(R u53 Z1888 53),(R Z5407 u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2678,Z6114,Z2678,Z2678⟩,⟨Z3642,Z7222,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3883,(R (R Z7556 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u86 Z1115 86),(R Z4794 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2071,(R (R Z5551 u93 93) u109 109),Z2071,Z2071⟩,⟨(R u57 Z2922 57),(R (R Z6489 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4254 u91 91),(R (R Z7817 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1364 u31 31),(R Z4886 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2238,(R (R Z5731 u109 109) u127 127),Z2238,Z2238⟩,⟨(R Z3099 u128 128),(R (R Z6763 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4417 u93 93) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1765,(R (R Z5308 u87 87) u120 120),Z1765,Z1765⟩,⟨(R Z2505 u128 128),(R Z5864 u120 120),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3456,(R (R Z7030 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),(R Z4644 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1952,(R (R (R Z5427 u91 91) u93 93) u120 120),Z1952,Z1952⟩,⟨(R Z2717 u120 120),Z6190,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3696,(R (R Z7292 u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R (R Z7392 u46 46) u47 47),(R u1 Z9 1)⟩,⟨Z938,(R Z4689 u127 127),Z938,Z938⟩,⟨Z1990,(R (R Z5477 u91 91) u120 120),Z1990,Z1990⟩,⟨(R u117 Z2744 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4015 u78 78),(R Z7649 u47 47),(R u68 Z172 68)⟩,⟨Z1192,(R (R (R Z4818 u78 78) u93 93) u109 109),Z1192,Z1192⟩,⟨(R u106 Z2166 106),(R Z5572 u93 93),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2945 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4316 u91 91) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u31 31),(R Z5202 u87 87),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2275,Z5802,Z2275,Z2275⟩,⟨(R Z3208 u128 128),(R Z6845 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z664,(R Z4511 u127 127),Z664,Z664⟩,⟨Z1816,(R Z5338 u93 93),Z1816,Z1816⟩,⟨Z2608,Z6010,Z2608,Z2608⟩,⟨Z3563,(R Z7091 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R (R Z7443 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4722,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2024,(R Z5500 u91 91),Z2024,Z2024⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6346 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z228,(R Z4038 u78 78),(R Z7723 u46 46),Z228⟩,⟨Z1300,(R (R Z4848 u78 78) u127 127),Z1300,Z1300⟩,⟨(R u106 Z2188 106),Z5660,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2981 121),Z6682,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4354 u91 91) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u106 Z2391 106),(R (R Z5827 u109 109) u127 127),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3353,Z6905,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),(R Z4552 u127 127),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1854 68),(R Z5389 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2661,Z6078,Z2661,Z2661⟩,⟨Z3595,(R (R Z7166 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3866,(R (R Z7483 u46 46) u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4780 u78 78) u87 87) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2046,(R Z5529 u93 93),Z2046,Z2046⟩,⟨(R (R (R Z2857 u87 87) u120 120) u127 127),Z6422,(R (R (R Z2857 u87 87) u120 120) u127 127),(R (R (R Z2857 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4222 u87 87) u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u79 Z316 79)⟩,⟨Z1329,(R Z4874 u78 78),Z1329,Z1329⟩,⟨Z2222,(R (R Z5704 u120 120) u127 127),Z2222,Z2222⟩,⟨(R (R Z3050 u91 91) u127 127),(R Z6727 u46 46),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4400 u93 93),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1712,(R (R Z5290 u87 87) u109 109),Z1712,Z1712⟩,⟨Z2484,(R Z5848 u120 120),Z2484,Z2484⟩,⟨Z3417,Z6976,Z3417,Z3417⟩⟩,⟨⟨(R Z784 u32 32),(R Z4617 u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1909 117),(R Z5413 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2684,Z6140,Z2684,Z2684⟩,⟨Z3651,(R Z7244 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3914 u91 91),Z7576,(R u4 Z154 4)⟩,⟨(R u86 Z1120 86),(R (R Z4798 u78 78) u127 127),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2080 u120 120),(R Z5556 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2929 57),Z6494,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4277,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1398,(R (R Z4890 u78 78) u120 120),Z1398,Z1398⟩,⟨Z2242,Z5741,Z2242,Z2242⟩,⟨(R Z3103 u128 128),Z6773,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z599,Z4469,Z599,Z599⟩,⟨Z1782,(R (R Z5312 u87 87) u127 127),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5868 u127 127),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3471,Z7038,Z3471,Z3471⟩⟩,⟨⟨(R Z887 u22 22),Z4649,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1962,(R Z5443 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2724 53),Z6214,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3725,(R Z7303 u46 46),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R (R Z7397 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4696 u120 120),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z2003 u47 47),(R (R Z5482 u91 91) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2749 117),Z6302,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4020 u78 78) u109 109),(R (R Z7672 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R Z4822 u78 78) u93 93) u120 120),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u106 Z2175 106),(R (R Z5576 u93 93) u127 127),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2950 57),(R Z6642 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4333 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1473 u31 31),(R (R Z5213 u87 87) u91 91),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u106 Z2282 106),(R Z5810 u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z6861,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4528,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1825 4),(R Z5355 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,(R (R Z6026 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3575,Z7112,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R Z7450 u47 47),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4730 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2028,(R (R Z5504 u91 91) u120 120),Z2028,Z2028⟩,⟨Z2806,Z6358,Z2806,Z2806⟩⟩,⟨⟨(R Z251 u22 22),(R Z4043 u78 78),(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z251 u22 22)⟩,⟨Z1310,(R Z4853 u78 78),Z1310,Z1310⟩,⟨Z2197,Z5677,Z2197,Z2197⟩,⟨(R u57 Z3001 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4362 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1643 96),(R Z5261 u87 87),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2436 79),(R (R Z5832 u109 109) u120 120),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3373,Z6934,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z746 79),Z4596,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1862 68),(R Z5395 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2666,(R (R Z6097 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3613,(R (R Z7187 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3875,(R (R Z7488 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4784 u78 78) u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2053,(R (R Z5534 u93 93) u109 109),Z2053,Z2053⟩,⟨(R Z2881 u64 64),Z6442,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4233 u87 87),(R (R Z7802 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1337,(R (R Z4878 u78 78) u109 109),Z1337,Z1337⟩,⟨Z2226,(R Z5717 u109 109),Z2226,Z2226⟩,⟨(R Z3073 u64 64),Z6733,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4404 u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1738 u42 42),(R Z5296 u87 87),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2491,(R Z5852 u127 127),Z2491,Z2491⟩,⟨Z3424,Z6986,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z793 79),(R Z4625 u109 109),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1931,(R Z5417 u127 127),Z1931,Z1931⟩,⟨Z2700,(R Z6158 u47 47),Z2700,Z2700⟩,⟨Z3675,Z7265,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3966,(R Z7594 u47 47),(R u68 Z160 68)⟩,⟨(R u86 Z1125 86),(R (R Z4804 u78 78) u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2095 57),(R (R Z5560 u93 93) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z6514,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4290,(R (R Z7837 u46 46) u47 47),(R u68 Z377 68)⟩,⟨Z1418,(R (R Z4894 u78 78) u120 120),Z1418,Z1418⟩,⟨Z2252,Z5750,Z2252,Z2252⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6783,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z618,(R Z4482 u109 109),Z618,Z618⟩,⟨Z1790,(R Z5324 u91 91),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5872 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3493,Z7056,Z3493,Z3493⟩⟩,⟨⟨(R u86 Z895 86),(R Z4672 u127 127),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1966,(R Z5452 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2729 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3732,Z7337,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R Z7419 u46 46),(R u1 Z18 1)⟩,⟨(R (R Z969 u87 87) u91 91),Z4701,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2009,(R (R (R Z5487 u91 91) u109 109) u127 127),Z2009,Z2009⟩,⟨Z2753,Z6322,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z202 65),(R Z4025 u78 78),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R Z4838 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2180 106),(R (R Z5580 u93 93) u127 127),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2973 121),(R Z6658 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z452,(R Z4342 u91 91),Z452,Z452⟩,⟨Z1510,(R (R Z5224 u87 87) u93 93),Z1510,Z1510⟩,⟨Z2293,(R Z5815 u127 127),Z2293,Z2293⟩,⟨Z3319,(R (R Z6877 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4538 u120 120),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u4 Z1833 4),(R Z5365 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z6038,Z2639,Z2639⟩,⟨Z3582,Z7131,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3835,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4770 u78 78) u87 87) u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2033,(R (R Z5508 u91 91) u127 127),Z2033,Z2033⟩,⟨(R u53 Z2810 53),Z6382,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4047 u78 78) u127 127),Z7754,(R u86 Z264 86)⟩,⟨Z1316,(R Z4857 u78 78),Z1316,Z1316⟩,⟨(R Z2210 u47 47),Z5690,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3011 57),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4368 u91 91) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5278 u87 87),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2472,(R (R Z5836 u109 109) u127 127),Z2472,Z2472⟩,⟨Z3384,(R (R Z6945 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z4605 u120 120),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨(R u53 Z1874 53),(R Z5402 u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2672,Z6102,Z2672,Z2672⟩,⟨Z3635,(R (R Z7201 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3879,(R (R Z7511 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1108 86),(R Z4790 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2060,(R (R Z5538 u93 93) u120 120),Z2060,Z2060⟩,⟨(R u57 Z2917 57),Z6470,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4245 u87 87),Z7810,(R u4 Z345 4)⟩,⟨Z1344,(R (R (R Z4882 u78 78) u109 109) u127 127),Z1344,Z1344⟩,⟨Z2233,Z5723,Z2233,Z2233⟩,⟨Z3086,Z6740,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z581 68),(R Z4412 u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u106 Z1749 106),(R (R Z5302 u87 87) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2501 u128 128),(R (R Z5859 u120 120) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3430,(R (R Z7000 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4634 u109 109) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1947,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1947,Z1947⟩,⟨(R Z2713 u120 120),Z6170,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3683,(R (R Z7286 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3991 u78 78) u91 91),(R (R Z7626 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1132,(R (R Z4808 u78 78) u91 91),Z1132,Z1132⟩,⟨(R Z2105 u42 42),(R (R Z5564 u93 93) u109 109),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z2937 121),Z6542,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,(R Z4297 u120 120),(R (R Z7842 u64 64) u128 128),Z387⟩,⟨(R u96 Z1433 96),(R (R Z4898 u78 78) u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2266 u42 42),(R (R Z5792 u109 109) u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6798,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4494,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1799,(R Z5329 u93 93),Z1799,Z1799⟩,⟨Z2581,Z5966,Z2581,Z2581⟩,⟨Z3503,(R (R Z7067 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u86 Z903 86),(R Z4677 u120 120),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1971,(R Z5457 u91 91),Z1971,Z1971⟩,⟨(R u53 Z2736 53),Z6254,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3738,Z7356,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R Z7384 u46 46),(R u1 Z5 1)⟩,⟨Z924,Z4683,Z924,Z924⟩,⟨Z1976,(R (R Z5473 u91 91) u109 109),Z1976,Z1976⟩,⟨(R u117 Z2741 117),(R Z6280 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4004 u78 78),Z7641,(R u68 Z169 68)⟩,⟨(R Z1155 u31 31),(R (R Z4814 u78 78) u93 93),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 Z2125 121),(R Z5569 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1444 u91 91),(R (R Z4903 u78 78) u127 127),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2271 106),(R Z5798 u120 120),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3204,(R (R Z6838 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z658,Z4505,Z658,Z658⟩,⟨Z1813,(R Z5335 u93 93),Z1813,Z1813⟩,⟨Z2601,Z5990,Z2601,Z2601⟩,⟨Z3547,Z7077,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,(R (R Z7433 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R (R Z4718 u120 120) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2020,(R (R Z5493 u91 91) u127 127),Z2020,Z2020⟩,⟨(R u53 Z2761 53),(R Z6338 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4034 u78 78) u120 120),(R (R Z7696 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1288,(R (R Z4845 u78 78) u120 120),Z1288,Z1288⟩,⟨(R u106 Z2185 106),(R (R Z5585 u93 93) u127 127),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4350 u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R (R Z5231 u87 87) u93 93) u120 120),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R Z2320 u46 46),(R Z5821 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3341,(R (R Z6900 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z4548,(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨(R u68 Z1848 68),(R Z5386 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2658,Z6058,Z2658,Z2658⟩,⟨Z3591,(R (R Z7151 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,(R (R Z7478 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4777 u78 78) u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2040,(R Z5526 u93 93),Z2040,Z2040⟩,⟨(R u53 Z2821 53),Z6406,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4217 u87 87),(R (R Z7762 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1325,(R Z4871 u78 78),Z1325,Z1325⟩,⟨Z2219,Z5699,Z2219,Z2219⟩,⟨(R u121 Z3027 121),Z6716,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4392 u93 93) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1692 65),(R (R Z5285 u87 87) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5845,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3412,(R (R Z6970 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4612,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u117 Z1900 117),(R Z5408 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2680,Z6118,Z2680,Z2680⟩,⟨Z3644,Z7225,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3884,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 Z151 4)⟩,⟨(R u86 Z1116 86),(R (R Z4795 u78 78) u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2077 u120 120),(R Z5552 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2926 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4260 u93 93),(R (R Z7822 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R Z1367 u31 31),(R Z4887 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2239,(R Z5734 u120 120),Z2239,Z2239⟩,⟨(R Z3100 u128 128),Z6764,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4418 u93 93) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1770,(R (R (R Z5309 u87 87) u120 120) u127 127),Z1770,Z1770⟩,⟨(R Z2506 u128 128),(R (R Z5865 u120 120) u127 127),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3458,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z859,(R (R Z4645 u109 109) u127 127),Z859,Z859⟩,⟨Z1954,(R (R Z5428 u91 91) u93 93),Z1954,Z1954⟩,⟨(R Z2718 u120 120),Z6194,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3706,Z7295,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R Z7393 u46 46),(R u1 Z10 1)⟩,⟨Z940,(R Z4690 u127 127),Z940,Z940⟩,⟨(R Z1998 u47 47),(R Z5478 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2745 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4016 u78 78),(R (R Z7651 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4819 u78 78) u93 93),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2169 106),(R (R Z5573 u93 93) u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2946,(R (R Z6628 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),(R Z4321 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u31 31),(R (R Z5204 u87 87) u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2276,(R Z5806 u127 127),Z2276,Z2276⟩,⟨Z3209,(R (R Z6847 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z666,Z4520,Z666,Z666⟩,⟨Z1817,(R (R Z5339 u93 93) u127 127),Z1817,Z1817⟩,⟨Z2609,(R Z6014 u46 46),Z2609,Z2609⟩,⟨Z3566,(R (R Z7094 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,Z7447,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4724,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2025,(R Z5501 u91 91),Z2025,Z2025⟩,⟨(R u117 Z2787 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z243,(R Z4039 u78 78),(R (R Z7726 u64 64) u128 128),Z243⟩,⟨Z1302,(R Z4850 u78 78),Z1302,Z1302⟩,⟨Z2189,Z5661,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6686 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z493,(R (R Z4356 u91 91) u120 120),Z493,Z493⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5249 u87 87),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5828 u109 109) u120 120),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3355,Z6910,Z3355,Z3355⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4589 u109 109),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u68 Z1857 68),(R Z5391 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2662,Z6082,Z2662,Z2662⟩,⟨Z3596,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3868,(R Z7484 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4781 u78 78) u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2047,(R Z5530 u93 93),Z2047,Z2047⟩,⟨Z2871,Z6426,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z322 79),(R Z4226 u87 87),(R Z7766 u47 47),(R u79 Z322 79)⟩,⟨Z1331,(R (R Z4875 u78 78) u127 127),Z1331,Z1331⟩,⟨Z2223,Z5705,Z2223,Z2223⟩,⟨Z3052,(R (R Z6730 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z561 4),(R Z4401 u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1734 u42 42),(R (R (R Z5291 u87 87) u109 109) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2485,(R (R Z5849 u120 120) u127 127),Z2485,Z2485⟩,⟨Z3418,Z6977,Z3418,Z3418⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4619 u127 127),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u117 Z1913 117),(R (R Z5414 u120 120) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2690,Z6142,Z2690,Z2690⟩,⟨Z3671,(R (R Z7247 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3943 u109 109),(R (R Z7577 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u86 Z1122 86),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2081 u120 120),(R Z5557 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2930 121),Z6502,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4278,(R (R Z7832 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1403,(R Z4891 u78 78),Z1403,Z1403⟩,⟨Z2247,(R Z5746 u127 127),Z2247,Z2247⟩,⟨(R Z3104 u128 128),(R Z6775 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z606,Z4470,Z606,Z606⟩,⟨Z1787,(R (R Z5313 u91 91) u93 93),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5869 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3472,Z7042,Z3472,Z3472⟩⟩,⟨⟨Z888,Z4652,Z888,Z888⟩,⟨Z1963,(R Z5445 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2725 53),(R Z6218 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3726,(R (R Z7306 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,Z7399,(R u1 Z14 1)⟩,⟨(R Z966 u87 87),Z4697,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2004,(R (R (R Z5484 u91 91) u109 109) u120 120),Z2004,Z2004⟩,⟨(R u117 Z2750 117),Z6306,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4021 u78 78),(R Z7674 u46 46),(R u1 Z180 1)⟩,⟨Z1235,(R (R Z4823 u78 78) u93 93),Z1235,Z1235⟩,⟨(R u106 Z2176 106),(R (R Z5577 u93 93) u120 120),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2951 57),Z6646,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4334 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1500,Z1500⟩,⟨(R u106 Z2284 106),(R Z5812 u120 120),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z6862 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4529,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u4 Z1827 4),(R Z5359 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,(R (R Z6028 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3577,(R (R Z7117 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R (R Z7452 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4732 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2029,(R (R (R Z5505 u91 91) u120 120) u127 127),Z2029,Z2029⟩,⟨(R u53 Z2807 53),Z6362,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4044 u78 78),Z7742,(R Z254 u22 22)⟩,⟨Z1311,(R Z4854 u78 78),Z1311,Z1311⟩,⟨Z2198,(R Z5679 u127 127),Z2198,Z2198⟩,⟨(R u57 Z3002 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z517,(R Z4364 u91 91),Z517,Z517⟩,⟨(R u96 Z1644 96),(R Z5266 u87 87),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u79 Z2445 79),(R (R Z5833 u109 109) u120 120),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3375,Z6940,Z3375,Z3375⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z4597,(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R u68 Z1863 68),(R (R Z5396 u109 109) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2667,(R (R Z6098 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3620,Z7191,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3876,(R (R Z7500 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1103 86),(R (R Z4785 u78 78) u93 93),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2055,(R Z5535 u93 93),Z2055,Z2055⟩,⟨(R Z2883 u64 64),(R (R Z6446 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4237 u87 87) u120 120),Z7803,(R u4 Z339 4)⟩,⟨Z1338,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1338,Z1338⟩,⟨Z2228,Z5718,Z2228,Z2228⟩,⟨(R Z3074 u64 64),Z6734,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4406 u93 93) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u106 Z1743 106),(R (R Z5297 u87 87) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2493,Z5854,Z2493,Z2493⟩,⟨Z3425,(R (R Z6991 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4626 u109 109),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1937,(R (R Z5419 u91 91) u93 93),Z1937,Z1937⟩,⟨Z2701,Z6162,Z2701,Z2701⟩,⟨Z3677,(R (R Z7271 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3970 u127 127),Z7595,(R u68 Z161 68)⟩,⟨(R u86 Z1126 86),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 Z2097 57),(R (R Z5561 u93 93) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),(R Z6522 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4291,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R Z1419 u32 32),(R Z4895 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2259,(R Z5751 u127 127),Z2259,Z2259⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6787,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z619,Z4489,Z619,Z619⟩,⟨Z1792,(R Z5325 u91 91),Z1792,Z1792⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5954,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,Z7058,Z3495,Z3495⟩⟩,⟨⟨(R u86 Z897 86),Z4673,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1967,(R (R Z5453 u91 91) u127 127),Z1967,Z1967⟩,⟨(R u53 Z2731 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3733,(R Z7339 u46 46),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3792,(R (R Z7422 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z970,(R Z4713 u120 120),Z970,Z970⟩,⟨Z2010,(R Z5488 u91 91),Z2010,Z2010⟩,⟨(R u53 Z2754 53),Z6326,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4026 u78 78),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u57 Z1250 57),(R Z4840 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2181 106),(R (R Z5581 u93 93) u120 120),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2974 121),(R Z6662 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z461,(R Z4344 u91 91),Z461,Z461⟩,⟨Z1519,(R (R Z5226 u87 87) u93 93),Z1519,Z1519⟩,⟨Z2313,(R Z5816 u127 127),Z2313,Z2313⟩,⟨Z3323,(R (R Z6878 u46 46) u47 47),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z735 79),(R Z4540 u120 120),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1834 4),(R Z5369 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,Z6042,Z2645,Z2645⟩,⟨Z3583,Z7132,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3837,(R Z7470 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4772 u78 78) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2035,(R Z5521 u93 93),Z2035,Z2035⟩,⟨(R u53 Z2817 53),(R Z6390 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4048 u78 78) u127 127),(R Z7755 u46 46),(R u86 Z270 86)⟩,⟨Z1317,(R (R Z4858 u78 78) u127 127),Z1317,Z1317⟩,⟨(R Z2212 u47 47),Z5691,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3012 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4374 u93 93),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1659,(R (R Z5281 u87 87) u120 120),Z1659,Z1659⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5837 u109 109) u127 127),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3385,Z6947,Z3385,Z3385⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z4606 u120 120),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨(R u53 Z1877 53),Z5403,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2673,Z6106,Z2673,Z2673⟩,⟨Z3637,Z7207,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3880,Z7520,(R u4 Z146 4)⟩,⟨(R u86 Z1110 86),(R (R Z4791 u78 78) u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2061,(R Z5539 u93 93),Z2061,Z2061⟩,⟨(R u57 Z2918 57),(R Z6478 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4246 u87 87),(R (R Z7811 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1349,(R Z4883 u78 78),Z1349,Z1349⟩,⟨Z2235,(R Z5724 u127 127),Z2235,Z2235⟩,⟨Z3088,Z6742,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z583 68),(R Z4413 u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u106 Z1752 106),(R Z5304 u87 87),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2502,Z5860,Z2502,Z2502⟩,⟨Z3443,(R (R Z7015 u64 64) u128 128),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),(R Z4637 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1948 u46 46),(R (R Z5424 u91 91) u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2714 u120 120),Z6174,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3684,(R (R Z7287 u46 46) u47 47),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3992 u78 78) u91 91),(R (R Z7627 u46 46) u47 47),(R u68 Z165 68)⟩,⟨Z1135,(R (R (R Z4809 u78 78) u91 91) u120 120),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),Z6545,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4298 u120 120),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1435,(R (R Z4899 u78 78) u120 120),Z1435,Z1435⟩,⟨Z2267,(R Z5793 u109 109),Z2267,Z2267⟩,⟨(R Z3180 u64 64),(R (R Z6817 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z653,(R Z4497 u120 120),Z653,Z653⟩,⟨Z1802,(R Z5331 u93 93),Z1802,Z1802⟩,⟨Z2582,Z5970,Z2582,Z2582⟩,⟨Z3505,Z7070,Z3505,Z3505⟩⟩,⟨⟨(R u86 Z908 86),(R Z4678 u120 120),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1972,(R (R Z5460 u91 91) u120 120),Z1972,Z1972⟩,⟨(R u117 Z2737 117),Z6266,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3739,Z7357,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R (R Z7387 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z928,Z4685,Z928,Z928⟩,⟨Z1977,(R Z5474 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2742 117),(R Z6282 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4008 u78 78),(R (R Z7642 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1182,(R (R Z4815 u78 78) u93 93),Z1182,Z1182⟩,⟨(R u106 Z2163 106),(R Z5570 u93 93),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2943 121),(R (R Z6568 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4309 u127 127),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1453,(R (R Z5194 u87 87) u93 93),Z1453,Z1453⟩,⟨(R u106 Z2272 106),Z5800,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3205 u128 128),Z6842,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z660,Z4506,Z660,Z660⟩,⟨Z1814,(R (R Z5336 u93 93) u120 120),Z1814,Z1814⟩,⟨Z2602,Z6002,Z2602,Z2602⟩,⟨Z3548,(R (R Z7081 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,Z7439,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R (R Z4719 u120 120) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2021,(R Z5494 u91 91),Z2021,Z2021⟩,⟨(R u117 Z2784 117),Z6342,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4036 u78 78) u120 120),(R (R Z7711 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1291,(R Z4846 u78 78),Z1291,Z1291⟩,⟨(R u106 Z2186 106),(R (R Z5586 u93 93) u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2979 121),(R Z6674 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4352 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z5232 u87 87) u93 93),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u106 Z2385 106),(R (R Z5822 u109 109) u127 127),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3351,Z6902,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z740 79),(R Z4549 u127 127),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u68 Z1851 68),Z5387,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2659,Z6062,Z2659,Z2659⟩,⟨Z3593,(R (R Z7157 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,(R Z7479 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R (R Z4778 u78 78) u87 87),Z1018,Z1018⟩,⟨Z2042,(R Z5527 u93 93),Z2042,Z2042⟩,⟨(R u53 Z2822 53),Z6410,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4218 u87 87),(R (R Z7763 u46 46) u47 47),(R Z303 u15 15)⟩,⟨Z1326,(R (R Z4872 u78 78) u120 120),Z1326,Z1326⟩,⟨Z2220,(R Z5701 u127 127),Z2220,Z2220⟩,⟨(R u121 Z3028 121),Z6719,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4396 u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1698 65),(R (R (R Z5288 u87 87) u109 109) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,(R Z5846 u127 127),Z2481,Z2481⟩,⟨Z3413,Z6971,Z3413,Z3413⟩⟩,⟨⟨(R Z780 u15 15),Z4613,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u117 Z1903 117),Z5409,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2681,Z6126,Z2681,Z2681⟩,⟨Z3645,(R (R Z7226 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3885,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u86 Z1118 86),(R Z4796 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2078,(R Z5554 u93 93),Z2078,Z2078⟩,⟨(R u57 Z2927 57),(R (R Z6491 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4265,(R (R Z7827 u46 46) u47 47),(R u68 Z361 68)⟩,⟨Z1394,(R (R Z4888 u78 78) u127 127),Z1394,Z1394⟩,⟨Z2240,Z5736,Z2240,Z2240⟩,⟨(R Z3101 u128 128),Z6767,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4419 u93 93) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1771,(R Z5310 u87 87),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5866,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3469,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z864,(R (R Z4646 u109 109) u127 127),Z864,Z864⟩,⟨Z1959,(R (R Z5429 u91 91) u93 93),Z1959,Z1959⟩,⟨(R u53 Z2721 53),Z6206,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3719,Z7297,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z941,(R Z4692 u127 127),Z941,Z941⟩,⟨Z2000,(R Z5479 u91 91),Z2000,Z2000⟩,⟨(R u117 Z2747 117),Z6294,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4017 u78 78) u109 109),Z7662,(R u68 Z174 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4820 u78 78) u93 93),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 Z2173 106),(R Z5574 u93 93),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2947 57),Z6630,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4326 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u31 31),(R Z5206 u87 87),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2278,(R Z5807 u120 120),Z2278,Z2278⟩,⟨(R (R Z3232 u47 47) u64 64),Z6858,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z669,(R Z4521 u109 109),Z669,Z669⟩,⟨Z1818,Z5352,Z1818,Z1818⟩,⟨Z2610,(R Z6018 u47 47),Z2610,Z2610⟩,⟨Z3568,(R (R Z7106 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,Z7448,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4725 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2026,(R (R Z5502 u91 91) u127 127),Z2026,Z2026⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6350,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4040 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z249 u22 22)⟩,⟨Z1304,(R (R Z4851 u78 78) u109 109),Z1304,Z1304⟩,⟨Z2191,(R Z5662 u127 127),Z2191,Z2191⟩,⟨Z2999,(R (R Z6688 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z503,(R Z4358 u91 91),Z503,Z503⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5250 u87 87) u109 109),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2432,(R Z5830 u109 109),Z2432,Z2432⟩,⟨Z3357,(R (R Z6916 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),(R Z4590 u109 109),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u68 Z1859 68),(R (R Z5393 u109 109) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2663,(R Z6086 u46 46),Z2663,Z2663⟩,⟨Z3601,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3873,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4782 u78 78) u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2050,(R (R Z5531 u93 93) u127 127),Z2050,Z2050⟩,⟨Z2878,Z6430,Z2878,Z2878⟩⟩,⟨⟨(R Z330 u87 87),(R Z4229 u87 87),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z330 u87 87)⟩,⟨Z1335,(R (R Z4876 u78 78) u109 109),Z1335,Z1335⟩,⟨Z2224,(R Z5706 u127 127),Z2224,Z2224⟩,⟨Z3066,Z6731,Z3066,Z3066⟩⟩,⟨⟨(R u4 Z563 4),(R Z4402 u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1735,(R Z5293 u87 87),Z1735,Z1735⟩,⟨Z2487,Z5850,Z2487,Z2487⟩,⟨Z3420,Z6980,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z791 79),(R Z4622 u109 109),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1924,Z5415,Z1924,Z1924⟩,⟨Z2692,Z6146,Z2692,Z2692⟩,⟨Z3672,(R Z7254 u47 47),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3958 u120 120),Z7586,(R u4 Z157 4)⟩,⟨(R u86 Z1123 86),(R (R Z4801 u78 78) u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2082 u120 120),(R (R Z5558 u93 93) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2931 121),Z6506,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4281 u109 109),Z7835,(R u68 Z372 68)⟩,⟨Z1404,(R Z4892 u78 78),Z1404,Z1404⟩,⟨Z2248,(R Z5748 u120 120),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6778 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z608,Z4477,Z608,Z608⟩,⟨Z1788,(R Z5320 u91 91),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5870 u120 120) u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3488,(R (R Z7052 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R Z890 u22 22),Z4656,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1964,(R Z5447 u91 91),Z1964,Z1964⟩,⟨(R u53 Z2726 53),(R Z6222 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3727,(R (R Z7319 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R (R Z7410 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),Z4698,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2007,(R (R Z5485 u91 91) u109 109),Z2007,Z2007⟩,⟨(R u117 Z2751 117),Z6310,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4023 u78 78),(R (R Z7677 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u57 Z1239 57),(R (R Z4824 u78 78) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2177 106),(R Z5578 u93 93),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2953 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,(R (R Z4337 u91 91) u109 109),Z436,Z436⟩,⟨Z1506,(R (R Z5220 u87 87) u91 91),Z1506,Z1506⟩,⟨Z2285,(R (R Z5813 u120 120) u127 127),Z2285,Z2285⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z6868 u64 64) u128 128),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u79 Z732 79),Z4536,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1828 4),(R Z5362 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z6030,Z2634,Z2634⟩,⟨Z3579,Z7123,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,Z7463,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R Z4768 u78 78) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,(R Z5506 u91 91),Z2030,Z2030⟩,⟨(R u53 Z2808 53),Z6374,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u86 Z257 86),(R (R Z4045 u78 78) u127 127),(R (R Z7747 u64 64) u128 128),(R u86 Z257 86)⟩,⟨Z1312,(R (R Z4855 u78 78) u120 120),Z1312,Z1312⟩,⟨Z2204,(R Z5685 u109 109),Z2204,Z2204⟩,⟨(R u57 Z3003 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4365 u91 91) u127 127),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1646 96),(R (R Z5267 u87 87) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R (R Z5834 u109 109) u120 120) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3376,Z6941,Z3376,Z3376⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),Z4600,(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R u68 Z1864 68),(R Z5399 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,(R (R Z6099 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3632,Z7197,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3877,Z7501,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1105 86),(R Z4787 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2056,(R Z5536 u93 93),Z2056,Z2056⟩,⟨(R u57 Z2914 57),Z6450,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4238 u87 87) u120 120),Z7806,(R u4 Z340 4)⟩,⟨Z1339,(R (R Z4880 u78 78) u109 109),Z1339,Z1339⟩,⟨Z2230,(R Z5721 u120 120),Z2230,Z2230⟩,⟨(R Z3075 u64 64),Z6736,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4408 u93 93) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1744,(R Z5298 u87 87),Z1744,Z1744⟩,⟨Z2495,Z5855,Z2495,Z2495⟩,⟨Z3427,(R Z6997 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z804 96),(R Z4629 u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1945 u46 46),(R (R Z5420 u91 91) u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2706,(R (R Z6166 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3680,(R (R Z7277 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3988 u78 78),(R (R Z7596 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u86 Z1127 86),(R (R Z4806 u78 78) u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2100 57),(R (R (R Z5562 u93 93) u109 109) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2935 121),Z6526,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4293,(R Z7840 u47 47),(R u68 Z379 68)⟩,⟨(R Z1420 u32 32),(R Z4896 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2261,(R Z5752 u127 127),Z2261,Z2261⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6789 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4490,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1793,(R (R Z5326 u91 91) u127 127),Z1793,Z1793⟩,⟨Z2560,Z5958,Z2560,Z2560⟩,⟨Z3498,Z7062,Z3498,Z3498⟩⟩,⟨⟨Z899,Z4674,Z899,Z899⟩,⟨Z1968,(R Z5455 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2732 53),Z6234,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3735,(R (R Z7342 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,Z7428,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4714 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2012,(R (R Z5490 u91 91) u120 120),Z2012,Z2012⟩,⟨(R u53 Z2755 53),Z6330,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4028 u78 78),(R (R Z7687 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),(R (R Z4841 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2182 106),(R (R Z5582 u93 93) u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6666,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4345 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R (R Z5227 u87 87) u93 93) u109 109),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5817 u109 109),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3325,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z736 79),Z4541,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1836 4),Z5371,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,Z6046,Z2646,Z2646⟩,⟨Z3585,(R Z7134 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3841,(R (R Z7473 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4773 u78 78) u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2036,(R Z5523 u93 93),Z2036,Z2036⟩,⟨(R u53 Z2818 53),Z6394,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4198 u87 87) u93 93),(R Z7756 u47 47),(R Z276 u78 78)⟩,⟨Z1319,(R (R Z4868 u78 78) u109 109),Z1319,Z1319⟩,⟨Z2213,(R Z5692 u127 127),Z2213,Z2213⟩,⟨(R u57 Z3013 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z546,(R Z4376 u93 93),Z546,Z546⟩,⟨(R u1 Z1663 1),(R Z5282 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5838,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3386,(R (R Z6958 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z753 79),(R Z4608 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u53 Z1879 53),(R Z5404 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2675,Z6110,Z2675,Z2675⟩,⟨Z3639,(R (R Z7214 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3881,(R (R Z7521 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u86 Z1113 86),(R Z4792 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2065,(R Z5540 u93 93),Z2065,Z2065⟩,⟨(R u57 Z2920 57),(R Z6482 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4249 u87 87) u127 127),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1361,(R Z4884 u78 78),Z1361,Z1361⟩,⟨Z2236,(R (R Z5728 u109 109) u120 120),Z2236,Z2236⟩,⟨Z3094,(R Z6744 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z586 68),(R Z4414 u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u106 Z1755 106),(R Z5305 u87 87),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2503 u128 128),(R Z5861 u127 127),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3451,(R (R Z7021 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z845 65),(R Z4638 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u46 46),(R (R Z5425 u91 91) u93 93),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2715 u120 120),Z6178,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3686,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3993 u78 78) u93 93),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1141,(R (R Z4810 u78 78) u91 91),Z1141,Z1141⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5566 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2939 121),Z6546,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4301,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1436,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1436,Z1436⟩,⟨(R Z2268 u42 42),(R Z5794 u109 109),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6823,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z654,(R Z4498 u120 120),Z654,Z654⟩,⟨Z1803,(R (R Z5332 u93 93) u109 109),Z1803,Z1803⟩,⟨Z2584,Z5974,Z2584,Z2584⟩,⟨Z3539,Z7071,Z3539,Z3539⟩⟩,⟨⟨Z914,(R Z4680 u120 120),Z914,Z914⟩,⟨Z1973,(R Z5461 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2738 117),Z6270,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3741,(R Z7358 u46 46),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R (R Z7391 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z935,Z4686,Z935,Z935⟩,⟨Z1984,(R Z5476 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2743 117),Z6286,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4013 u78 78),(R Z7648 u46 46),(R u68 Z171 68)⟩,⟨Z1189,(R (R Z4817 u78 78) u93 93),Z1189,Z1189⟩,⟨(R u106 Z2164 106),(R (R Z5571 u93 93) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),Z6602,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4310 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1455,(R Z5199 u87 87),Z1455,Z1455⟩,⟨Z2274,(R Z5801 u127 127),Z2274,Z2274⟩,⟨(R Z3206 u128 128),(R Z6844 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z663,(R Z4509 u127 127),Z663,Z663⟩,⟨Z1815,(R Z5337 u93 93),Z1815,Z1815⟩,⟨Z2607,Z6006,Z2607,Z2607⟩,⟨Z3550,Z7087,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,(R Z7440 u46 46),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z4721,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2022,(R (R Z5498 u91 91) u127 127),Z2022,Z2022⟩,⟨(R u117 Z2785 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z225,(R Z4037 u78 78),(R (R Z7722 u64 64) u128 128),Z225⟩,⟨Z1299,(R Z4847 u78 78),Z1299,Z1299⟩,⟨(R u106 Z2187 106),(R Z5659 u120 120),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6678 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4353 u91 91) u120 120),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5233 u87 87) u93 93),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u106 Z2386 106),(R Z5826 u109 109),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3352,Z6904,Z3352,Z3352⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R Z4551 u127 127),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨(R u68 Z1853 68),Z5388,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2660,Z6074,Z2660,Z2660⟩,⟨Z3594,(R (R Z7162 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,(R (R Z7482 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R (R Z4779 u78 78) u87 87),Z1023,Z1023⟩,⟨Z2044,(R (R Z5528 u93 93) u120 120),Z2044,Z2044⟩,⟨(R u117 Z2844 117),Z6418,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4221 u87 87) u109 109),(R Z7764 u46 46),(R Z306 u15 15)⟩,⟨Z1328,(R Z4873 u78 78),Z1328,Z1328⟩,⟨Z2221,(R Z5702 u120 120),Z2221,Z2221⟩,⟨(R u121 Z3039 121),Z6721,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4398 u93 93),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1706,(R (R Z5289 u87 87) u109 109),Z1706,Z1706⟩,⟨Z2482,(R Z5847 u120 120),Z2482,Z2482⟩,⟨Z3415,Z6974,Z3415,Z3415⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4614,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 Z1907 117),(R Z5412 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2683,Z6130,Z2683,Z2683⟩,⟨Z3647,(R (R Z7237 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3886,Z7567,(R u4 Z153 4)⟩,⟨(R u86 Z1119 86),(R Z4797 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2079 u120 120),(R (R Z5555 u93 93) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2928 57),(R (R Z6492 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4266,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1397,(R Z4889 u78 78),Z1397,Z1397⟩,⟨Z2241,(R Z5737 u127 127),Z2241,Z2241⟩,⟨Z3102,Z6769,Z3102,Z3102⟩⟩,⟨⟨Z595,(R (R Z4420 u93 93) u127 127),Z595,Z595⟩,⟨Z1773,(R (R Z5311 u87 87) u127 127),Z1773,Z1773⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5867 u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,(R (R Z7036 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4647 u109 109) u127 127),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1961,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1961,Z1961⟩,⟨(R u53 Z2722 53),Z6210,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3721,Z7301,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z947,(R Z4693 u120 120),Z947,Z947⟩,⟨(R Z2001 u47 47),(R (R Z5481 u91 91) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2748 117),Z6298,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z175,(R (R Z4019 u78 78) u109 109),(R (R Z7666 u64 64) u128 128),Z175⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4821 u78 78) u93 93),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u106 Z2174 106),(R Z5575 u93 93),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2948 57),Z6634,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4327 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,(R (R Z5207 u87 87) u127 127),Z1472,Z1472⟩,⟨(R u106 Z2280 106),Z5809,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6859 u46 46),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4524 u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u4 Z1822 4),Z5354,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,Z6022,Z2611,Z2611⟩,⟨Z3569,Z7107,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R Z7449 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4729 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2027,(R (R Z5503 u91 91) u120 120),Z2027,Z2027⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6354,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z250,(R Z4041 u78 78),(R Z7730 u47 47),Z250⟩,⟨Z1305,(R Z4852 u78 78),Z1305,Z1305⟩,⟨Z2193,(R Z5676 u120 120),Z2193,Z2193⟩,⟨(R u57 Z3000 57),(R (R Z6690 u46 46) u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4361 u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z5257 u87 87) u127 127),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u79 Z2434 79),(R (R Z5831 u109 109) u127 127),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3359,(R (R Z6931 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z4594,(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨(R u68 Z1860 68),(R Z5394 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2665,Z6094,Z2665,Z2665⟩,⟨Z3603,(R (R Z7172 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3874,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2052,(R Z5533 u93 93),Z2052,Z2052⟩,⟨(R Z2880 u64 64),(R Z6438 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z334,(R Z4230 u87 87),(R (R Z7768 u64 64) u128 128),Z334⟩,⟨Z1336,(R (R Z4877 u78 78) u109 109),Z1336,Z1336⟩,⟨Z2225,(R Z5707 u127 127),Z2225,Z2225⟩,⟨Z3072,Z6732,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),(R Z4403 u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1736 u42 42),(R (R Z5294 u87 87) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2489,(R Z5851 u127 127),Z2489,Z2489⟩,⟨Z3422,(R (R Z6981 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4624 u109 109),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1925,(R Z5416 u127 127),Z1925,Z1925⟩,⟨Z2694,Z6150,Z2694,Z2694⟩,⟨Z3674,(R (R Z7256 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3963,(R (R Z7587 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u86 Z1124 86),(R (R Z4802 u78 78) u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2083,(R (R Z5559 u93 93) u109 109),Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z6510,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4289,(R (R Z7836 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1415 u32 32),(R (R Z4893 u78 78) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2249,(R (R Z5749 u120 120) u127 127),Z2249,Z2249⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6781,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z609,Z4478,Z609,Z609⟩,⟨Z1789,(R (R Z5323 u91 91) u120 120),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5871 u120 120) u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,Z7053,Z3489,Z3489⟩⟩,⟨⟨(R u86 Z891 86),Z4668,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1965,(R (R Z5450 u91 91) u120 120),Z1965,Z1965⟩,⟨(R u53 Z2728 53),Z6226,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3729,(R (R Z7331 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,Z7418,(R u1 Z16 1)⟩,⟨(R (R Z968 u87 87) u91 91),Z4699,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2008,(R (R Z5486 u91 91) u109 109),Z2008,Z2008⟩,⟨(R u117 Z2752 117),Z6318,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4024 u78 78),(R (R Z7681 u64 64) u128 128),(R u1 Z193 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2178 106),(R Z5579 u93 93),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2955 57),Z6654,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,(R (R Z4340 u91 91) u109 109),Z440,Z440⟩,⟨Z1507,(R (R Z5223 u87 87) u93 93),Z1507,Z1507⟩,⟨Z2287,Z5814,Z2287,Z2287⟩,⟨Z3317,(R (R Z6873 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z733 79),(R Z4537 u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1831 4),Z5364,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,Z6034,Z2635,Z2635⟩,⟨Z3581,(R (R Z7127 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z7466,Z35⟩,⟨(R u68 Z1006 68),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2032,(R (R Z5507 u91 91) u127 127),Z2032,Z2032⟩,⟨(R u53 Z2809 53),Z6378,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z258,(R (R Z4046 u78 78) u127 127),(R (R Z7753 u64 64) u128 128),Z258⟩,⟨Z1315,(R Z4856 u78 78),Z1315,Z1315⟩,⟨Z2209,(R (R Z5686 u109 109) u127 127),Z2209,Z2209⟩,⟨(R u57 Z3010 57),(R Z6702 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4367 u91 91) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1649 96),(R (R Z5277 u87 87) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,(R Z5835 u109 109),Z2454,Z2454⟩,⟨Z3382,(R Z6942 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z749 79),Z4604,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z5401,Z1871,Z1871⟩,⟨Z2671,(R (R Z6100 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3633,(R Z7198 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3878,Z7510,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1107 86),(R Z4788 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2058,(R Z5537 u93 93),Z2058,Z2058⟩,⟨(R u57 Z2916 57),Z6466,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4242 u87 87),(R (R Z7807 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1340,(R (R Z4881 u78 78) u109 109),Z1340,Z1340⟩,⟨Z2232,Z5722,Z2232,Z2232⟩,⟨(R Z3077 u64 64),Z6738,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4410 u93 93),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u106 Z1746 106),(R Z5300 u87 87),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2498,(R Z5856 u127 127),Z2498,Z2498⟩,⟨Z3428,(R Z6998 u47 47),Z3428,Z3428⟩⟩,⟨⟨Z811,(R (R Z4633 u109 109) u120 120),Z811,Z811⟩,⟨(R Z1946 u46 46),(R (R Z5422 u91 91) u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2707,(R (R Z6168 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3682,(R (R Z7282 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3989 u78 78) u91 91),(R (R Z7622 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u86 Z1128 86),(R (R Z4807 u78 78) u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 Z2102 57),(R (R Z5563 u93 93) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2936 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z384,Z4294,(R (R (R Z7841 u47 47) u64 64) u128 128),Z384⟩,⟨(R u96 Z1431 96),(R (R Z4897 u78 78) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2264 u42 42),(R Z5789 u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3158,(R (R Z6792 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z621 u15 15),Z4493,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1796,(R Z5328 u93 93),Z1796,Z1796⟩,⟨Z2576,Z5962,Z2576,Z2576⟩,⟨Z3501,(R Z7064 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u86 Z901 86),Z4676,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1970,(R (R Z5456 u91 91) u109 109),Z1970,Z1970⟩,⟨(R u53 Z2735 53),Z6250,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3737,(R (R Z7352 u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,Z7429,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4716 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2013,(R Z5491 u91 91),Z2013,Z2013⟩,⟨(R u53 Z2756 53),(R Z6334 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4029 u78 78),Z7692,(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),(R Z4842 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2183 106),(R (R (R Z5583 u93 93) u120 120) u127 127),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2976 121),(R (R Z6669 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4346 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z5228 u87 87) u93 93),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5819 u109 109) u120 120),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3331,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),Z4544,(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨(R u4 Z1837 4),(R Z5372 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2648,Z6050,Z2648,Z2648⟩,⟨Z3586,(R (R Z7136 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R Z7475 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4775 u78 78) u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2038,(R (R Z5524 u93 93) u109 109),Z2038,Z2038⟩,⟨(R u53 Z2819 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,(R (R Z4200 u87 87) u93 93),(R (R Z7758 u64 64) u128 128),Z281⟩,⟨Z1320,(R Z4869 u78 78),Z1320,Z1320⟩,⟨(R Z2214 u47 47),Z5693,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3014 57),(R (R Z6710 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4380 u93 93),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u1 Z1668 1),(R Z5283 u87 87),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5841,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3388,Z6961,Z3388,Z3388⟩⟩,⟨⟨Z758,Z4609,Z758,Z758⟩,⟨(R u53 Z1885 53),Z5405,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2677,Z6113,Z2677,Z2677⟩,⟨Z3641,Z7216,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3882,(R (R Z7530 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u86 Z1114 86),(R Z4793 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2067,(R (R Z5541 u93 93) u127 127),Z2067,Z2067⟩,⟨(R u57 Z2921 57),Z6486,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4250 u87 87) u127 127),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R Z1363 u31 31),(R (R Z4885 u78 78) u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2237,(R Z5730 u109 109),Z2237,Z2237⟩,⟨Z3098,(R (R Z6747 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z587 68),(R Z4416 u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1761,(R (R Z5306 u87 87) u127 127),Z1761,Z1761⟩,⟨(R Z2504 u128 128),(R Z5862 u127 127),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3455,(R (R Z7026 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z849 65),(R Z4641 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1950 u46 46),(R (R Z5426 u91 91) u93 93),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2716,Z6182,Z2716,Z2716⟩,⟨Z3691,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3996 u78 78) u93 93),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1151 u31 31),(R (R Z4811 u78 78) u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5567 u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2940 121),(R Z6558 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4302,(R (R Z7848 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u96 Z1438 96),(R Z4901 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2269 106),(R (R Z5795 u109 109) u127 127),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z655,Z4501,Z655,Z655⟩,⟨Z1805,(R Z5333 u93 93),Z1805,Z1805⟩,⟨Z2585,Z5978,Z2585,Z2585⟩,⟨Z3540,Z7072,Z3540,Z3540⟩⟩,⟨⟨Z917,Z4681,Z917,Z917⟩,⟨Z1974,(R Z5462 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2739 117),Z6274,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3756,(R (R Z7361 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29913 ok29913)
