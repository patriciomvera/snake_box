import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s29722 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3277145) (lf 855775194034716710) (lf 548869)) (node (lf 3825541159) (lf 9372062969021915398174) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 9298276025712291807322) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8117450174931155845132) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 927828393717252126) (lf 882808886426894396) (lf 13624270987)) (node (lf 26941189316623) (lf 14362001460) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443449493) (lf 1022405086409916438) (lf 16443449493) (lf 16443449493)) (node (lf 8389566565) (lf 1153030365788028942) (lf 8389566565) (lf 8389566565))) (node (node (lf 47832447000599) (lf 13825515598) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 131953878499386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 140752723509296) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 140747421237268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18144022421519) (lf 138547391594598) (lf 18144022421519) (lf 18144022421519)) (node (lf 5570617411) (lf 16643981414) (lf 5570617411) (lf 5570617411)) (node (lf 66528037642341) (lf 5903597691702104670220) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522851) (lf 828750298675085344) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1597587) (lf 3539301) (lf 7231970450385677025328) (lf 1597587)) (node (lf 15637815465) (lf 9150503889449974857772) (lf 15637815465) (lf 15637815465)) (node (lf 1062970472097464460) (lf 1022399588180606988) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040714415) (lf 1153002877996924942) (lf 16040714415) (lf 16040714415))) (node (node (lf 43433863553039) (lf 963864887183458348) (lf 1153042463503122492) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 1135026961187029044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 1022407286104293408) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 6493974571253223391252) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893719) (lf 16643981319) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 8855401027962940342330) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 124807186874428) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358953151) (lf 1153012774138593302) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014166282391) (lf 981871586225602590) (lf 105014166282391) (lf 105014166282391)) (node (lf 56630687899719) (lf 8043744298613848326220) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150666052578913616040) (lf 8117234002149041668108) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260721) (lf 891800692518862880) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1171591) (lf 3482023) (lf 990888681353740336) (lf 1171591)) (node (lf 26941055082509) (lf 9371783754641110941742) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855776895118) (lf 1022398488803180558) (lf 130855776895118) (lf 130855776895118)) (node (lf 1153054011597586608) (lf 720654012013346830) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2214731791) (lf 425989) (lf 972885277960503364) (lf 2214731791)) (node (lf 132503030849681) (lf 1135009369000722486) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076770979996205891734) (lf 140754333990944) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956299993) (lf 8117360107336654782484) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14564139161) (lf 1117004866700378188) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 125358016593996) (lf 68723570860077) (lf 68723570860077)) (node (lf 17181671584) (lf 1022438074846249028) (lf 17181671584) (lf 17181671584)) (node (lf 1157564759124410608) (lf 846759199626461206) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 11476967587) (lf 10604036126) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 9371909873022863589454) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 7969714092754625363980) (lf 1941675) (lf 1941675)) (node (lf 3522875) (lf 7010510435711887654948) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646725) (lf 3416479) (lf 972878680488017976) (lf 1646725)) (node (lf 130304812916909) (lf 8855419035764380090414) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728707) (lf 140754333843470) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 6936804512115580141582) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 117656804573238) (lf 1044956066809086032) (lf 1204243)) (node (lf 31339638579237) (lf 981902372551442486) (lf 31339638579237) (lf 31339638579237)) (node (lf 136903762043033) (lf 1022425978204897318) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302006923448) (lf 855765298430066708) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 2214764557) (lf 1144031962157006934) (lf 2214764557) (lf 2214764557)) (node (lf 34638576082975) (lf 131955757547606) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108474179749) (lf 17181925456) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260687) (lf 1153049058022850582) (lf 3260687) (lf 3260687))) (node (node (lf 1026915284114751620) (lf 9298086841542593069086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107553867) (lf 9371927891819419615318) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 792710506539778060) (lf 7315693645) (lf 7315693645)) (node (lf 3440975) (lf 882795692287361060) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 990883183661285414) (lf 548883)) (node (lf 7046766629) (lf 981879282806980652) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 1135032458745266276) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 8117540246923703418892) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167521805) (lf 1026907585519583262) (lf 1153029269363392572) (lf 5167521805)) (node (lf 91277957943850287122169894) (lf 16107044916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443285653) (lf 1130506870629826582) (lf 16443285653) (lf 16443285653)) (node (lf 16712114405) (lf 1153040261392826382) (lf 16712114405) (lf 16712114405))) (node (node (lf 84023517546404981246148614) (lf 14630469637) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 7600977394952135344186) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810651) (lf 1022425979412856888) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345131228) (lf 6789122477532624715798) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52229017165839) (lf 1144050653720461432) (lf 52229017165839) (lf 52229017165839)) (node (lf 14161600707) (lf 138554572243056) (lf 14161600707) (lf 14161600707)) (node (lf 108807751488355205353373736) (lf 1152999579327774732) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227943) (lf 846764696245076000) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106501) (lf 3457383) (lf 8117414165925346115632) (lf 106501)) (node (lf 3154485291) (lf 981880382318608430) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784583) (lf 1022418279878557708) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992432) (lf 6936651389728249266190) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81605370723245044590043142) (lf 1116987274514333740) (lf 990896377800818750) (lf 81605370723245044590043142)) (node (lf 8781505959233624260750) (lf 131948912361524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641372183) (lf 1022420480244023328) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 720657309608706068) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825475609) (lf 16912539772) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559979) (lf 9150566947541339553850) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232641437727) (lf 138001326522428) (lf 52232641437727) (lf 52232641437727)) (node (lf 9445881521099734106302) (lf 6936804516513626652694) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 104464343359638) (lf 102265185058846) (lf 104464343359638) (lf 104464343359638)) (node (lf 98531217821735768226848774) (lf 1026932872072429644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 6789077436038792790028) (lf 892971) (lf 892971)) (node (lf 3424565) (lf 990879885126402080) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3473779) (lf 7010609525898806263864) (lf 139271)) (node (lf 90673421238059478307651620) (lf 119858445107246) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523155985) (lf 1022413881966198798) (lf 44535523155985) (lf 44535523155985)) (node (lf 958515) (lf 6789149494732342476814) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 117656670355508) (lf 1153049061109858372) (lf 3288473613)) (node (lf 1080961229026328744) (lf 14630469686) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426882073) (lf 1022420480512458788) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956283625) (lf 828743700665794580) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 745531) (lf 1026933973664432206) (lf 745531) (lf 745531)) (node (lf 8389107765) (lf 138552156323916) (lf 8389107765) (lf 8389107765)) (node (lf 843875) (lf 124807857963078) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 855766398881218582) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 139648580960286) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 9298140911126400680014) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 1153009474932572172) (lf 1958059) (lf 1958059)) (node (lf 3195205) (lf 7231916400593078714404) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384601) (lf 3539325) (lf 140749837041720) (lf 1384601)) (node (lf 130304812884109) (lf 102258474139700) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 1022413882368851988) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8117396132835138928654) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 8926314550) (lf 990910671586295896) (lf 10134659219)) (node (lf 31339638464533) (lf 1026940568519524406) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 1022438072832983078) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 882786896194338836) (lf 1040507) (lf 1040507))) (node (node (lf 6241394701) (lf 1135026961791287386) (lf 6241394701) (lf 6241394701)) (node (lf 69823216672815) (lf 125358956118106) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003056068993060733092) (lf 140752723837016) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326229) (lf 6936768493214165762080) (lf 3326229) (lf 3326229))) (node (node (lf 56628540203047) (lf 9150548917749667250206) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 1080981565830119510) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 7969822179145682452492) (lf 7315497005) (lf 7315497005)) (node (lf 3211601) (lf 140748494979108) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1153049059096592422) (lf 1204357)) (node (lf 11342766245) (lf 117659287601196) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 9372063007504822370404) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 1153042460281896972) (lf 8523735119) (lf 8523735119))) (node (node (lf 112711552835723) (lf 1144001175697211422) (lf 103360401899580) (lf 112711552835723)) (node (lf 105015240155303) (lf 927853678659469364) (lf 105015240155303) (lf 105015240155303)) (node (lf 1098997070428668052) (lf 1022435872735952918) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007269) (lf 1153049057485979662) (lf 2007269) (lf 2007269))) (node (node (lf 7895918115861830975622) (lf 835589) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 66524279136281) (lf 9371864826031473524794) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 1022438074040942648) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 8117288050842128351254) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6375596055) (lf 7527055295275178770462) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 139654889193596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899561) (lf 6124985642184786214924) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391789) (lf 8560136014899087638560) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155205) (lf 3359083) (lf 8117423173124600873008) (lf 1155205)) (node (lf 11745468587) (lf 963865983540707374) (lf 11745468587) (lf 11745468587)) (node (lf 52232104501263) (lf 124803965648908) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419347177) (lf 675618015739559950) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113811198828687) (lf 918829990421299246) (lf 1044939574134685758) (lf 113811198828687)) (node (lf 62125695688721) (lf 1135039055815114804) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748119) (lf 124805307826208) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 8560009907512451268628) (lf 2039929) (lf 2039929))) (node (node (lf 10805780631) (lf 17046757502) (lf 10805780631) (lf 10805780631)) (node (lf 1126004373065261234) (lf 9298185936127558189114) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12913288357382577569822) (lf 1022438074443595838) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 17249067261) (lf 7969822184643240591382) (lf 17249067261) (lf 17249067261))) (node (node (lf 1318945) (lf 8043618172535514284062) (lf 1318945) (lf 1318945)) (node (lf 927851487757353094) (lf 1117004865827815500) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811083) (lf 675616916227932172) (lf 811083) (lf 811083)) (node (lf 3424567) (lf 8560262115688654241824) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1106053) (lf 3375481) (lf 1153024871048380472) (lf 1106053)) (node (lf 103915728511147) (lf 136351119769646) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396576851988690042896) (lf 1022424877082640398) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811091) (lf 747675609777618958) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 136347495333895) (lf 972886377472131142) (lf 5436219409)) (node (lf 1466419) (lf 16643981366) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 1044959919126413348) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185305) (lf 1153022669609173012) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 499745) (lf 1144027563506122759) (lf 499745) (lf 499745)) (node (lf 138551150198956) (lf 13825261646) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876069) (lf 1044959921408114758) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 990874387568263190) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 9150503881753393463326) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 1117005965339443278) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 7231862344203410636812) (lf 1663147) (lf 1663147)) (node (lf 3162439) (lf 7305739405685070168100) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 3441023) (lf 990893079400251448) (lf 1138699)) (node (lf 8707709976289488486540) (lf 136347495350324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352149) (lf 1022425976996937748) (lf 14564352149) (lf 14564352149)) (node (lf 1859795) (lf 7969840194643703595022) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 138547391594550) (lf 1044956066809102428) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 1144046255204073526) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6376087635) (lf 828759095103651888) (lf 6376087635) (lf 6376087635)) (node (lf 2089211) (lf 990873288056635412) (lf 2089211) (lf 2089211))) (node (node (lf 6241624085) (lf 1117018060839911524) (lf 6241624085) (lf 6241624085)) (node (lf 140200551866527) (lf 138553095848026) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 1044959922884509788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277079) (lf 8117360113933724549152) (lf 3277079) (lf 3277079))) (node (node (lf 783718705347707014) (lf 8855419026968287068190) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698504387) (lf 9372062999808240975958) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 7010609501709550452748) (lf 16175177901) (lf 16175177901)) (node (lf 3342673) (lf 6936804525309719674918) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204363) (lf 3391845) (lf 828759094768107568) (lf 1204363)) (node (lf 11879653541) (lf 136350985551916) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 9372081032898448162936) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 6789068429939049660430) (lf 16175194319) (lf 16175194319))) (node (node (lf 918828891447050372) (lf 94566925910060) (lf 972880879913992252) (lf 918828891447050372)) (node (lf 131403519221903) (lf 1135020364117164084) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232775721043) (lf 137998776385558) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147479) (lf 8117243013746342936596) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (node (lf 16644513944) (lf 9150512904345811009594) (lf 16644513944) (lf 16644513944)) (node (lf 16980353229) (lf 140752723574840) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 6936723451720333836310) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 52228882882575) (lf 1116979577059967006) (lf 52228882882575) (lf 52228882882575)) (node (lf 13758963909) (lf 927853680270098508) (lf 13758963909) (lf 13758963909)) (node (lf 1117024664621449384) (lf 7010429357724455305228) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408175) (lf 8560145022098342395936) (lf 3408175) (lf 3408175)))) (node (node (node (lf 122887) (lf 3375473) (lf 1153030368069730352) (lf 122887)) (node (lf 12550758563) (lf 102266258800686) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 124803965763596) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014896) (lf 6936696425724523053070) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7600842271574581174406) (lf 1080959577006932014) (lf 8560181070686570725444) (lf 7600842271574581174406)) (node (lf 97318524526761) (lf 12482723894) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804116066455) (lf 124805307940896) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 7010510426915794632724) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 1026932871938015237) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 9372062984415078187066) (lf 1548349) (lf 1548349)) (node (lf 17248755873) (lf 140754334236734) (lf 17248755873) (lf 17248755873)) (node (lf 141304224751857) (lf 7010609507207108591638) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 88521290481808) (lf 113260301500446) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 963883576800755790) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 6789122472035066576908) (lf 1958125) (lf 1958125)) (node (lf 3359035) (lf 1044923081460269088) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646727) (lf 3187075) (lf 7969876246530466807864) (lf 1646727)) (node (lf 103915460059277) (lf 9371864819434403758126) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 1022435872199081998) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7305703364793423233038) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 112159112134710) (lf 1153049061244076102) (lf 10805715085)) (node (lf 3557187603) (lf 1144026463994478646) (lf 3557187603) (lf 3557187603)) (node (lf 14564384969) (lf 1022418281623388198) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 8117414150532183326740) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 761877) (lf 1080981567239487574) (lf 761877) (lf 761877)) (node (lf 1564735) (lf 139651802185806) (lf 1564735) (lf 1564735)) (node (lf 107598382910851810972958756) (lf 124809334456400) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195149) (lf 990874387702579222) (lf 3195149) (lf 3195149))) (node (node (lf 125905692598437) (lf 8043708244528061857822) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638143177) (lf 8412697199984778100822) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 7010555458514021908492) (lf 8389533805) (lf 8389533805)) (node (lf 3342663) (lf 1153022670682914852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597722763) (lf 10603446277) (lf 1153049060304551992) (lf 9597722763)) (node (lf 26941189349415) (lf 1080966172666970164) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443482329) (lf 124804502634516) (lf 16443482329) (lf 16443482329)) (node (lf 2007157) (lf 855762000834707470) (lf 2007157) (lf 2007157))) (node (node (lf 3556974613) (lf 963872583764852794) (lf 3556974613) (lf 3556974613)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (node (lf 137453719216330) (lf 124806381568048) (lf 137453719216330) (lf 137453719216330)) (node (lf 14020088513050675347548) (lf 8117540251321749930004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214846487) (lf 1144039658738401380) (lf 2214846487) (lf 2214846487)) (node (lf 139650796044446) (lf 136354743648356) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500755045) (lf 17181728862) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490077) (lf 6936804522011184791584) (lf 3490077) (lf 3490077))) (node (node (lf 95668720124038) (lf 1080950779504541726) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921925) (lf 9298185953719744233562) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484301) (lf 8560136003903971360780) (lf 16980484301) (lf 16980484301)) (node (lf 3490135) (lf 8117396146029278461990) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155659) (lf 3342681) (lf 8117423167627042734118) (lf 155659)) (node (lf 7046766631) (lf 9372080983420424912926) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 9372063002007264231514) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211047) (lf 1153029266142167052) (lf 7584211047) (lf 7584211047))) (node (node (lf 909820592747806859) (lf 963857190602063902) (lf 7969876248729490063420) (lf 909820592747806859)) (node (lf 34637904994319) (lf 14630469684) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443482309) (lf 1022408384944848918) (lf 16443482309) (lf 16443482309)) (node (lf 8389566517) (lf 990869989521752078) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447049751) (lf 14362001413) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 136351925076026) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241869901) (lf 140754334122032) (lf 6241869901) (lf 6241869901)) (node (lf 141304224719037) (lf 1153049057888632852) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 34636831121431) (lf 139647037456486) (lf 34636831121431) (lf 34636831121431)) (node (lf 13356277955) (lf 16912449638) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 6789041407241773760524) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195173) (lf 1153022670414479392) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3359079) (lf 7305757426680649449520) (lf 1597603)) (node (lf 15637881001) (lf 9298077842039919706156) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 1022405085738827788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 5903633721598635327502) (lf 1974385) (lf 1974385))) (node (node (lf 43433863667727) (lf 981879285692973100) (lf 1044938474623057980) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 125351171489844) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426915254343) (lf 1022408385615937568) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798679) (lf 6789122476433113088020) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797333) (lf 16912449541) (lf 2214797333) (lf 2214797333)) (node (lf 4228358203) (lf 9150548933142830039098) (lf 4228358203) (lf 4228358203)) (node (lf 52232909873183) (lf 1022435875286089788) (lf 52232909873183) (lf 52232909873183)) (node (lf 141304358887615) (lf 6936768487716607623190) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014166282383) (lf 86868264140830) (lf 105014166282383) (lf 105014166282383)) (node (lf 56630687948871) (lf 981896875798642764) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 666609716973174796) (lf 909421) (lf 909421)) (node (lf 3309873) (lf 8117459193125526880288) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3359091) (lf 8560280138883256778800) (lf 1237127)) (node (lf 33538393350157) (lf 112161863598126) (lf 33538393350157) (lf 33538393350157)) (node (lf 130855776862350) (lf 1022399588314824718) (lf 130855776862350) (lf 130855776862350)) (node (lf 974965) (lf 8560009904213916385294) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 1089588) (lf 8560262135479863541828) (lf 3288473615)) (node (lf 132503030833321) (lf 13690830902) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108004270018969750) (lf 1022408385884373028) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956299961) (lf 792714904586289172) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 483359) (lf 1135019265209892940) (lf 483359) (lf 483359)) (node (lf 8389107771) (lf 13691043916) (lf 8389107771) (lf 8389107771)) (node (lf 17181638816) (lf 124807723860036) (lf 17181638816) (lf 17181638816)) (node (lf 3260675) (lf 1153024868766679062) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 131951999451166) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 981897975310270542) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 8117288045344570212364) (lf 1958115) (lf 1958115)) (node (lf 3350935) (lf 1153012775078117412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253521) (lf 3441021) (lf 990893079265935416) (lf 1253521)) (node (lf 130304007577741) (lf 9371927869829187059758) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 1022405086275698708) (lf 1728659) (lf 1728659)) (node (lf 2056439) (lf 7305739393590442262542) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 119855693643830) (lf 140752253059152) (lf 1543675923)) (node (lf 33538930286629) (lf 1026938369496236086) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777865) (lf 91266109538342) (lf 1777865) (lf 1777865)) (node (lf 9445854496202495295672) (lf 8117423157731438084116) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4093911061) (lf 1026940570734198874) (lf 4093911061) (lf 4093911061)) (node (lf 69823216705583) (lf 136353804124246) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 1022438076188426328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326223) (lf 6493992592248802672672) (lf 3326223) (lf 3326223))) (node (node (lf 1026915284316102788) (lf 9371873817837565493278) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13893214411) (lf 1026938369630568534) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 1153018271025725452) (lf 7315693613) (lf 7315693613)) (node (lf 3457359) (lf 1044925280483409956) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 140748629082150) (lf 548899)) (node (lf 3825606697) (lf 11543167020) (lf 3825606697) (lf 3825606697)) (node (lf 100344827885064449117683724) (lf 1144039658134224996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735143) (lf 1153040261258608652) (lf 8523735143) (lf 8523735143))) (node (node (lf 5167751181) (lf 86870479126558) (lf 7969885255928744820796) (lf 5167751181)) (node (lf 91277957943850287122137102) (lf 16643981364) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269854691524) (lf 1022424877619511318) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2040053) (lf 990869989656068110) (lf 2040053) (lf 2040053))) (node (node (lf 118208171548823) (lf 14630821978) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 7896125300132025040954) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853197) (lf 124806918438968) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131196) (lf 6936696430122569564182) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52231030448159) (lf 94568603549726) (lf 52231030448159) (lf 52231030448159)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 5534689831825006821388) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260711) (lf 7969840204539308245024) (lf 3260711) (lf 3260711)))) (node (node (node (lf 172037) (lf 3506535) (lf 846773493277622320) (lf 172037)) (node (lf 3959791659) (lf 1080959575597154350) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 1022420478901846028) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 7010438366023221690382) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124972175) (lf 1135001673023848492) (lf 8117540274411494113342) (lf 113810124972175)) (node (lf 1450033) (lf 136347495743540) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1022421579755667488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 7969714097152671875092) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959257) (lf 17046683653) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648939) (lf 9298140900131284402234) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825364418591) (lf 1044959920737026108) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153061709118619838) (lf 7231952421693516349462) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 104464343359630) (lf 7527109338470707314718) (lf 104464343359630) (lf 104464343359630)) (node (lf 118211393167559) (lf 8855464088253328293964) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 6936651388628737638412) (lf 909411) (lf 909411)) (node (lf 3473717) (lf 87967239110688) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598033) (lf 3506547) (lf 7969840217733447778360) (lf 598033)) (node (lf 90673421238059478307651596) (lf 125356003328046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434513) (lf 1022418280012775438) (lf 62127843434513) (lf 62127843434513)) (node (lf 974947) (lf 6936723447322287325198) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 119855827861556) (lf 990900775847329862) (lf 5435957261)) (node (lf 1080961229026328720) (lf 15301640246) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1549304248486510664) (lf 1022421580024102948) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 141303956283577) (lf 7969822183543728963604) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107389983) (lf 1080977169192976462) (lf 6107389983) (lf 6107389983)) (node (lf 8389107757) (lf 139651667968076) (lf 8389107757) (lf 8389107757)) (node (lf 1876195) (lf 1022435875957178438) (lf 1876195) (lf 1876195)) (node (lf 3383707) (lf 1153025968278323222) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 7896125284738862252062) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 9371927887421373104206) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 6493992581253686394892) (lf 1859787) (lf 1859787)) (node (lf 3227973) (lf 792723700679311396) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646745) (lf 3359103) (lf 8117540271112959230008) (lf 1646745)) (node (lf 6936768500368374268044) (lf 442420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 1022418280415428628) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 828740403070435342) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 9060532278) (lf 8560280160873489334360) (lf 12013707411)) (node (lf 33538661720085) (lf 119853613269046) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711884953) (lf 1044959919260631078) (lf 16711884953) (lf 16711884953)) (node (lf 1007707) (lf 8117450179329202356244) (lf 1007707) (lf 1007707))) (node (node (lf 6241624097) (lf 125353251881060) (lf 6241624097) (lf 6241624097)) (node (lf 69823216672799) (lf 14630568026) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074083391570215076) (lf 140754334449752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162391) (lf 7010555469509138186272) (lf 3162391) (lf 3162391))) (node (node (lf 88858040197222780681601030) (lf 9298122870339612098590) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 1117010363385954390) (lf 13893198019) (lf 13893198019)) (node (lf 16175177957) (lf 8117396131735627300876) (lf 16175177957) (lf 16175177957)) (node (lf 3244369) (lf 6789194543922755797030) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 6936804530807277813808) (lf 1335429)) (node (lf 11879653543) (lf 119858310889516) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 1144046255204073574) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735087) (lf 140746884366348) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552868493) (lf 1144001175831429150) (lf 1044938474622943292) (lf 112711552868493)) (node (lf 97318524477583) (lf 981896874993221684) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269451923604) (lf 1022438071759241238) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023543) (lf 6789077440436839301140) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 1089638) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 7896134307331279798330) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810637) (lf 101161714303032) (lf 1810637) (lf 1810637)) (node (lf 2089087) (lf 720658410059857942) (lf 2089087) (lf 2089087))) (node (node (lf 4228112399) (lf 8855220868584682405918) (lf 4228112399) (lf 4228112399)) (node (lf 11953940561512800755716) (lf 7896134317226884448332) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136905372803273) (lf 6493920523659648335884) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 1153024869437767712) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1220741) (lf 3391851) (lf 882802289357127728) (lf 1220741)) (node (lf 11611234467) (lf 981880382318624814) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465414) (lf 1022435872064864268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419347121) (lf 1153003977508569102) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6420178585566483398790) (lf 963865986695086126) (lf 140750239809598) (lf 6420178585566483398790)) (node (lf 91882494582086001678942224) (lf 1144046255204073524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 1022435873407041568) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 1153009475469443092) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416393367) (lf 927853682350473292) (lf 12416393367) (lf 12416393367)) (node (lf 1126004373065261226) (lf 9371972912422530613306) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 17248788697) (lf 1130524465500487742) (lf 17248788697) (lf 17248788697)) (node (lf 141304358969585) (lf 8117396137233185439766) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1297054836638023696) (lf 8855274911780210950174) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 963880284776317062) (lf 9298276018015710412876) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811051) (lf 1153003977374351372) (lf 811051) (lf 811051)) (node (lf 3473719) (lf 990879885260718112) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187975) (lf 3408249) (lf 855785089639366712) (lf 1187975)) (node (lf 97318390292621) (lf 138550143057966) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 1022425976594284558) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 1153012773601722382) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 138547391594548) (lf 990900775981645894) (lf 9731956877)) (node (lf 3691421747) (lf 16912449590) (lf 3691421747) (lf 3691421747)) (node (lf 12691900403601495359512) (lf 140752723410980) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185273) (lf 7010609506107596963860) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 761889) (lf 1144027564110495822) (lf 761889) (lf 761889)) (node (lf 16912982202) (lf 131955220676686) (lf 16912982202) (lf 16912982202)) (node (lf 57731139018789) (lf 140752723689542) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 82469680971798) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 9298077834343338311710) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 1144027563506319438) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 738667310071709708) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3211591) (lf 8117396144929766834212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006739467) (lf 3473791) (lf 8560280143281303289912) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 12482723892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832787653) (lf 124804502519828) (lf 14832787653) (lf 14832787653)) (node (lf 1859763) (lf 8117414147233648443406) (lf 1859763) (lf 1859763))) (node (node (lf 945853788350218387) (lf 139647037456438) (lf 140752253075548) (lf 945853788350218387)) (node (lf 31339772796967) (lf 1144050653250650166) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 1022418282294476848) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056411) (lf 81370169344020) (lf 2056411) (lf 2056411))) (node (node (lf 6241624077) (lf 1117018059967332359) (lf 6241624077) (lf 6241624077)) (node (lf 140200551768223) (lf 139652607492186) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 140752723869788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293463) (lf 792721501656055840) (lf 3293463) (lf 3293463))) (node (node (lf 783718705347707014) (lf 9150566932148176764958) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698504331) (lf 9372081014206750490710) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 7969840193544191967244) (lf 16980484325) (lf 16980484325)) (node (lf 3359063) (lf 7010591501604692099110) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3424613) (lf 8560118009296671146032) (lf 1335435)) (node (lf 12416524453) (lf 138550008840236) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097464516) (lf 124805710831654) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194287) (lf 6936642382528994508814) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828891648401540) (lf 11543085061) (lf 1153040264479834172) (lf 918828891648401540)) (node (lf 105015105904783) (lf 1135024762163740724) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106587207) (lf 1044959918186889238) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 675621314274443284) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910037) (lf 16107233392) (lf 1677910037) (lf 1677910037)) (node (lf 136351858360472) (lf 9371873833230728282170) (lf 136351858360472) (lf 136351858360472)) (node (lf 52232909938767) (lf 140754334187576) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544365527102) (lf 7305658333195195957270) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 52231030431767) (lf 10603642910) (lf 52231030431767) (lf 52231030431767)) (node (lf 15369609413) (lf 8855365009061525962828) (lf 15369609413) (lf 15369609413)) (node (lf 1080992018976014504) (lf 7231790286609372577804) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3457327) (lf 1153025968949411872) (lf 3457327) (lf 3457327)))) (node (node (node (lf 188423) (lf 3408241) (lf 990888681219424304) (lf 188423)) (node (lf 12550758539) (lf 7600896323561772761134) (lf 12550758539) (lf 12550758539)) (node (lf 130855776895174) (lf 1044959917515800588) (lf 130855776895174) (lf 130855776895174)) (node (lf 1085498367919587504) (lf 7010483402019495477262) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7600842271574514024582) (lf 1116988374025961518) (lf 972885277557784644) (lf 7600842271574514024582)) (node (lf 97318524526737) (lf 963872580610506806) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108004270019068102) (lf 137999447474208) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543863466033208) (lf 1153012774004375572) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877013) (lf 1026932874152804428) (lf 14563877013) (lf 14563877013)) (node (lf 4094124085) (lf 113263388508236) (lf 4094124085) (lf 4094124085)) (node (lf 17181671640) (lf 1022425980218163268) (lf 17181671640) (lf 17181671640)) (node (lf 17249050873) (lf 7305757412386998288406) (lf 17249050873) (lf 17249050873))) (node (node (lf 2617548835) (lf 117658348077086) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 8855401038958056620110) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 6936696424625011425292) (lf 1941731) (lf 1941731)) (node (lf 3391803) (lf 140748226543648) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187973) (lf 3219847) (lf 891813886658396216) (lf 1187973)) (node (lf 103915728511141) (lf 8855364992568851546158) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 1022438071222370318) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 792711605111881742) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 113258623778870) (lf 118753564754000) (lf 11879456909)) (node (lf 3959873587) (lf 963883575726948406) (lf 3959873587) (lf 3959873587)) (node (lf 16711885015) (lf 1022420480646676518) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 846758100114833428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 499725) (lf 1117010364258517078) (lf 499725) (lf 499725)) (node (lf 34638576148527) (lf 119861129461846) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 15234482256) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162383) (lf 1153042460952985622) (lf 3162383) (lf 3162383))) (node (node (lf 774711505958748292) (lf 927828391502659614) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 7231916387398939181068) (lf 7584194637) (lf 7584194637)) (node (lf 3375437) (lf 846766896207855652) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11476770955) (lf 10604290078) (lf 8117423179721670639676) (lf 11476770955)) (node (lf 34637904994347) (lf 1116994970222805044) (lf 34637904994347) (lf 34637904994347)) (node (lf 14832836757) (lf 1044959918052671508) (lf 14832836757) (lf 14832836757)) (node (lf 8389599349) (lf 1153025967741452302) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836929063844724740) (lf 13690830853) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307680279) (lf 119859250413626) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126020867820241098) (lf 990888681689284656) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14020088513050675347516) (lf 990873288190951444) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214846479) (lf 131950321729638) (lf 2214846479) (lf 2214846479)) (node (lf 1144019321196232862) (lf 138553766936676) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642343) (lf 17181925470) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178785) (lf 828750297735561248) (lf 3178785) (lf 3178785))) (node (node (lf 1384489) (lf 1116979577060376606) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 1080983764853375066) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484269) (lf 1153024868095590412) (lf 16980484269) (lf 16980484269)) (node (lf 3178841) (lf 8560118003799113007142) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286731) (lf 3359067) (lf 1153025969352065062) (lf 286731)) (node (lf 3288670245) (lf 95669054717996) (lf 3288670245) (lf 3288670245)) (node (lf 59928820162573) (lf 9372081016405773746266) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523751535) (lf 990868890010124300) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 963857190736281630) (lf 8117450201319434911804) (lf 1155085)) (node (lf 25841409253391) (lf 15301640244) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832672917) (lf 1022418280549646358) (lf 14832672917) (lf 14832672917)) (node (lf 7852564533) (lf 140747018469390) (lf 7852564533) (lf 7852564533))) (node (node (lf 84022336846697872777953286) (lf 14362386518) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730988573316399126) (lf 138550948364346) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369947) (lf 846777891659677752) (lf 8389369947) (lf 8389369947)) (node (lf 141304224653501) (lf 6125039690877872898070) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52229017165847) (lf 1135039056419192944) (lf 52229017165847) (lf 52229017165847)) (node (lf 13624713411) (lf 17046683750) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 8117206980551277395980) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 7010609512704666730528) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 846773492338098224) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 11677368366) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062970472097415308) (lf 1022407284762116108) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129454063665) (lf 6493929531958414721038) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81604190059559036492267526) (lf 1026915281966759980) (lf 140750105591868) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 1080989262411497524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 1022413883174158368) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 6936696429023057936404) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410069) (lf 16912523388) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 9371909862027747311674) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451359) (lf 1022438074309378108) (lf 69825364451359) (lf 69825364451359)) (node (lf 140204310388927) (lf 792716004097916950) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014031999119) (lf 1116979577059983390) (lf 105014031999119) (lf 105014031999119)) (node (lf 98530627489893313900199942) (lf 8855419052257054507084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 8559955859918876213260) (lf 893027) (lf 893027)) (node (lf 3375413) (lf 891800693458386976) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1153042462697816112) (lf 1368199)) (node (lf 33538124849165) (lf 113261375242286) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071970524325265550) (lf 1022405085873045518) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958563) (lf 1153009475066789902) (lf 958563) (lf 958563))) (node (node (lf 5435957263) (lf 1105972) (lf 1153042464039993412) (lf 5435957263)) (node (lf 132503030833297) (lf 13825065014) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108003719927611542) (lf 1022413883442593828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775456441) (lf 1153018271562596372) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 745503) (lf 963883579015348302) (lf 745503) (lf 745503)) (node (lf 4094074925) (lf 131955086458956) (lf 4094074925) (lf 4094074925)) (node (lf 140752254075040) (lf 140752723673156) (lf 140752254075040) (lf 140752254075040)) (node (lf 3416479) (lf 855766397941694486) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 136350046027806) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 8855419053356566134862) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 720652912501719052) (lf 2056431) (lf 2056431)) (node (lf 3547567) (lf 6789194542823244169252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 3473789) (lf 101161378644024) (lf 1384593)) (node (lf 103915460010125) (lf 1080959575597563950) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 1022407285298987028) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 828740402130911246) (lf 2023651) (lf 2023651))) (node (node (lf 172051) (lf 119855827861558) (lf 17180639312) (lf 172051)) (node (lf 33538930286613) (lf 117654589980726) (lf 33538930286613) (lf 33538930286613)) (node (lf 2040025) (lf 124805710479398) (lf 2040025) (lf 2040025)) (node (lf 2056315) (lf 8560145015501272629268) (lf 2056315) (lf 2056315))) (node (node (lf 6241394709) (lf 1080983766262743130) (lf 6241394709) (lf 6241394709)) (node (lf 69823216705567) (lf 138552827412566) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229092) (lf 124809066037336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 6789140497428692369440) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 8043744273325080887326) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 8855464093750886432854) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 6936804511016068513804) (lf 8389501005) (lf 8389501005)) (node (lf 3490127) (lf 972867685774458916) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 1153042462026727462) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 102266124582956) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 9372026978707803340900) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 990868890144440332) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017446539126980612) (lf 1116979577932939294) (lf 8117459208518689669180) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 16912449588) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990910679371776148) (lf 1022425977131155478) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549861) (lf 1153042460416114702) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171532435) (lf 15301640197) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279136309) (lf 8855355991966666555450) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 1022435875017654328) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 7010483406417541988374) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080563215) (lf 9371720695450234617886) (lf 2080563215) (lf 2080563215)) (node (lf 11953832472922519257092) (lf 138555109113976) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789388489) (lf 5903624713299868942348) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 8117414157129253093408) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3539303) (lf 8560136023695180660784) (lf 303109)) (node (lf 3154468899) (lf 1116988373152989230) (lf 3154468899) (lf 3154468899)) (node (lf 52232238784527) (lf 1022424876948422668) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419363561) (lf 7305586271203111387150) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 113811198713999) (lf 95666437521454) (lf 990896377935134782) (lf 113811198713999)) (node (lf 62125695688749) (lf 138546787434548) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 1022424878290599968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 8117288049742616723476) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 17046741118) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276715) (lf 9371927876426256826426) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364353055) (lf 140752723607612) (lf 69825364353055) (lf 69825364353055)) (node (lf 1153061709118554302) (lf 7305739397988488773654) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 855771900802154638) (lf 7600896314765679738910) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118211393151171) (lf 9150611993433217990732) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 7010438364923710062604) (lf 909387) (lf 909387)) (node (lf 3522869) (lf 1044923081460154400) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598041) (lf 3539315) (lf 8117414170323392626744) (lf 598041)) (node (lf 90673421238057828838834188) (lf 11677777966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418185) (lf 1022420479036063758) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 747675608838094862) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 125353251864628) (lf 1044943972181082182) (lf 3288604689)) (node (lf 1080961229026295952) (lf 835638) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1549287205854838808) (lf 1022438072698765348) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 136905641238713) (lf 8117396136133673811988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270357) (lf 1117005966212005966) (lf 270357) (lf 270357)) (node (lf 139100906021037) (lf 117661569302606) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859779) (lf 1022438074980466758) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 1153029266813255702) (lf 3178761) (lf 3178761))) (node (node (lf 55528894275619) (lf 8043699237328807100446) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047159881) (lf 8855464089352839921742) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 6789140486433576091660) (lf 1859755) (lf 1859755)) (node (lf 3293509) (lf 8560081973902582349860) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646761) (lf 3383707) (lf 972878680890736696) (lf 1646761)) (node (lf 8707709976289488486564) (lf 117653515976756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 1022420479438716948) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 1153022669206519822) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 131950321729590) (lf 1044953867785846872) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 1144034160575987766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 140752723427366) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 891794096388620308) (lf 1007675) (lf 1007675))) (node (node (lf 4093812749) (lf 1080989263820882020) (lf 4093812749) (lf 4093812749)) (node (lf 105015911243935) (lf 131956025983066) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 124809334472796) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211543) (lf 7305703374689027883040) (lf 3211543) (lf 3211543))) (node (node (lf 88859811084653856798556166) (lf 9371909846634584522782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 9150666042126304673878) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 828739303558807564) (lf 16980517101) (lf 16980517101)) (node (lf 3260753) (lf 6936768496512700645414) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 828759093828583472) (lf 1138823)) (node (lf 12416524455) (lf 125355869110316) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 1135043453861691494) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 1153049057351761932) (lf 7449731119) (lf 7449731119))) (node (node (lf 774698310208405636) (lf 783720902088310828) (lf 140750105477180) (lf 774698310208405636)) (node (lf 105015240155279) (lf 1080977167783411764) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098999269854576788) (lf 82470016630806) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8523817079) (lf 6936651393026784149524) (lf 8523817079) (lf 8523817079))) (node (node (lf 963857191877664902) (lf 16107044869) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416516248) (lf 8043708259921224646714) (lf 12416516248) (lf 12416516248)) (node (lf 2072797) (lf 124806918553656) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529118) (lf 8560009908611962896406) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596047) (lf 10603626526) (lf 6375596047) (lf 6375596047)) (node (lf 13758931139) (lf 8043708269816829296716) (lf 13758931139) (lf 13758931139)) (node (lf 136905372803241) (lf 6789068428839538032652) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522861) (lf 855771895499833376) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1351813) (lf 3457387) (lf 8117450194722365145136) (lf 1351813)) (node (lf 12550774955) (lf 1116988373153005614) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644899552838074382) (lf 1022438071088152588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419314353) (lf 6493974567954688507918) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7600770206283894702214) (lf 981880385204600878) (lf 1153049060707205182) (lf 7600770206283894702214)) (node (lf 11216124826914795094032) (lf 1135043453861691444) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 1022438072430329888) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 6936714443421567451156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877015) (lf 963882479369502796) (lf 14563877015) (lf 14563877015)) (node (lf 1126003273486450858) (lf 9298239979323086733370) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832836769) (lf 138001460740158) (lf 14832836769) (lf 14832836769)) (node (lf 17249067257) (lf 828744801116946454) (lf 17249067257) (lf 17249067257))) (node (node (lf 10805829785) (lf 9297996769550045495326) (lf 10805829785) (lf 10805829785)) (node (lf 963883583378350214) (lf 8043744299713359953998) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 614443) (lf 6125039685380314759180) (lf 614443) (lf 614443)) (node (lf 3522871) (lf 8560280130087163756576) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253511) (lf 3424633) (lf 8117423177522647384120) (lf 1253511)) (node (lf 103915460059301) (lf 139649654702126) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716465226540187664) (lf 78071970005006) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 679987) (lf 6789194530728616263694) (lf 679987) (lf 679987))) (node (node (lf 10805715087) (lf 1089590) (lf 1153042464174211142) (lf 10805715087)) (node (lf 3959857203) (lf 17046683702) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248486395928) (lf 140754334023716) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141303956054201) (lf 846758099175309332) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 172045) (lf 981902375437156438) (lf 172045) (lf 172045)) (node (lf 138551150198956) (lf 136353267253326) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280644) (lf 140754334302278) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 140747555340310) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 9371864810638310735902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 9298239990318203011150) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 738667311011233804) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 828752497698340900) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 3539327) (lf 1153042463234687032) (lf 106507)) (node (lf 8707709976289488437388) (lf 927843783054671924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832787605) (lf 1022435872601735188) (lf 14832787605) (lf 14832787605)) (node (lf 1728691) (lf 8560136005003482988558) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 12483338298) (lf 1153049062720471132) (lf 1220629)) (node (lf 34638441930791) (lf 112162668904506) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020867820241098) (lf 1022420481317765168) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056379) (lf 1044916484390387732) (lf 2056379) (lf 2056379))) (node (node (lf 10478164998020239884300) (lf 1135032459349426276) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 105015844126878) (lf 15301656676) (lf 105015844126878) (lf 105015844126878)) (node (lf 1908841) (lf 140754334482524) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 8560081971703559094304) (lf 3326231) (lf 3326231))) (node (node (lf 92370185240710) (lf 9298140884738121613342) (lf 92370185240710) (lf 92370185240710)) (node (lf 8043708269824413548682) (lf 8855464095949909688410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 8117414146134136815628) (lf 15906676941) (lf 15906676941)) (node (lf 3424599) (lf 7231952430489609371686) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3457381) (lf 1153022671488221232) (lf 1597579)) (node (lf 15637749925) (lf 139649520484396) (lf 15637749925) (lf 15637749925)) (node (lf 990904631520952460) (lf 17181925475) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718415) (lf 8117234003248553295886) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171471) (lf 11543814188) (lf 990895278423507004) (lf 1171471)) (node (lf 105015105872015) (lf 119853613269044) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587159) (lf 140752723296278) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800679) (lf 1153003977911222292) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 16643981317) (lf 2214797335) (lf 2214797335)) (node (lf 136351858360472) (lf 8043744288718243676218) (lf 136351858360472) (lf 136351858360472)) (node (lf 69825364451415) (lf 1022421581634715708) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457101795695841518534718) (lf 747680006884605974) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52231030431759) (lf 927828389891850270) (lf 52231030431759) (lf 52231030431759)) (node (lf 8412634141899923931268) (lf 9150512914241415659596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020815994978472) (lf 666609716033650700) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3178801) (lf 7305793446681575456800) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3441009) (lf 140749300170800) (lf 319495)) (node (lf 1417261) (lf 8855274920576303972398) (lf 1417261) (lf 1417261)) (node (lf 113813011087502) (lf 140752723214348) (lf 113813011087502) (lf 113813011087502)) (node (lf 1153054011731837104) (lf 7305631307199385174030) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187857) (lf 1144009971790233646) (lf 1044942872669454404) (lf 1187857)) (node (lf 132503030849709) (lf 1080966172666970166) (lf 132503030849709) (lf 132503030849709)) (node (lf 972895731106496662) (lf 1044959918857977888) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 113643491687329514818043960) (lf 6936768486617095995412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416458905) (lf 112159112347724) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 117661435084876) (lf 68723570860085) (lf 68723570860085)) (node (lf 14765719712) (lf 124807723745348) (lf 14765719712) (lf 14765719712)) (node (lf 17249050865) (lf 846759198686937110) (lf 17249050865) (lf 17249050865))) (node (node (lf 87650737709102135901454371) (lf 119857371365406) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5436416071) (lf 9150548944137946316878) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 7010483400919983849484) (lf 2056429) (lf 2056429)) (node (lf 3440955) (lf 1153049058693939232) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253509) (lf 3375485) (lf 7969885253729721565240) (lf 1253509)) (node (lf 97318390243469) (lf 8043744282121173909550) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761491) (lf 124804099981326) (lf 1761491) (lf 1761491)) (node (lf 2007267) (lf 792711606051405838) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 113258757996598) (lf 1044953867785797712) (lf 11879587985)) (node (lf 12550824099) (lf 1080977167783411766) (lf 12550824099) (lf 12550824099)) (node (lf 16711885015) (lf 1022421580158320678) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 8560136008302017871892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 761869) (lf 1135024762768031830) (lf 761869) (lf 761869)) (node (lf 34638576148511) (lf 125358687682646) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307766132933) (lf 127558583386192) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211535) (lf 1044917583902130198) (lf 3211535) (lf 3211535))) (node (node (lf 8412490009117514285188) (lf 8855364983772758523934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 9150566962934502342742) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 792710505600253964) (lf 7584194605) (lf 7584194605)) (node (lf 3457357) (lf 1153024869706203172) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13624254603) (lf 10603446279) (lf 855787289602146364) (lf 13624254603)) (node (lf 26941189349391) (lf 13690830900) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443449541) (lf 140752723279892) (lf 16443449541) (lf 16443449541)) (node (lf 8121131109) (lf 1153029266276384782) (lf 8121131109) (lf 8121131109))) (node (node (lf 83572884127876) (lf 13691297868) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638307581975) (lf 125356808634426) (lf 34638307581975) (lf 34638307581975)) (node (lf 137453652033738) (lf 1022438073504071728) (lf 137453652033738) (lf 137453652033738)) (node (lf 14020088513050675216444) (lf 8560280123490093989908) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4228128799) (lf 136347495743493) (lf 4228128799) (lf 4228128799)) (node (lf 139650795946142) (lf 139653278580836) (lf 139650795946142) (lf 139650795946142)) (node (lf 62129454243913) (lf 140753059471464) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244321) (lf 7969822190140798730272) (lf 3244321) (lf 3244321))) (node (node (lf 2751782949) (lf 9298239963929923944478) (lf 2751782949) (lf 2751782949)) (node (lf 51132458688525) (lf 1117012562409209946) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906480301) (lf 8117423153333391573004) (lf 15906480301) (lf 15906480301)) (node (lf 3211609) (lf 7010609516003201613862) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 286739) (lf 3391835) (lf 1153030367398641702) (lf 286739)) (node (lf 3825541157) (lf 11543150636) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 1117018059967348836) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 140746884251660) (lf 7584211023) (lf 7584211023))) (node (node (lf 3020038157) (lf 981871589111578654) (lf 882808887366418492) (lf 3020038157)) (node (lf 34637770711055) (lf 835636) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443482261) (lf 1022420479572934678) (lf 16443482261) (lf 16443482261)) (node (lf 16980582645) (lf 972855591146553358) (lf 16980582645) (lf 16980582645))) (node (node (lf 84023517438318590189256710) (lf 14362001415) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 139650460008506) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1022420481854636088) (lf 8389369933) (lf 8389369933)) (node (lf 141304224522429) (lf 6493974572352735019030) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 34636831121423) (lf 1135043454465704056) (lf 34636831121423) (lf 34636831121423)) (node (lf 13624729795) (lf 136355548954736) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 639588119208902668) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 7305757417884556427296) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3424615) (lf 7969840213335401267248) (lf 1089541)) (node (lf 1400875) (lf 918829986595897390) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1022408384273760268) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 6789077437138304417806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370651179753903570950) (lf 94566926303276) (lf 1153049060572987452) (lf 81605370651179753903570950)) (node (lf 8781505959783715618958) (lf 1117018059967332404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 47834326425623) (lf 1022418281220735008) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 7010483405318030360596) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893717) (lf 16912449543) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 8855419042361449857082) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364418639) (lf 124807186989116) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153061709118619886) (lf 1153018271696814102) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 87971601760398) (lf 1144001175226859550) (lf 87971601760398) (lf 87971601760398)) (node (lf 98531217785703672605851654) (lf 9150566957436944203852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 1153002877862707212) (lf 893003) (lf 893003)) (node (lf 3391797) (lf 972865486348484640) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3424627) (lf 140749300285488) (lf 1630343)) (node (lf 90671650296583557193433100) (lf 117659421818926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62127843434573) (lf 1022408384407977998) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 1153011674090078222) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 112159112134708) (lf 140750642462788) (lf 2214731789)) (node (lf 797232803100295312) (lf 14362001462) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777753) (lf 1022418281489170468) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 6936804515414115024916) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 745491) (lf 1026933971449659397) (lf 745491) (lf 745491)) (node (lf 68723570810925) (lf 136353133035596) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 140754334285892) (lf 827491) (lf 827491)) (node (lf 3482023) (lf 8117423158830949711894) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 138549069316126) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 9150566958536455831630) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 8560009903114404757516) (lf 1958091) (lf 1958091)) (node (lf 3178821) (lf 6936768495413189017636) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646737) (lf 3506557) (lf 1044936275599687736) (lf 1646737)) (node (lf 130304812884133) (lf 9372062977818008420398) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134467) (lf 1022408384810631188) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7969822180245194080270) (lf 2023635) (lf 2023635))) (node (node (lf 188435) (lf 125353251864630) (lf 140753058463824) (lf 188435)) (node (lf 64325524332597) (lf 1117010363385823286) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777817) (lf 1022435873809694758) (lf 1777817) (lf 1777817)) (node (lf 1024123) (lf 1153025968144105492) (lf 1024123) (lf 1024123))) (node (node (lf 4093911053) (lf 1117012563281772634) (lf 4093911053) (lf 4093911053)) (node (lf 34638307647519) (lf 139652339056726) (lf 34638307647519) (lf 34638307647519)) (node (lf 8707908163813707907236) (lf 1044959922616074328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277077) (lf 6789194540624220913696) (lf 3277077) (lf 3277077))) (node (node (lf 56628003266595) (lf 8855401012569777553438) (lf 56628003266595) (lf 56628003266595)) (node (lf 14698520779) (lf 9150611998930776129622) (lf 14698520779) (lf 14698520779)) (node (lf 8389500973) (lf 828739302619283468) (lf 8389500973) (lf 8389500973)) (node (lf 3178833) (lf 1153042461892509732) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 140748629196838) (lf 1138821)) (node (lf 7046897705) (lf 112161729380396) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939107644646129676) (lf 9298276031209849946212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 8560280119092047478796) (lf 7449927727) (lf 7449927727))) (node (node (lf 95117487743115) (lf 1116979578067157022) (lf 891816086621175868) (lf 95117487743115)) (node (lf 97318524510351) (lf 17046683700) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098999269854691476) (lf 124804636737558) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2072821) (lf 140747018584078) (lf 2072821) (lf 2072821))) (node (node (lf 711652314142883974) (lf 15301910628) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 66524279136297) (lf 9150503897146556252218) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853197) (lf 990893079735795768) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 720658409120333846) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4228112407) (lf 95668115193886) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 139654620758136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388457) (lf 6051198665889813790732) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375405) (lf 846764697184600096) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3309929) (lf 1153024870511509552) (lf 565253)) (node (lf 3959808043) (lf 11677384750) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 1022425976460066828) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419363505) (lf 8117243010447808053262) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113810124955787) (lf 11678031918) (lf 8560280146579838173246) (lf 113810124955787)) (node (lf 62125695688745) (lf 1117024657037197364) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038389123694614) (lf 1022425977802244128) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139654621749462) (lf 720657310548230164) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 10268893333) (lf 17046683655) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 8855464078357723643962) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913148743045081579550) (lf 140754334220348) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 1148555360443678910) (lf 828744800177422358) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 104464276177038) (lf 7896044219945569435678) (lf 104464276177038) (lf 104464276177038)) (node (lf 7896134315035445444742) (lf 1080976068271980620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 8117243009348296425484) (lf 909355) (lf 909355)) (node (lf 3408183) (lf 140748226428960) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 846777891324133432) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 131953073193006) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843418129) (lf 1022421578547707918) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 7969741115451901263886) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 136348368306228) (lf 140750776565830) (lf 5436088337)) (node (lf 1080961228892078224) (lf 16107044918) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1549304248486510616) (lf 124805576376356) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 136905641107641) (lf 828743701605318676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270349) (lf 1144027563506122757) (lf 270349) (lf 270349)) (node (lf 12685099180) (lf 119860592590926) (lf 12685099180) (lf 12685099180)) (node (lf 1859747) (lf 124807858077766) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 891795194960723990) (lf 3211529) (lf 3211529))) (node (node (lf 55528894308389) (lf 8855355976573503766558) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 1080977167783608398) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 6936714439023520940044) (lf 2056395) (lf 2056395)) (node (lf 3342661) (lf 1153018272636338212) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7379454317793767374980) (lf 3408255) (lf 1153040264211398712) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 131948911968308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352197) (lf 1022424877485293588) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 7010609502809062080526) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 136348368306230) (lf 140751984640088) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 1135032458745249846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376104027) (lf 140754334040102) (lf 6376104027) (lf 6376104027)) (node (lf 2072827) (lf 1153030366190682132) (lf 2072827) (lf 2072827))) (node (node (lf 6241296397) (lf 1117018059967332357) (lf 6241296397) (lf 6241296397)) (node (lf 140200551866543) (lf 136354072559706) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 138003474006108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227927) (lf 792721500716531744) (lf 3227927) (lf 3227927))) (node (node (lf 88859811120685952419553286) (lf 981871587031203870) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893197963) (lf 9372026971011221946454) (lf 13893197963) (lf 13893197963)) (node (lf 16175177933) (lf 1153022669072302092) (lf 16175177933) (lf 16175177933)) (node (lf 3293521) (lf 8560081975002093977638) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 8117396151526836600880) (lf 1204359)) (node (lf 15637749927) (lf 11543560236) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 1144050653250650214) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 5903624714399380570126) (lf 17114734831) (lf 17114734831))) (node (node (lf 918813498284261508) (lf 94566925893676) (lf 8117540273311982485564) (lf 918813498284261508)) (node (lf 131404458762415) (lf 1117005965339246644) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 124804636852246) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 675621313334919188) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191810515078) (lf 16107217008) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16644513960) (lf 8855364999165921312826) (lf 16644513960) (lf 16644513960)) (node (lf 16980353229) (lf 1044959920468590648) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 1153009475603660822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858207) (lf 918821190502875166) (lf 6375858207) (lf 6375858207)) (node (lf 15369543875) (lf 8412643151291691417676) (lf 15369543875) (lf 15369543875)) (node (lf 1117024664621449416) (lf 6936642381429482881036) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359023) (lf 855771896439357472) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1613957) (lf 3285391) (lf 1153029268558086192) (lf 1613957)) (node (lf 12550791339) (lf 1135002771930923054) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 1130524462145044492) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 6789122473134578204686) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 1026916381478387758) (lf 891820483728162884) (lf 7600842263877932630150)) (node (lf 11216124826914660876304) (lf 1144050653250650164) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118211661586583) (lf 1130524463487221792) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 7231862348601457147924) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805780629) (lf 981896877879017548) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078634) (lf 9298276008120105762874) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17248788641) (lf 1044959920871243838) (lf 17248788641) (lf 17248788641)) (node (lf 17249067249) (lf 1153022669743390742) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805829777) (lf 112160789856286) (lf 10805829777) (lf 10805829777)) (node (lf 963883583311200390) (lf 8412679181188222074958) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 109412288176133264657432618) (lf 6493974566855176880140) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3309881) (lf 1153042461624074272) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384583) (lf 3449251) (lf 1153025970560024632) (lf 1384583)) (node (lf 95119232770189) (lf 7600977388355065577518) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226405969936) (lf 124804099866638) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 111830139851395718072385586) (lf 6936768483318561112078) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456911) (lf 442375) (lf 140750776680518) (lf 11879456911)) (node (lf 3557187619) (lf 981896874993221686) (lf 3557187619) (lf 3557187619)) (node (lf 1777879) (lf 1022413883576811558) (lf 1777879) (lf 1777879)) (node (lf 136904835801273) (lf 7969840197942238478356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 499733) (lf 1026938371710943318) (lf 499733) (lf 499733)) (node (lf 16912982188) (lf 138552290541646) (lf 16912982188) (lf 16912982188)) (node (lf 107598678076773038304280612) (lf 124809065988176) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 1153040261929697302) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565667) (lf 7896134291938117009438) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012101) (lf 9372062995410194464846) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 6936768482219049484300) (lf 7584194661) (lf 7584194661)) (node (lf 3260743) (lf 8560118002699601379364) (lf 3260743) (lf 3260743)))) (node (node (node (lf 122891) (lf 119855693643783) (lf 140749837156408) (lf 122891)) (node (lf 1433647) (lf 963872580610506804) (lf 1433647) (lf 1433647)) (node (lf 14832836805) (lf 1022438071625023508) (lf 14832836805) (lf 14832836805)) (node (lf 9224480056518695862450) (lf 1153024868229808142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3556941843) (lf 12483354682) (lf 140753058463838) (lf 3556941843)) (node (lf 34638441930775) (lf 113262180548666) (lf 34638441930775) (lf 34638441930775)) (node (lf 137453719216338) (lf 1130506872374657072) (lf 137453719216338) (lf 137453719216338)) (node (lf 2072701) (lf 140747421122580) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1144039658604183652) (lf 1302559) (lf 1302559)) (node (lf 139650796044462) (lf 131956697071716) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243941) (lf 127558583386206) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391773) (lf 1153018272367902752) (lf 3391773) (lf 3391773))) (node (node (lf 95668787273862) (lf 9371927861033094037534) (lf 95668787273862) (lf 95668787273862)) (node (lf 1679437) (lf 9150612001129799385178) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 846753702068322316) (lf 15906676909) (lf 15906676909)) (node (lf 3473751) (lf 828753596270444582) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 7010609521500759752752) (lf 1335443)) (node (lf 12416589993) (lf 8855355984270085161004) (lf 12416589993) (lf 12416589993)) (node (lf 1062962225558880396) (lf 1022398488668962828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718383) (lf 666610816484802574) (lf 17114718383) (lf 17114718383))) (node (node (lf 43432789811215) (lf 918828890909671468) (lf 8560280145480326545468) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 1117012562409111604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775721031) (lf 140754333909014) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 6125039689778361270292) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410071) (lf 16644087928) (lf 3825410071) (lf 3825410071)) (node (lf 136351858360472) (lf 8412679170193105797178) (lf 136351858360472) (lf 136351858360472)) (node (lf 52232909938719) (lf 1022425979681292348) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358953199) (lf 8117315072439892623382) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88521357582479) (lf 963857187447685150) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 9298086866831360507980) (lf 1630279) (lf 1630279)) (node (lf 1117024664621220008) (lf 7969660049559096819724) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3244337) (lf 882793493264105504) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3457393) (lf 1153040263674527792) (lf 581639)) (node (lf 33538393350181) (lf 9150422825756193669166) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071970524325265550) (lf 140754333827084) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731804336) (lf 720654011073822734) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1140973581) (lf 8925921332) (lf 140750642348100) (lf 1140973581)) (node (lf 132503030849705) (lf 1116994970222805046) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108004270019068054) (lf 140752723378208) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303956300009) (lf 7010555462912068419604) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14563942553) (lf 1080976069681348684) (lf 14563942553) (lf 14563942553)) (node (lf 4094124077) (lf 119860458373196) (lf 4094124077) (lf 4094124077)) (node (lf 140752254075040) (lf 1022435875822960708) (lf 140752254075040) (lf 140752254075040)) (node (lf 17249018097) (lf 8117414151631694954518) (lf 17249018097) (lf 17249018097))) (node (node (lf 11208532131) (lf 125354929586206) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 9298122896727891165262) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 720652911562194956) (lf 1941707) (lf 1941707)) (node (lf 3473723) (lf 6789149506826970382372) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384581) (lf 3391869) (lf 891813887597920312) (lf 1384581)) (node (lf 103915728511117) (lf 9150548926545760272430) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794259) (lf 140752723230734) (lf 1794259) (lf 1794259)) (node (lf 2007251) (lf 1153018271159943182) (lf 2007251) (lf 2007251))) (node (node (lf 792721505079378060) (lf 117656670355510) (lf 120952588042320) (lf 792721505079378060)) (node (lf 12550824083) (lf 1117005965339246646) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 1022424878693253158) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 1153024868632461332) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 761917) (lf 1144031962022789206) (lf 761917) (lf 761917)) (node (lf 69823216705591) (lf 14362132566) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705812644005) (lf 17181728848) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244303) (lf 140747555454998) (lf 3244303) (lf 3244303))) (node (node (lf 1026913085091496068) (lf 9150512888952648220702) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107537483) (lf 9298140915524447191126) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 8117360102938608271372) (lf 8389501029) (lf 8389501029)) (node (lf 3490125) (lf 1153025969217847332) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11476787339) (lf 10604306462) (lf 1153025970828460092) (lf 11476787339)) (node (lf 34637904994343) (lf 13825065012) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564237461) (lf 140754333892628) (lf 14564237461) (lf 14564237461)) (node (lf 8121131061) (lf 8117459183229922230286) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 13825064965) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 12483084346) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 124806381682736) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 1153042460818767892) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6375612447) (lf 136348368306278) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 16107044966) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 5460875833932270125068) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277089) (lf 8117396142730743578656) (lf 3277089) (lf 3277089))) (node (node (lf 3288670247) (lf 9372026940224896368670) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 1144034160576086106) (lf 51132727140421) (lf 51132727140421)) (node (lf 9298240007367613317292) (lf 855760901323079692) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3227993) (lf 8117414160427787976742) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p29722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9e17688610f4d484642787fea41b21643ad5207a41a481c5ef520d8a3a149c5e4520ba3f61efa8c5c6a30956462c2b747e98fd21d6642d8758a40b04fc8bac0dd00dd1b962e286e51aeb162c31b4cd58b8a30762c986368dcb1b946978c1d0dea2bf260ec34316f51b9637286630cb6139436e47838f061d3a5fcd1170f5d1b965fc86f50dca30746818351057a096c66a81fd227e33ba60ec1ff040a33bc8b88cd48dcb1714372863c9663013c8ba88008dcb1bd49028bf912f2482c36b8d6b1ac230742c98b310672173c3588c3f241a35d421084ff0dc9451e8a38750a41f1ffc8a3c84f0fd51b9636b85750dca2dd4907886d10ba1bf43419146a41f1bc45be869d0c161bcc5b4866d0cc6208c435856f23ea0e7c28e84bb16b935d6065802907920e741c18d55007e2d042018d75090a31fc0938753809e1d4c41b880109a9483661f8d610b9e107c6a384011681482e6b085cf006e00c420f8d47187e100449d49798b8a18da4bbc97712f201ba5fcc66b0b8a1bd432d858b0c72159412d835096631bcc5fc86f502922cc2904c4dd097d481e2908bbea40b097c1aa5203857a480630d82a4892b11941c483ae891b123432f84948e531bc430f8728a3ff1bb41af91cea3e71a9c8f951818de614448c051838dde460a3fac8570fe943e622f90f88fcb20543f247c18f8a1f028fec7b323f7210441451858dda0d7c8c247b990d61ee438bc6e90e2e193c19251f9a25a21728fbc3a31aa546362a4918ca3eb1a743058714a3e7040c18251f1874615ba8f7c21f063d47b61f1841aa2030f5c037450f87ce117c28784faa1ff1bd487f8335220246b616e82df235947ae8ba804ea1ff1bd42e88239047643fa8f4c21d0b3d1ede40887b6895b116c25651e789ae475a8f2c6f506de1cb28f1c5ef0c6d461e3028714906b186c31e45b7906a16da42fc6170e4d201e35687268e8b1d1442f474b8a0a1bac435886f0e961d1442e8807230e169c37f519b8dd60f7c2f2919aa3c31d2c42e86faa3bf08dc16451dd8dea08dc1b7861f0e5e19a419b51db816211028ecc39b0835475e22e84bea3ab198433a848e900b21b4402471b8dd21c6a8e9c6170e59474630c915ca39f1a8438c51cd8d1e123a8e5c46108c60092165c6f506e21cba164c2cb00ca0b22261c6f5063112f626186670979472630986e90d420da438b51c78c32174a8e2c3ef07d600928e1c6e90df247063a391bf8dd21a743058716a37b15242b951bb87c64672394c36f0e5146562e58217042246528dcc54f03e520c63a588310b6d20ce2db8289106621843cc480d8e0216dc42e886d10611d263a4880ca36f14148d951b58bca14048d9c5210dd246c437c885d0e962014435864ca36314841f086110dd2190c3238715225613ca8d7c861100d46b61f983f100490f961f483e5004944ae8958806a3570d342fd826ca353209c43851a78a9a153c01251a58d3e149c38a51a390ca1f7642087dc8e1f145c2fc870ea343177422383dd011610328cfc85f10c220ea41cd10510711e5e2ee918f0c521e5c4368838a33b17f48ae519b90de1d14403886b0e96217428086f90c8e13ca8ccc605232f1ba438b51958b7e1a442b25193838e07e28c8c0b1046e0db415247bb8a9617dc8ae4747a2f621aa217c5490f761efc3a287470f32209441a828d0ae610bc2db482790ae209a8c7c229055a0a228c6c3a30ae5462e41488410fed46262db880b108220d28c3c6eb0a0a13cc32386fca30b0b6c19247158dd21c528c1c51523031a3c384517f89e61034402886d0fb545f6402917b90da21728bcc8410f3545de05d80b90032018c0885175906e1d4a8b9c383076145c601a8211037e077a04ac03104be02528b7c46509ed45b607680eb0ced3ec6334867509753e9e8b58fb107963e9a8b5c3cd07923eb28b4c3bf07923e828b3c033027201ba8b2c3d322b1458e023838707c60eba8b0c213042209b27cecf9d077a0eec7cf4f9d9f420f0c7ce515f879e106a8aec6f5046a174a8acc04522b1456e10682091ec545660fa80230765455e09e81b8a2ab011c1e9806e9f7b3ef43128faea2a71bd41bc515184ca45228a7d149012e17f4136514d81b206e28a5c06b0b3d452601880948f07216c3c15143808a450a8a2c2112289451e2c58a84a28b01140df81f485230a4489f514383ea004c037514181b2379a89fc045042607da3e8c8590fa144f606d8096a2771bbc2f9868d0e1544e637486a106d61c7289bd1370e0221743a587b910860c942d98656a26f16942d48657064a211c42b87bca26b117c899c50909eb1bcc27a51318c421112897c4650de6442c27e83f1076144b643687b8a2571d1443750fda1fa13f2894c3ad0049449e1aa907ea227151c34285e3222544960d48295034d448e2a58562a2431dbc427875e8c9b1ba430883e10e2a193427944f587da13d288fc6f3221544762a5839b0ad5446e34185e7068e1bea88cc86f222f21843dd511585aa0c92889c1d10ab544461eb859ea21f1ba440288070e961d1442e886f0df2168c38a510d8eb621643f3510b87da0c6623284fc862f0c640348316a21319ec2f286faa20f0b740fa510590da21aa881c68f0e21440627d8675066943fe27d90fd88d611b401250fb870e0eda87cc51109e916660318069059d165e2cb806d0b31) (ReplayFast.packedGroup 6 0x11c1db43b1808e0ec21d7c047075d0ed602383b4a1f7011c87d472b8de21caa396c6f10e591c9e37887268e5f1bc439741f7808a07da0eec03503b9441e022910689f31bcc27c44f78de613da19bc6f5066d13f637984fc89f71bcc27d50f98de643e2386c6ef0e1902660188098812f00c404b41c98a9e072207ec03301f902de02080b68177010405d411180860442089c0430225045e0218116822b010c08a40b9808202e2059c041016502d602080b4813700c404d410f8086043a2b2c54b0ac915a62a5856883b700d40ed41e3806a078a0efc03503bd078601a81e0873b00dc1ce432f8dea0cba198c6f506610cce37a8332866b1bd419a511b8dce446a2b3c54b0acd15ae2a5856a8e231bbc388470b8dde1c2a384c6ef0e11401637390048a1f1bcc28745638bd6158a6a3c5f11a8d46e602291b8a45b03441de85c4a45702cc03f92298102174a913cb8914a60ab450d4389876615341c48676a44b173411d82390cee488e2338469004948862e685cb0106469a90fcfed20260be4791521d804200641fa51e18c1615c28e0c3870761462e32e86650db145ee04080b4a2731a242c586d8a217178c0e88248a00b1bac3748c049fbf153c2e681df04dd3f76162913c9f8739ec14090049f831aac25f865f0db93efe355868b09b61b72475c45d09211b8e34588ea8dc31b8432c86e291e70fbc057808289d313a44794ef38db21b6c0a083149ddb13ac2a14eb98d1611cc33b4e9f8c32385e1f184409b0336040b281691b45360677d81611c1930767798e1f08563bb2435cd8102aa385a414c61918391ee688288168f63152430786a503d215c2394c6e70f7115ce01980370ae512c632f84b10db91bee34085df06a31b9c37d4051918601446a38925006e158c01a890f113a0d1c0e8835100a21ec449686a90e511ec63d8805d00be014401b8563121e351c44e81d1062a235402d803500c23f7c7ec82f522863f0a3d8c05106da21ec0c18925006e158c4878d47113a23541a385df0d061b9c489860b221644e48f0886a8f2721043c9479b9fba3b7c17490508ae71394246428b806200dc212405180a2230a0f8cea102aa36da028c925006e158c02e803300a2004c01a805f03e20c5474f8fc10f62243c45788d512260da40f48eb90ae62354457891303d20da4350871300a2017c00981f106fa068c1454573806200d419c8347113a08d4139428b8bbe151c48988af0d0600d48bd86130dce00c401a823504de0aac7df870110ca2174420886d0f3620a4435828b0ae61c741cf843112023fce30c84429f831c4c02e805f062a014400981f1006600d41bb88af11ea2354489836303d23ae23d8c05d00be0c54028801303e200cc01a890f115e2354489836903d21ec475ccff31d720ba47e047b191aa22bc48981e905a6177c389805100be004c0f88683006a0df43d8917b913a07447e147b186d21a8430986e7006200d411a826f04e60aac19c8fbf0e022194431884110ae1e6c3d8828b060a027407f81a68dfb1b9c37e5115845e445274fc183125a1aa442f4db59b6a055474f517584a2174a8a3c1551b9144f630c863ca2171494296852b1216240488589048f731bec8bd87b88fc721043f14ff58a3a1c527dfc031006e13fc283842511f935ee0a681551b7535ae21188fc9ac31b9c8e086fa9aab1bb4117835b0649207617687ab903a21043d5435186a23f726a3c031006a0af4118826e9a7345e43df4d3583fa33aa68dc28f052a0cda66ac6190c6d330615e8356993f00cc01880371b4a154c6cd4c99806a00dc7df8ffb0aa63fd261fc4dd0db1158e2a586890b16158a0c1cc3f030531fe26d84ba987f00cc01b866d0cb623aa4bcc841103923ae272849091bb1bc437a829506f51ffe1b58ab88eb7182c2b747518de21bd414a83768dcb213c3a8804e8b8b11548a3804e8307060c32d866319aa25e42ca85c50c7a1b9446e8cef0c4633043ff86d70eb623ca3c1c04f0f06074a42cc81b10ae218a3adcd1b0252358406780db01ae0b0461f8c6100e600e447580a70eb621643bd81b291d71bc437a8177030e0dec69c47ff9ac2196c3318cef1982033c3588d6b079204ac22a87eb109e1ffc26a41838cb6198c66a89790b2a171431e86e511ba33bc31186b1084e358466080cf1a6a1b746b583c90256351c1da88eb1aaa035c01f842900de459c0998c7f193e060c64c4d479ac235ac1e484270cda198c24b84d30ffe213c3f584571a8e23ac26080d7026601ba6a3c3f7076245cc00e8d47080244f461f4d359ac234d4270806f01ae31842168d7a9a6b358421383b51aaa10a46bd4cefa40a238436e4c9981c612942698107128b1fec3b5c8590ed5060e37886f502ee0de464c81831a6923ce275806e91cb47ec40548e1827a45d246ec5c50aea151c2e78041008e10fc46e86d711c223ac472484590c2211432b48eb9ac235542158c6091cb19b402180470cc613044a28d6b094a3552470c043193d23762e780410b8a011c21f80430de61bc4331865b0dba237464f88e105f2346a470c04519dd237626388f311ca23ac46e860b0a421374470845b0746462a90dd21b141a0cf4503521b86820d1c539479f809e1d44427879f056948663fe876590b61d9290bc0e3020d454e3789152a42b215c3d852138d0a211e42b88470cad)) (q (ReplayFast.packedGroup 6 0x44a407c6d706351d6626e8112811b1d64046475d8ec2203a3acc7590eb94ca603c80d301691c5e882912d0e2d4c9e3258653264b465c991d119064944a6911930d0976043489453218432077a880c03722014c7e1e480cf0b894c761bb80b106f14c6e40d86b8a51b147494653198b46465a98bc0c301823dba98ac077014d4c4e06780c51c693ade015802f005a3ada408c3c91ab91fbe40887ee99cf352c673856d1acd4c4664784a11ab54c3e035806d06394c260329308a61b488c25f530b8d3a46fc8d4875aa613018c18e530780d60c72982c3cf1fbd4c0e40d887083a706ec0e9530184ba077297fc33b068a283297ec29501ae0b1a947c335251e0cc297cc5e70dfd4b8e11a92f925c54bee11a8332a5f3198419a52f781b2026a97ac13102294bce06a80b8a5e3034c04d52ef8c261c72976c18d1c754bae33d86fca5d3018c16652e7846e0cda972c3df081d4b8e2fd834d0e154b8606584570fd31fa404652df8bca1bfa96ec2d306014b6e2e48336a5b30744342855690330dac40c52d785a6211a96ac33d10854b4e34386dca5a31a5c42352cf846209c2966c23105494b2e11885d2a5931aa4963c4e50db14b1630f836f0e5d4b0e1f0861508694b068e285d2a44b489419a529f8e561cb4334929ea56f1a0c2f392b6a57f1aa439552bd80f20092532c61314c949c63419270a497179492552bb825e043a95cc6a503d21ec48fed1fd05fd4ade1a38700a56b15243528846a56708ec19952b186921a0c37e52af8eaa2172956c6e50ebd4aae8be91e0a553174413852a7826a0452952d2a515620cec59a52a586920d0c53c52a3842a07da950c5750ac94a7e2e4832ea53b123c246869107394a6e22e848ea53304f418e4395872a122a94bc6ad0e5d4a56098810ea52717dc2b55291846a0cba947c23706f94a3634a867b0b4d4a2e43787450df14a262ef86810df14a1e03f80baa50b08e4887c23b239543e603d91488a170f9c28545ada1f216fc8c045a7a21e13cc2d385ad0df21d1c38a52838f8a1faa940d10509e616b438a527f898e1ada93ec45f091549ee3a38350a4f311742455277873a122a93ac21703e549ce8d784f2a4e30d24380526f871a1f3c027526d8be61a34384526b87a20f4c36c52698cfa1552933c513083549963f98850a4c708dc15447818e921e02923c5f3248d49863a28852901b0f74406525f8a2614ea8bfd17f24bb00841d8525b8446166a92cc67d0af21ae292bc2350669495610f83148fcb0f8422d882b0fca1fe421a818d095d494e28a848ea4a304e407e524f846e0cba926d16d01f943f687e90f6a49745f438052498ed61d0a923c68d2245491628992438736117426b8691091547661f185f50a264762920c5f523b148fe1f1843aa47b1aa4393523b8c3e201a91cc61f0e5948de2f286f8a46b17d4348839b224548ce2f99182a46319ec916c5e50a0247848be86f8a4571f8c40552178c3a201a8f8c5f90a321c228f0c45b0a020f7c279450b8a1613ea406c6e7045e0d0c40651cf87c213ca8c7c74f0f460ada8bfc4bd097611a4087517788ca13ea8a7c5df0e0144de110859ea25f187439347e18fc21fd4255511581ae02e221ec5c7087943f683b86b521dd3f7e1c183b2885f18542174d1b807e48b2470c6eb22fd21b6373913690c30104915485b8a963f7a3cbc2ad0f2d215e37990fc90ab00c48a7484f8d4647c2426c047225d1936290864c909715248f044b18cce12c2424c6f51a35210e3769114908300ec90b475b8a921d6a41fc21f11c120de304918e9047010c8bb48198dd2473a2aac5470aa915be2a4856e83ab00b40ea41d3805a074a1c7c02f071d0e36017838c872300bc1c8408d80520232084c03b0211041e01d8106820b00ec08240fb805603ea052c0390149029e01c80a6815300e405441ed807a07b20f5c03d03d50e4e017839283df00f40f743a7807e0e9a1d2c03f07490ea601f83a88e331ba438c45718a9215c23c8c8610f211dde4308776902b218440c475590da1d523f9c86d10451fb643687f2801b20dc006478b906e1e2a3c2c8370f091e8641b87a08ec320dc3b047d7906e1fb23eac8370fad1f2e42787ca8f13213c3c4476f909e1dba3e2c84f0fa906f63e281bc8f6b1f143da47ad8f8a1eb23cac7c50f291fe640a87f88fbf20543ef4779902a1de22dbc8410b6d20be420883e9037215c42a47a990ae1ea2409c85710351f0e3e188128f9f1f0c3e748038f86200a3f8c7c30fe11f663e187d89023204441747a390221e8a3c6c8110f191e1e40887868f93216c3e44657909a195a3c0c84b0cad1d5e42486568eab210c32b41bd8f0206f2027c757009d1d3e3aa804e8e9b1d3c02747438e9a013a006c74300190c9637683248df31b9c37c47018dce1c0237fc6e70dfd442637391088e3b1ba438e44f38dd613ca2abc5470aad15662a385588ab7151c2ad51c1808e47028bdc04122f53f762f88fdca45f17bc89e428b8bde0a2a0c1c6ef030512560238494a40708c490151d38de2474a42fc6f110bd479630f91e4900f1bc44035193808a464a04ac0db0129440e3779102a2e7011c8b951ab846a46aa8c8c62123211c3e377870ea34b18448d243198de60c628b7c6f322dd459610b916483e701140f941f5808a07d20fcc04503f10ece02383b2876f) (ReplayFast.packedGroup 6 0x31a603c80b697d745840fa4be9829a32b25f1c1531ad9216e2a58be317d616045f4482d8bae20b20f3c1e727de1cec18b41e78cba17ec0f3885b0a7214d4384485b8bf619740f3885b18d21994338854b1a16355c09693ef0e0e1cec39e85971aba1ad41e6848f0916135409b93c10ff603f40dc8c8f097e1dac0708177260a4f1a685c5fb1a16460a9eec13127a306840dc485b80b6216a685cc6903ce1994338854b0cba17ec383873b0e7a165c247848b006604dc9e0885b01fa12fc0dc80e1260a05dc685812d279e0f249e387751006133426a84a10d6a35da9e7c5c30b9610ec33884fb192e3234214849f176a13bc64953c7820e12842528d4e9a17170c2e5843b0cca19c425f84fb1ac635946488d4b09de10a42548bb4999b15dc5c34c6983ce19c42a5865d0bf63464383873b0e7a14e42cb8d170916342c1e58d15006e216c68686710cba123c09b93c1037203f4642817701c204842508919820e251426641e783ce329c48c8d18986b15dc5c049198e0e054c68841e78bf608f49f893f5041e30d40f38129278e4fbc38393eb04ca097c6668c6518d200b463983cb0c4a24649ee4ccd82ca333467e82e927a235629e3c5c30e7a18da0f3cc3527ea152c65f8c630e0e1cec39e8cb502de308c132825f03ce32949e38aab154e2abe2bb8aaea78f152c6588625154a15e45544c35a7ea17ec61a8cbf0e0e1cec39e93c70d6a32cc23f93ce986b4fd4107812927de1c1c39d873d2782054c0a78c93186a00ec0bc826504be333467e802d019a4f1c0d993e90efa11fc37283c71a814fd69f88d7d27e21c1c9e253c1825e4f029f9d20d01494fc62a593ef0e761cf42cb53ef8bf6460a9f6c54b0a9e08b29f5c1b1277d4fa668886b51ac54f9e338865d09154f9600c8096a7c7047408353e182820c7a9efc03f007632329eec0cd231d4f6e00c80fca7b319c432e848ea7af35f46b486b51a314f560558440a7a7153c0fa53d18c4a2a229e7ccb1196a172c2a5841b195a0ffc5a0857916854f362a5854f043a077a9e5c2c50c794f2617c8c80a78f152c2cb8b8116f22e1c2bb93c59ae2054c65e53bfa77e32d40a78c34a77f05740a98c22a4d7054c6b842d98dca4efa16bc6650cba49aa116c21b03bd079e6538ca105d2318a0e6cd4f1aca129464b41bd845a079c0e682d7037903de07b82d905dd346e2158d1aa787088c18a535f8a9601ac034859a90b7019406e80d910b5456634687109d13181434a9196891300ec2448e3296632cc42664e7da5061142723c5b90b820a92630c7d5100123468b893b9097317dc8914489807a394c01f8e8118c2317c9e181f5003e071c24484b722b2044a244c03f1d0200f472993c303ea007c9958e89228a391c345869126be39b42448e9107a61672244c6910d1612e435a8e7d11a212241748e20a65704d499553c3807a394c8a28e47007e3a04036806927863a2425a83b30042044a9e1c03d1ca6085473682171d2201a426386b50dc223441748e21278303a407e49738a1245ba25cc6b50aa625ca25bc4b7097219da490c6b512414efe3be81b2a2b301ac0349158a77b08540fa53bb81d204bc08953b9837e076a9dbc68f23e14ed606d9148a7670b7411c832ea76304dc07e53af8ad6087489153ad8bfa09ca9b7c67d26dd4eae6fb8fdb048240aa9d4c6c30d9619da9d3c0d908414e960218041035d4e8e8d693a1066d46b633a91aca743174411c823b10ad4d6609e9358a73f1a848cb539d89221054247524ba3c214049254641a4f61c5231fc6410b7218fa427c549109d4e6e0988110a7331be48be91cea72f187416552618df2498435b5395a4c21aea9c9c7f310b94e46432882f0c4d46b68d684fc88cb119425d4ff58d3e3fd29c7c5f704e14e362c086b6a717146488148758f8221d48cb538987ce0c6288ec69122394e1e9b68556a70b1adc932856ea707465c2d78324907b1ae440d883c900f185c403538190621e3a9bfc1b70a854df61698754a6f70e8c8d2852710e61f8c21953798aea48d29bbc731230520b630286950b0220b48cb510f8cea4d8c8878334a6d34da44394a2988be13da513c5d926ee14142838a2906a21a0c5134a298a0e14141a48a279452143c5135377a56228929bac669066920ee2b08490902b205441d531ba63621c29b9c5810aae4dc69b686b8a6df16042aa536d902a214a9b5d105232d4da64178628a6cf199c36f53658d060cf41a8483987da13e2416c8390c4d1ed641687b506094d0e07880ef0ced1f6603c80d32292025c99480b307c618849a140098012000c21580a7074a1f643b1442581c603ea20ec4250b7e107220cc4190826174a9b1c2dd04720cd23e6c7870f994d862fb8564a6bf04cc10a831aa6bb00a40658742896712cc1d9480f8282203a9adc5c10ba210829acc6d3063d4d5e36b933b26ab17ac2ce53538a6618f29a8c37f0719110e0318096887b10f422152e980d24ba2003c105000e07aa046c077011a4c529a7c2210dc14d361e983b4a697187470b53498cb2199c24753478c3e0dcc39653458b72171c21053438bfa4b2a9a0c57717d54cfe31290f6a67b1584137533b8dae167a99cc3c10dc94cde03682cca66b16fc2e8826ca66711bc23e86768eaf47ec3ab53318386077a2afc55f03bd4cbe10881f2a65b15842d0532b896a))) (q (q (ReplayFast.packedGroup 6 0x40848139023096711f4259867680eb03a479180d51cae063403a8029017a00ec22186cf2046507c0ae875f20521b94090847b204d1b3e0748f23031a00a401d844301c20084367902702421d0c906876b262a041c2138497075d1b3e0ae847b20511b1e36386cf22d91d363a69437204d1d361dc808701d23c8c13a946501d23c8c09080e1123109d60c8902a810f510c9ac8275010e40b4a1e9027079a027c75e802b0886006400f8cf519ee1f1c0aa815900ce375c81494592836516c1fb8e57204200e43a687c90f6d510ea288ebca6b34d6413a543fa8a6408a9acccf519ee409406780cb018a3da46eb941b1cad20ee06290248ffb1ad426a47cf82ee06e213acf23010e40b4a1e9027079a027c75e8443204a519413a47b7872615442a981df1f8d09d601d802b19ea33dc2668b310ff6032c062876b04e91da6a32810684eb375c4208e5702ee1f6204fc7691d79021e04f8fc71d7a1edc3e38f23010e3da4a1e9027287e09d408d803b0056110c07091eb0ece200407d82e9202613543588316810f3af43db87c71e46027c7e387cf1bae05bc8148087286a1ff429a90268ffb409405e811b007600ac22180e1079247ac3b380fb05d2404c9ac902e810f3af404f87b70f8e3c8c3e78dd7023600ec7e3802b0886038400f813f027a409c80982e901f61d9c3c2808703a65152043c443010e47ac13ac3c9204909ae13585c104e91f3e08d8fc70886038400c8017003e114c06c9149027a215411e901304620ba407d87670f0a074ca3147c7802e05340aa8f691bae04c422947b780ce0ee41e983d907ae408c81290272042049c3db8f23021251423dbc3d9204e049c1eb902107a6408c1bf90250772019c0708019094a20ec3e8876b28961edc213842b28ad04260158443003233d467b81551bae506c04b8e5707ee1f1a04fcebd0056110c00c801719ea33dc04f8f230212510c7b481310ed205540ac8dd72052114c06c941b012e51741e98e5707ee409481090230f8f0314a144769824e51a2084d4670212408204fd4672042027c084c3c32049027ea1e809f2046519c81083d31d7a409ca36855128d6404ca22855107a6046c070802128de0e4c3e387c90f9e1dac3fe8769084a0ecc24b8109061a1342a37c01907ee025ca385445823600ec015844301c2005c05e8743009e47ac3b588030f9e1d9c1c9842528e63da40b08dd7288a041418684d4a8d715441e9811b007600ac221801728d6013c3e7839307ee51bca28947380c6114ca38cdd708024092a37c0190022455404b813d1bae05847b4546d803e077aa35c011017a455409e943f1ed1519e00f8390813f3af400f914b287a409c04f9021072315840ef409f894a046c01d802b0886038400c801f06fe077c2a883910f8e1f243e8876b0e9a0e943db80bd084e027ca2bc1770eb9452e1df9468a24312a4815483b823600ec221801907ae4094810935d2296375a221c44328ae404a407d1210209157e12b8419012d110e2af902d04123f1c00f81fb03b6077c2fb82031fda07cc1188271246a006422183148abf005c008801f0032472c0fd8cf519ee519c0fa8fed03fa3f1c40781df0abe20eaa33c13928ce1a2c18d5469a87a409aa33c13922da1b1418d5465894240aaa31c1f31fd951861e983b2a8bf076c25c81dea8bb05546eb80d928b7105404b545981b2025aa2bc1fb003e0804a2ac1f51fd9514e24f902aa8a305347b4544f81b245223aec0b51cad14c6062842d09de029c3ae8530a89b1ab4a0a544b877a0e92a24c5eb0c71511e9a18110a88b33d467b817703021f6472b543da86e3da4a1e902908f6510e0a68ebca88301e40698096a87f033c812543da86e054c7b4543b843a4552449c0e902252246449889100dd50e630e872ca86f14e48175339807e4ce2a1ac011002e01baa19c3bd08521142a18c385073950be4228825237950b607e868b22d950ae35583b2a85300fc1bf926ea84f088c2ce542580f601f42e954238ac20e72a10c42d0312029a9dcc2112771507e21580a6a83b063498a541b833e1f62a0cc37f0ada0e9a9e5c5f12795505e28a870d8d1e1c323f4c0d32291114e01880d900dd01ce1e180c5080201cc3f484528fa70eec1bf83a5071a1f243e954158c3a1cba9a8c67b06a14cb62f58cd4853310dc21c85d2851f0a3c14c85d2a2970ee403387c726a20fdc04b47b7894a041a127c0692295091e12385a9049d1d3e1eb932c86271d3c3db8312a4334864266541388ba136c3458490a8231f548f5800107490b6606682d8a81f01fc14780b6a81b01dc052540b829a05446cb4c2b82a230aaa04c26d04e6036c04b540782a234aaa00c5cd28015016020805305520b32a01c2e5198e341c1758c6a8183030462b540184e62fb413853ff8c4a32c29fec6710cba0e2c2484b758af62dd29fdc57717614fde2a58aa3154e15ec5524d35a7ee34d466853418c6a165a990c0d300f202ca615c14f185531b601a803104e52fb62a5854f26412f9e2a58bed26822f9a557c3730e5d2aae5578aaa85cb0b9463682e318c90b9617282e919914fe635a8b86a60f152c11193070b394fde104820319851e0e0dd8782a7eb05440a68c6ca7e3031c0678c30a7d7035c14a82cc83cf17ec0f3865d0a2a1c4200ac01500a6025a9e3c13923dd342e01e8039188d) (ReplayFast.packedGroup 6 0x1cec3b044d18e7a13423f4c0790fd1122601c848898d3034c63445bd8bf24e2a0c1c5bd0305452e1e79172a243188405882a890eb0d7c43a9184a23b08ac1af8324a1b706040c28e6aa1a34a2c9cf502da4f64e7a813c1611d8d1f2615e92ce8b531aa43e445a38b4616a499250258432097416750238432076a267c2210b41132e42287af05fd0136265804d099d404e1e480d10e851f36348856887270f1c2a9809722920fdc11e83930f9a404a810c5f90e21407e03c93290c4202ca630c49f203e3184266501f893e10a41d250138406154c0dd81d49fdb1a242b24f698c320b32791c0d7016e503c9144ebd8c3218ec743c5bf08810c7610f92e90639395e21684509baf17c431d47fd825a1ff267bd10d08a12fe62e485d108892f0614d85d2954f16e42e4826c8f431e843bf49e3837e4cba41dc61907c617bc2e9480f8bca0f7c28084088fab0b6c1828bf906491f26399885e851f0a3c3e3c0d710c11e161ee84088ec31a1c8f8475da4e20b4c957474d8cbe199c36e44b1897a1aac25884ba8abf157c4f689e30a3627da2afc55f1782148c5f0455f8a52147c5e5455b826e06e2268c5ed23050a9ea0e80e7101d0a7e15385c9053d12ce2f991588887170438840f181e2106a108c86512f2156a0f7c67b0c81042674390db08564342078c5fd2292107204fc66709f500468f5880109a5002ea3480f1021250fc0848497013e002c79180e91d7a00ac008806900ca01b42218021075e109c10881ef1cae00e403b86e5029a1d7c7b487cf014d07be0058f2301d23af40a681ef033e3da2108c0110212125c0058f2300d2409406780c51ed2395c0cf81148213027c0058f2301d23af400880e101e20424816821d044650f47e39013204e0ba490c80fa821304241089020842b17ac2b2421180163c8c0748ebd0022019400c815902aa40a4a2d8dd68213002c79180e9071612cc1089413021108460058f2309660434a1e902701d23af4078809f00560044221821b0422404c7f686b5007a1342084c00b1e4633dc084902301de33d425984b7287a409c0748ebd00223f1c2a9855f042a404c35a82e90d222a9a268c4d103de200472b883b23d5157e2ba8011062e0892259c10920460044036843980420eca1c7c659092109d6345934281e300840058f2301e203bc25990248213452c04f800b1e4603a475e801100ca00640a681591ed240a4a2e9021021240920f7c00b1e4603a475e8cf519ee05543ec8dd6813f002c79180e9013d002ea3494650015074e2cb80758bea4472005d0250016046c08f81211d7a404c8138cf719ea1b1c18b400b8076110c070802103a63af407580ed0966002c03a81ef020e1dc43ba80871006408423f855e83df0044032801902ee06343ae4075801600840e98ebd01d603b4259803b0022019422180e1003233d467b842700ea40843e381070ee21dac3b091eb28224d74a0e802d2046375c8a480971cae3f1c21c8437082e095c2e94075801600ec22180e1010e1dc413a8106801700840e98ebd01d603b4259801100ca110c070801919ea33dc06580c51bae395c3ec9149288205dc815823d0bfa0fdc08387730eda1dd43c387c90f8601d47f68211042e45847e3902d046202dc213852f2052516c8108553071e002c0ea407581c233dc0628e570196375c67a81d31d7a01d47b487d902ee041c3ba87c310061dcc3c681a3203e40ac01080eb01da12cc17e81ef084e14bc814847b0abf133481341ef8022019400c914900da110c0108c6904ee08c40f78855043a0ec43a641d380ea3da4008806500da110c070802103a6157c06580c51bae395c9948c6902ee068c13b81072056407c3b9876d0ee21e343b287d527c63fb417e81eb00160ec481187698852512a2afc03b22421db43b887650056110c8f5801101c20f2c2af41d3805600ec008844301c2487c0e9912123d61db41e587650abf40b410e822326b1074e0628e570196375c025921f0f0a1f54213801100ca038400c8275020e1db43ba87650f8640ac297902928b640840e993e31fd9074e00880650032452411e842719ea33dc0e98fc7043a157c81684392832408a0e9c01100ca110c00c81bb03a6075480985530ed114be277852e83a70ba40e9823d22914f8e00880e1042a08449acd0131f8e0ba407d521f8ee2448642087c782ee01d47b480110f6f01a403281b88ed3088c8164075823a00ec070817927c601d43b8474da04615b48164087805e0f0c8f54075802201942218019004205340a78ebd1bae03ac0768075204200bc81280cf096647aa008c011204901d60a9945b20510046008802f204201d47b48087090a054c81440118042021c07580ed096601d47b480cf01d23c8c08e81790076110c070801f0e8648343b58105020e125c3a690230022395c98a940d084e09dc1d781f300d60c5490f4011810e03a479180751ed2047401d802101d603b425980cf08861d0c3a69023029e375c00b801101a61da4813813b07a201ba3b4c0e10886021c0748f2300ea3da401080eb01da12cc08e803b019e1d0c0bc876b0ed11d3604380e91e46038403a8f69023a05e43b59121020d1b3e03b941e89670ee41de902319ea33dc1e183c9204212cc8134075810e03b40758017004233d467b8137204a1d34a1a84531bae01d41e183c9077a)) (q (ReplayFast.packedGroup 6 0xf3424e84cd0ff61dac0a18106aa4749b438485ed16ed54860a48a48aa3f149c5ad51858c22148438e45af8c22149c38e45a385b60d7c2d183510b5e4612a8ec2310545546e2df85c70c711d5e2a487570f614e3e11a938eaa330e7c25e55178af61d6a96ec30d25b9545611a82c6aa1f199c39351858b4649ea2d7c85d0b5e44b48c247978af607a43cb52cb8c424b2aa40d50f0e114dae37a83350ce620ea98cc3ed290244ba2d5c0ef022d169698c85a50b564dac37c502d8c0a40b2a89c5d90df1544601b80310845543e32f84faaa1b0cfc88e47bd83d21ef490a82feaa1721c438e5429a686045a3fbd4290fed542610b81f6aa0f07a4a5653198dce2114423886f10c64c62a82c57b0add540e34a9186aa0318147fa54ff8b2e35f23d5c1d125b21eac178532586c6184c117932485c3155c17086b8a52f02c431091db0ba20a928bbd2970b8e45daa7ec61507ba20c23c5c3e10f1553ee224918ea9f3172413854f78be209ba98cd3190df121062bc8840a9eb17c413854f38c1646f2a78c8672561510e2eb85b6a87b076ca1e9442a9df075c13750a7a136429c35a9050a9db17441f883f318da0092a75c08b1bc553a63568676a9cf072c17654e5829a3b5aa08c12f2821538e19b94e18cd21cbaa6fc745246d20ce2a4860f03d220caa6ec6190c7516ce37485b2a9b718142ec927aa6d74dac42e512ba256473a98bc7bd262d16ce2d98657108e1f0498bc871270516ce2d99316a717186c9c54467897e12f423383b0a9b31ab4395533780ce4cdaa6bcfb71dfe058470854c3a9860cdaa41c37129050b2e35682caa9ab17bca4c54d387c6107a950c1cb0d1a4a82924d249020d4df634d937ca59717ec0f392ca801b003408354d18d5a2abaa67c037006a15aaa66c6ad09752abe30f8aaea997152430683e10b6d4b462a492d0a993186c1be54c7a84a02627e9d01704823f4aa62c5cb0ced530e11a8356a98316cc3298324a97f3e3c29b909c8eb30d5c19944eb89d61d629b3c65f26cd52f60aa8dc2a977188422051238aea0e2c89154b9846e0db419954b78cc219a436f54b587ba16daa59c18d1d1520362f2861510191e2e30a85b68ee3174413741eb83d61e2c3b854878c06521aa58c39f237952be0df81f2a95b180c2bd86970ae152ae2bd86970d7152a62fa8566a9431524a5054a780c64f923c2c4470f0900360068770a94b188421d464f8bba07442c093730aae193c40e54a3888e189a40ac8150c4d52863518846a93f03fc26247e587461f94427549d8b7e17441394bc187c62f04220549b806a00c4135549987c61082a4bc5bf0c754b5e34d92d68497022c2f4824aa92b01a403182c6a9273b646fa81611f1952467b981911e0d523e10f82c6a91b05b40b78f8ca9170e141fa50dba1b63e0478481991c6d436e86d8f350312389aa44cf8103223c22932c1e924c9521e2bd8628a74340642779016a35b4e848d68334a90b13dc27c86750ba20cd260ac5811829520e19b85c90ba21cbca40c66709f93b0676081551bbd51fe20884170ba5132e2a486a503d2132a6f3cde7029e3deaa3ecf7f029e37aaa3dd2e920b94dce2eb9372a8f3509404b547782c6059c6ca5013a41a404aa3ac3e323b551ce06d809aa8e316e42e3841aa8d317e48f6444388860cd2a31d46928c551be02787f108a151b6033946b80d606e2a34c15902a63a82a33c57528cb072c2b254639ee20534760545d9d9a515e0aa8deaa8ab171c27e5453826a044282ec0dd03713cc68368f3109524172605c57b18152bc61698af097e3300c5eb851b17e15146045937aa897199c2e384faa88b0b7419b54438b3e1592a1fd3af0b3e448aa1ed42f00da0f5c0ed8564a4cb1a5c301857b0ae2499435c51118aca44442b554378bee096c2b2856b07ae44daa17c56b275e076aa14d1fb2379508e15e9190a3b718848ed5421846e0db419b52739fea116c28e927310dd408628b9020a83f17c431e541983d20bfc1449179a2f21ecaa08c0e90221503e2ef86810aad11ae23583f109f550162eb858112f220bc94583ff0c4d50062f8823504d94fce2c0931ba6363a229b4c6050bae3a242c09368a3fb07a48fe93e38af21ec29cfc61b04620af42f882a122e209b29c5c2310be2174a9c0c6850b024d5a8e8c5f107da47429bdc2ad04524e04125483d907a18a29b7c01b046650229b6c5e30d0a16049ab936d25b1373e04583451b9d4d961b4935726bb4c0c7445359868e08a4156911b22161e54434527ba4f6465a96ad36523f24b529abc30d0d361ae299dc549285d489637a9224a1a31764868502d8bb240b2997c3bb2851015e02b9404a63f00fca084e5782564c7a3f2c5230fc90e26023838891c30f7c47048758d4221d2298c3c91cad0a9e0c682a683df01dc29840bf8d2a07ba046c0bf011900260628008a57703a495d53278c224dea98bc5ab264d1e5e3048796a23b0b6c88e53138c0a4e7a3fec3cd0ff91b3e06286cea6030314a1041bd8a8e06f2971c3d926ad4b3e111933aa4b31a5c92c52c98e6a4b22812c0db20490e4610e83908e9f08743a752af87ae508a945c5d726dd48a62dd9400909f1834427521f869a4b8a90cc2192601456606293169097034498948418d3a212a3cec11b10811d6e34e875a856b030c15a93f30f39407e069901e8ec3) (q (ReplayFast.packedGroup 6 0x11041f594608f074c0c7fa477f8fc610d20fec1fd0f05001e3b78789000d1de606b87c71ed202e23b3c115021e1aac9a14303869a54ea043c08717220c0c0f68b7286070c0c5474657813208ec19a430386062df40438b910d360b4c186867f0cae16f491a8075067215d40e587a70d71195e3588317061a0b4c0438b9106062df42f986eb0d1e5504583869b1696140c28a84b31a1e0ce41a68657143a116422d808b16ce37ac26b80990136123c35ec0190893018c07e440d83d22e12181c087172255045839539151e0b4c2688302864b18bca1243038cfa15441928303143a0c061a6830086070d1440e4247877e31820a3c51f245903ee30c91e2810f021c044c349151d021e0448b8b0bb219ec1a888631036021c3c28575246a0c92043cb4b01122e2c33d8507246e219441787930fba1764497892b2a8611245ac913516e61af450e834b0116103c206838b089e11340438575064a18943e681cb048d021e33d8507246e219c3bc886310361a6c9c686b70d720c0c187808716621dfc3b3922d0a3e06cc0a380fb02e91af633d8507246e218c40d87a90d7a1e169c68a8e8d7b022433d8575064a17dc3489539151e1594169834929cd11265c591a10c0e111c3c28a1d0c4e0e2c2ba84b906490c0e34d83110d7a04ac093817484e7116c28d91ce839f144c2a040f9a81e216494440f781321fa403e844081130224282850716e6143c5a54089aa822c1c37b827306ae08d42f88a8f06920b4ca9c86b1062e19ec34d81cf16961794380886510c61f743d482ef05da03d407c878b16e60f7c1818b6701ee117426b808925ca10341c58449019e03142488b590cb219743308619028a12ec25f833722ba272421b81a11c6d0c0e169867b0dce116c9688b8481ef1a6ca9c9541160e19ec3588317151e09cc37b8357039e2d2c1a485e50e0221943ee886310360b4c3d482ef05da03e43c58b730f4a03dc90a892f1256341459881fd0606051448c4d058d3654e433d86b1062e2a3c13986f706ae073c5a583490bca4e5438047a58cf61e9435e83cb078e203a3d2c3c50792203a3c5c2350be2188c497892b0a1244d45ac878b04be515a3c5c3dd039608f480b826f040a0214207840d078653ea0e7c1cf0a1e2dca0e7c34905a61b9c497892b0a26343c831878b05de0bb407c81cb00ea2df42ef81cf0eba116c5b384d720d60f2459880cb01a237ac12f90168f17144c37387a50f521d54431845b24e22d9c2ef924316f909ce547834905a654e435883170cf6550458390ff2a92413450e82730a262d2a139c2350be20d248268d051a0e1b9c37a8931125a0fdc2f2870110ca218c3d482ed03961424a00940904e64dbc5b982bd0586006403c81f514aa448c7308ff1050a1e2c5ac55498bce0d2416990ff256e413443288630fba1ea417681cb03a2144c2848b7d16962dcc34885eb0ad6022c1c592e4a1ff24c449684ff0a0a43fc5b9554183765502aa3c50914515506aa085092a8b05245b9554387be0f745b9913516b14b9628192e4aa8305245148b72aa7f0e2c07a8492a9ff146c92548538bde18f23d6c48d08c20e7232bc67f0cae21143d6885305da519c35c433d867a2a3aa79c54b29fd52360b0948ca88b08e4a224531818a14c20f7c19503dd00261de80088b5f1a7c2d754d38d3a53ca96cc5ef29a54b3e2f192d8a5930f64967422d8d164b2204fc731013d070e0e1822c8ebb1a0c3ae553d80ca168240ec5e325b2074440e553b8bf6440a3d3c7a710a530362bc8c0ca5431ea440d82ed25421af26c0cd811f663abc0b78dc4a903169490595068f7b0b6c3de85a4813f143404f8709290219642e38726813f16e42df809f0e4d54e61868a8e885f07a421755318c2e478aa86c73716c12a962bd857915494f8e2f994cea6af02641f98318a48f4a249c993e2a3ff0e2c2ba92469aab1cdc4034a25861a28922d2c2db1aa90c965be858117150bfe117832483770bfc0dd835f237e3a242688b7e8b4706fc15142ff8b4a168c28482fe8f1b216437c45a38b4a28a417fc2ff0b462dc22d2c67b0cfe2a3217fc35f0d3606ec8ff82db09e213bc2d2953083774d5c17f886f222e1e340dd867d0a2a12cca868a1483774d5c43791172a1a281c438881b242a0d7c34d82db061a06ea9abc78d05fe0c062fd851522050bfe2d1886f222e5434438881b242a0d7c34d82db151a0c3433f81bba6ae0c0417f8203037554de1c1839c89731a4425c40df8156037a960c6050c4d288e2ed8a22a4ff1a4491a839b0aea49fc24551238c324b0248cc1211231112e22584328b6700f401d8304893b189c891840a837721c440d86bb0f520cec0a1932505da16cc17781bb093a1dcc3ce5535891e124c271839ca96b1794a5a45a38686168aa99c5c708454e3633f9356a59719f49c651858dde4b2a895d1850a4244aa971c22325c5549e26b853aa59b1884a9341d58c424b320ddc1bb03a954c61af91bf17052f7e2958bdeaa5f05245b8478d8f1a0c841a9552d88ba135c25e84bf0cb254ae8a58490aa53174415145a38d3619ec2d153178af6213a3c6d3170cfe1e32a93c0b1054554962888838a62f4c5c3c6c1ed0f0f052454141ed8a2228a20eac78d0f0e07b492c81d4a62f0ce434d835f05b616cc98b881b242a1ea4186935705de1aec18080e30236) (ReplayFast.packedGroup 6 0x334c1ce8513091e339467383890875339e9e091e699cb334c33286710a9a0ec425d8b850b26334c2a683b112c2339c5b38ce51aa212949e08c9a99cb152c5be85771715334e035806d062930466088b8a981b021c2dd95768c73170c2dd918b23de18e2605cc0b0a962e1c6068c12902320441e683cb1aad20464088d66971f35742b68ce48423177c3408211251125862a793bc8caf195c4b0873f010d25865c786570b2619942e186710b76197431c86d912c247ba5c7c6570b2605060a085c30b7613948f7863a92c304e42484657a7da2e2c60b859319a225843398b8f1a56334c0f385bd19da0cfc1228b070cae30ea676c1e71439334e2c98961171e34ac2e68673066a0cf25c7c6710b9a16ec5c787070e821b8c09c831506ae019410f86d704dd2e3e338865d0916260e36a831692c3164c2a58d7d1a8a334c2a98b7c810f021c5c74953881a29522c9c2230b264d7c18a433d960e0cf45c846d7a4a2144c9f24593a60e1b4c36b85930cca170c2e58671008601040238983087e13044a991f712c1164e98386d30a9e088c0fa8ced2b5a4c1c2c986d30446199432e95af125a33baad7c40d2b624c1c36985930dae56bc2a255b1ab5a4c1c2c9822322ce0b0452a55af8ce2152c2a695970dc510362068ad4ab5b4c1c36985c30b7618f2ad2cb0706b62b5292dc6d3044619942a5865d24b633bcad255ab87b256a2ad0c14f2b4156a61109322ab4f10841ce55a38a96088cad1539da73a0e72ad2c5c30b7618ec369863cab470f5c2ce42e39942329c1718ca8ab430554631559f842646e2acec05f00b60b1a662c20704163312acdc5c30b7618ea15bc20b019a0ada66fc54d096a0eca661ccc30aa6337aaccc1310371565e289839cab2b02bc220478d8f1a1552ac9c6030c0e2f4aac8c1d1143934666698d1905d231f2ac7c4a11909563610b91b8ab17152cac4c06700ca166a8f5c20123d5557e2a6955e982f152c5be85771709304652a82ad1439302e60585810aee305a605c54b18163042680c6251a01561e26e86deab0b199432e84e50dbd560e2a5854f04b608640ee558181aa06e29ffccbd27fe3292abfc6710cba55f61ea848ea2ef186c8bb525388ba135c7f4c68f24a537260a9815d1b913b9e7738ec5050638823ccc7991d6605a46d3479982ca1e62120cfe9208e0904709479982de37223c8c7910f3155ee52482ad1425530ea6183309d0f16e47435579987a31f40b08cbeaaef1cec8c1528d88b64a329c8c5e50cf615ec9c89236aaeb164c2ca806e9d17437c745842b21a555ce7428431219d552633d9548aae3439486b842b1d1d55be70381551ded1f1e30887c6aadb0f84939556b87a210eaa1dc349270545de2f882bd0c79246e01a943a8a1b45dc48d956b17162e24286883916a6149c5b0536f8bee075c9b7556b971214348b7491ba2ee2e2cab5891a898b010c02384c4aad7341429683ed16a5246e48d89c2aacf4aec25f549f8432482248dd17717162c0448d93a5122e4e8a48dcb0106da246c5678917149e46b48e4833910de1d142878b450bca1bfc27f8a28961b143c58651ed8bfa47b2a41c69d03d247241b4887310e247ec90a949f29a545de8bb948306e22c02a41d13513862d4c294897316c145dea4195670a1245daab3d567138614a4a86872d2ad3171c6825567a26a2d4aa41cb0128ab520c334867528a9544624f84a51ebd45e604b809b0be25092472c5d10b825442388c5fb0e210a368f9917905191ed6472886c86831ed48de42898c1e0a22115c34104560d8c321c6130c8555462809236a98b0d1c320522b87c209cc9158434a45b1a0c916544382f639e28c6c3e3297521b6351918c89fb1bcca6284fc8f7b1a7438e46538d4a1ef2328c5472885192e34787088c8b1944322864b0ca621b2991c54b0b391ca6aa8885c8c871ca432186492645190e8cb86430e5144761a0911caacb0d7c98953838bb20d4269cc6a127050a261ad85a503d234e41444397872e124a8c6c60d2319558e22d851d0d3e169a17fd1f905fd54c639b9530aac316042bc8b7e83fb00f40fe5455a8aa1cba9c2c699074618349c254a38c0e528aaafc3d307611f262f887c8aabb174420d4087810e2b529aec69526b9556e1cf95598af21d6aaa9c3632aa5496606584549083219443191fb1036210417a9258aaaf0dac564535da6ba4b2a9c2c579270955568e48ac8aaa70da455c5551a20a4722a51c5812945553e87285391f554a064029280a80b50149394a3b8c22184c51d519ba3362062981c2ab10a528fe34a950326064b2a51aca3506be28fa42fc73710bd527e182839f293d1fde3fb84aeaa9b1a8456847e58d461f92406c5071019478628f91e0aa97172439755498d2e17642bd9260aa871764a5693930df139861f08e60aa770dc4395553996de16045b44c0f8af615dc60754fb89ca1a2c36e54e780d601a4a2bc59b0dc1503e2c5863e9aeb185c6ba54098c3a10eaa00c6050a561a7c38a539587a20eca921c6ab0dbd35d62f58d74a413037416751f18bca141c37f50ff87361072470c50311c13da628192729cc3184493948e18bd2022c4704e378d3e461a687c50504e5341622f84fc98c3146c91648598a3a48b240ec73f22711f1e34a87148f4f1a442b247a58e8a1bfa3c5c73123e11e2622e92088f0b))))) (q (q (q (ReplayFast.packedGroup 6 0x15341e795a6809b02743d585c30b9601342aac44122950e66338865d0732123c09b943501f914c62988b9f0a0a2e52298c5030a0e2f22026c5cb0f56170c04e843f16fa199433886730cba13f45c9855508fe121425d853107ee2fa460687ab0a9615341ce83d7032a1b3c3af876324221f0c02687b11ac501362a5849f0a5e2edc5dc804d0af235c25f4c7b11a9914c63388665097619cc32e84fd0b96170c04e843f182235246a58be9221a14c2608cbbf181b355c6ac849f09de2ed25dfc195181915563d58b930b96170c04e843f16fa152c2a6855527b20f541ce83f7032a2efc6a68d59181b031436787630fe250ca5dfc19502b231cc63880c5077a33dc36745558cca19c43d580d909fe11dc20a84bb0136079c29b8d531ad231f424f81570aa92e4e06c8d4f1ab62e4c6938bbf18f200ac0ac8d6d08ee10544a98d65013635dc093826504be333c67f82050c4a346a5dfcb931a4e353c6ad83bd018a19943388b7d0a96153423f8485097635945f487630fe211441fb839d07ae2efa5f4c0c5262a50740bb9411279d2efe6bb8d5b1aca036433285c30b76197404d809704be006467f863b24a2189436f93f91a292e4e0ab815f18f212146b64b7d884e452c497c92f1ab610ac6a7478d8d02177c3c641cd839a2df424f84a119192df66a584a9192115562e1854b0b762edc5dc8bbf0bbe1a04380886512f215542ba85770af218dc8c58b8692a719c42a5854d0cba0f5c9ce47b18ce219943d5914b09761ec2497c42d086235223d8c5cb0ce213fc27d8b4f0b76140c2828b93173e14749bb800c8f571ec46a087ab02a632b23d5c7ab125d24c61e88cde925f4f9c3d8c931181a304469f892f0a26010c4a98c6f006603a48d380711a8634f45f487b1099a1fec906930118a2053c5be492f9a8605fc6068c8b125e1dac3bd8d3d019e06ca606c953181a31ba616c6650ce2010c02384c0984f010495e4c1b84de0d5a4fdc9fb13d20e8c4ef4c1781d2469a608c95308f631ba497c0e7125e041a606c12b08f634fa5f4cd4312a631bc01985c30b96153424b892f093e322c69d804328220edcaca91a692a7254c5f44c0b84fe0bd45174931926232b20f0c26503c10a4e109829323712df6a208c2c8f630ee41e483bd0f6234fa4a9c93102b23502498c5371a8924be24b854d094212a469f93951a751ec666f8d3a8f5714e46a246d586a606e40d18336812b01e404a440d844218d42cd438186be28e2184cb6903a2284a172c90f259e227215ac5791999050615a817902f6310a006c309001a0d6436a814114aa303456a85c30b9a19cc15089c906ba2c1c1c0832e82831b54006835914aa05042e185cd228a2fb41504141981a103456a800d0b9a152c2dd854f02820bd43d58cc919b62fac17247ab8f5630341a94141981a10343d5814106a6341a3d5c6d50c72295236acad5001a0d642e6867306b60cdc58346578c52467c9c1400d801a2b521c0c54b16fa2e442ef82ab06721bec432882f070233045c54381970a305c1c0430b8a9e084c0fa41bd837a329a184c309061518e63399420894f03542ad42b599020634622400d894e0ad400686570c72199433886730cba27240a284fd16e5195e25382b50b9a19cc19b83528c730db41a945938e7e2e2a006c00d14a9129e2a781e70a96078425382e51995129e15a84a706722a3c2dd865d0e12153c0f3854b03c219c41698b7d010e287417286850bc61ce45c58c1719a21eac36880f5091d129e15a800d0b761c1c2538a5506da27240a2918116e5129e15a81e7069d0c262a7821703e90ad60068b85094e0ad468e42e5951e56445be42b58b9a19cc19a8a8f0282341c2a7830905ca336c0fa81f9053a0a448a28069042e313467a94031a56164c6438077031a305c15a459381d2164a172c1411a0e0c342a5854f05f2321c31c859300d204bc0ef82e48c73050468386650a96153c2a6865d01d20b949e681df1a5601b42b68d1f07620ecc66f810d223e1b7c5008c0302962ce22c9c10f034232a407e93f4894f10340f38a8f068a2872206ca8f06922e421c0c6030c510c2e04381412b0906f69e48ca2801b153c13b81f9001a0ddc4a98cdc801b09dc2e68673066e0df40de83350a9e07e40a086650a9619745be8931125a021c206830b194603740d18c4700ee0034a4a82c92aea1b6c29c86de8617560c0a68153029e319c6748c27090a036c12f8cc3292a0b24aba8cea837b09dc4a98592801b2e14352860f125624bc2a58b7d0a9e09dc0fc8cdd06fa05dc60d814119b2079c31c8b91151e219443188690d020b4c0de830b23f6485418292b5237a039c25383810019164e5c286a50c1e021c2a58b7d0a9e09dc0fc85930672306c0a086650cba195c36a81e70c722e44547886510c61a0416991fb242a0c1495a87b1237a129c2ba958716cd1b565c280870a962df413b854f03f2335c2e185bb18221ce45c886fb10ca47ec3d885750c75195e0438b850a9e09dc0fc8cd7028219942e185bb0cba1b6c2ba87b1104a1d1431c863d182118e62a58b7d0b9619c40f38b91151e177c93884ff0a0a13ec5b945938b9a19cc19a41418b26170c2a5854d0cae1b546698c0b23c6050431c806b0739334e272918a9817302c6be46d58cae19942e185cb0ce219cc335854b0a9a197418b873f0daa) (ReplayFast.packedGroup 6 0xe9625080e7032224620b0d3fd009903069f880cf02c2030404a81511a410e6611080310cca19c42a6829507aa51848aa813b097d07ae338849283bb0dfc1d2410583d604120b0c0cf019a33e2026c7ab02c211dc23f8be9009905863d58be7182205840ee93ed12c234d20b0c7ab17ce12140b08c75029a01320b0c1dd0f562f9c408855510b60134095830707320fdc24283a9081a24e4598816118e2127c63c416190b604ac183893916620584617849f187110365f387ab102207742aa839907ee12141d4841510b6103402683070b86172ca20843f029a04ac2a58c71188210ac367875f0ec6484437287f1099a1354016894708aa128c3599372882b216c026812b124231cc0158b3087530134060944127e10e663d58be7009a1f445f387ab102210342aa83a9073210542428c70882b1214639842918f10e665f387ab10220774206855510b60134095802b009e1fc4612896f082a2cc43a989210d62115c311857b073125be6188c2f286630e249cc02d0052305a42dc96115510ea6026812b0f56152c1d4885b124211443f5921109aa24e4242814d18e124e63e2933900020e9c2bc8513127124866068d4890b71eac02687d1817a03049f8807928b50ea609584cd0ff61f4442d80cf019a03046a48cf907520a4c5c7485b899a20045be931f1a9115563d5897d17cd103602687ab081a2f9a0eec7ab17ce01340ee840d890a053463d41dd8f562f9c026848503ba053463541dd8f562f9c242840d03ba2efc026885b102215545f387ab090a013461480cf0182144ca208c30881b199432e86df0b86152c2dd802b081a31d45f686b50c7625ba2aac7ab17ce07745df86650cba1b7c01c89211866155462c4c29809a013c40187fd029a31d20eec5cd0a9616ec2a781fb185208341078209040633cc6638cd903ba560c5f54c2983f6153c68b820103ea33aa5dfcbe7177e01343d58161090a31ea5dfcbe7009a1eac5df8161090a31aa5dfc04d10b61eac5f38811184a2efc2428c74977f013406380290f56152c2a686b5177e12143a9803f18e130960b0804c92fb152c2a68bbe92df25f415a896e982f30949f68c28981b127c6ad4be982a6053463b4be7809a06c429e4be58086305a5bec3c908a2483c26646cf82f61b3a555c12b023a3242554c03f007a338242dc12b0dab04a468640c1819e0302206c02b005a31921eac5c30b9610ec63443998a962ebc5d88581175101363d583d5181a103402686d50a720e6406a81b910b619942e185cb0ce2173433981770346067c19784bf260a0734408843b155235646a68d311ada3494214832316252aa60e686650ce212fc554815f1a452aa660593cf191d216e1cc80d50cca172c33885cd0ce616ec0dc84fb0346067c29c84bf066e204498281cd1556216cacd873d012a10848f78aa916fa4fa42e585c3087614c40ae8c31185e10a461c4b7d97ba05245914aab8b9a19cc06a83990372068c19b873b06a5216e408854b15522f9c42d857b0af22f92554cd671a6e2ed464d46d5981a14dc1ea4445a7ee2aac15a8581155101363d5804d07aa303429b84450ce2197429c848e888b172c338847f18b21214222930518a62df427d86d496fb127c62e444588fe11145be46d5890a316c9828c530b86172c62b843f0daa31725dac0e7031e246236ac4ef08522ed2206cc0d07aa01343d5854b0a9a0f5c1ce86d50a7231442428be9081a04dc62c81b902ee068462b844518860f240e68c0b81ce2462206c3d7081a31246268c4b0b86173462782a52b1a302c6234c5187aa303429c8c508dab0f5460685390f560f5460686d518a319c432e8537091d1b5606a804107ae10342a5854d073a172c2e686730b7604dc242910108421fa410e81e70daa09b2626c6d32b4510362a5840c981b1eac0268c45181a11fc242853c981b3034ad08c22981b01e40698c6302b2516c65a4555882a51021eac04d197e1eac60685550b861eac33285cb0ce2152c2a68513073a0f3c25d843b1aa6357c6b48d7908520f52608c54b0a9a0f5cacb4c0d8aaa14ea5f4c5cb0b764e9a2aac47708fe155401b85c30b9616ec2a7854d0842135c982843b18be010403c9329004a19c4339819f01e52aae55593f6977f0f3cacb4b938b86152c2dd85972b5218f24a9c5c30b9611022adc73f0c6d1556338854b0a9a1974abe839c80b303642ad404d8f56172c338804d00b232c42aa8cb509f6254c1fb8b93195e2efc65c4bc98bbe1a046b04b93813a11124a9ccb1013a170c2e5854b0a9a0e7403383cf013610fc65781e71725155665880c50072152c2a68477090a1054659895318c60e748b58127197a00ac0ab80671952026c11e826504be32948ad93ff231d016661195a102ba121465a404d8f56013402c84850aa92ede6be8d011abd15563d5809d00b211145db85cb0b8610fc2aa87ab08ee2fa40aa8c3318622f2461c4be98f5611dc6398c7918ea2f2621583d4976f111423b8b7d8cca19c425d4555985e055463844458b86172c2aa43d5893e2d3202cc09d006e11148a58b7d00b20ee41ea957f2442038407481cd179205746b18bb719252f266108c33176f063448c4b93885614c25bec5cb0a9616ec2a695a68f6304842528b308733152c2a6806b00d2018c09f8399073911162e585c3013a11142e5854b0b76)) (q (ReplayFast.packedGroup 6 0xc6c167456b8a2a15ca17dc2fb0d1600dc0199413128e00d4473881111be01d42b188d911da181425687d0859f1304167890f05f600dc2b18916859f0bec3458035006e0b3c2b58975252622aa2b5c56b121d0b3e31189470d4200dc17d80332826016c02f823d059e24942d391992aca0dac48288f5232221ea2d3c86f0e8a446c461456b928e181417d868b006e00cca09803500ea15ac2fb88a1113e12b449988a28b371b3c4ab44c189820bec4a38033006e504c3458573126613fc2898515251225a44ae894307be49cc305898089830bec019803728261a2c2d3888d0ae61b8c49984ff0a2a116433a89470d4221742609281121513064a3885d0982166c28e890a8b3744b44a3895d223a508447c44c18e26017402d805f00c213042cd852b12a9223617d80370066504c42e9105128e237c3f8860b11d11fc68d288db1fea44d447145a785f61a2c01b80332826217488289470b4e226446f8d4711da18147fa87d19266238a2d3c9470d4200dc17d803310c6151c37488c305a61a1442384590dc5159e2f585668637155448742fb8fe2169c49f88d30d2222344ba81d105f6022c02e8031006a017c18d87d11b9924fe49f89470b4e19e417d87f10bd208f490d835110ba44144b0890b226a14243598905920246944824961829223d249fc5a70cc21fc411e888d06ae08dc19a45a7914e24cc485888d128e169c17d89050a3a48c449248a7806600dc22e84d709211fc602f8061128e169c446896105f624fc3f88d470b421c4c3a08be7114e15e42c0897a914f25b42bd896a8fe3258445587f1114a19ec2809551114e15e45df91c292c300d401b86910ad617dc44e493f806a00dc49f86910ad624cc2fb88a2927f22342d382fb128e1c4c02f8061113a351c3a085a1127e242c89a8900927f2f9c5c785090d6624fc49b89570b02256249fc9750b02261249bd1a510de1d144998679126b141c91b4933806600dc22f85090925223601980370a2a1234263868f092611642aa84d124a625842d3890b121e245c33e8547128e1a543748a3f2596147442888c926fa237a2f0c51d2495169e17d89470dd200cc01b85e109fe142428a8967130e0f7c8da85e5129a169c4ad845d09ae12444bf86590cf2152430591c3097655441ac839f10ca47ec2db94d3044e05140f291211119169e34f845b0a3a12b42d386050d022e1c5be89708bc30bec4a38033006e1acc4ad85e112e215543488b7d130e124c5c3845f0c0a12b44b345e18d66256c17d89470bc2261c2688961170e259c463c6050fdb0f7c7b445e185f61784359895b128e1a043f68d471152231c42c8966918f1acc4ad869f226a25343088527298a233a3f6c6b312b60bec4a38b870c0a12b44b39135129a0f74223932712fd12b61ef850124e50bee018803705f612b44a042fb806a00dc02f806105f61d5449d87cd16fa167a3c1c695006600dc24686b30926131c49a845f0d6e1e0c49b4755806200dc25642fb806200dc17d84ad8a26107217dc67d0a8e251c34a893d098e135c17d885110ba4b2c49f8d4709a2227c4a1911b118d0bee49a89470dd244143f691a5126644d449b878f08b612b438c875505f6236249ec67d006600dc24684ff0a12145449b8943251a177c37c893510ca11748fd84910cb224f4aad84ba97d30c3416982ec97cf00c401b8e15219210048734bbf90ca21044bc8899259e22fa469c68f11a52e3e4b2858112c52df601a80370d2217ac2b5496188be00cc01b868f16f925262a39212928f251c496424384863f2a3d2c5e50f49251e4a4887b006600dc9a38aaf0cb2199c4a3896096fb14442494ac19d5605546e049499292050c47a4abb8bb21bfa534c5fb069d25f60ca818d1e2525de72081911c4525be33a8492929325249628961806600dc4afc6590cce124a4a4c033006e479496286590cce251e2998490927319d42484921a5da3c32478d4bd1d5922463449292910f365c0a78ea4910704a4765485b81622fe4890481191ce155447847f18bbe179c45247d191e2234c18689868f57255c28e89628f1f24d428e89368eaf151c418878f22151b3e4bb852712911ace019803709ae12322cdc4c10a4a147c4af45558d1a4f8a260c891110e147444144a3842e0f4c2cd4415879e54da206c2df28410f56032806927b645221d4d12f07690e6637786f506a50e4e23884810ced0c8e12990f8837b1a943ab4095898e14ea025c09500960304640804d0716172c2dd8c8f018a310ca20841b0a6e327204ac1bd012a07ae0f5804c812b06f404a804d071619c432e853509210b8e12f8356837b025402585bb0b9601341c580bd276200649338096812b012c06080bd009a0e2c33285cb0ce21734339854b0b76153c1ea8cb1018a03446228ca5008201e414983a92882486404a8ca301e6106c6508ca9066a11ec65981bd043e459c1c98cbd07320f4c6558caf09820c8c17e84a5157506f665482e3037a0d0c53441eb871619740f543d58182012c05e804d0ce21734339854b0a9e32c406280d1188a329403c829307521fa490c8095194603cc0f38ca119520cd41c98cbd073232ac17e832315810ea6018854f0a9a309a025c3a90096032c0608cb10a72357a025c3a90196012c6478d57074a356a1d4c0c11846012c1d4853918790ea661c8c211866) (ReplayFast.packedGroup 6 0x271433d8c612a8e26f2126c3dd0c0e10ca124d1351371017e355868b187d01762ee8229055a092202dc121023e41aa028c121020d00de2fd826b04e207040ef4035870e5182019c4b508724caa018c505174d009e39a953a801f0bec028800f006215d4013898512860abc4ba85771301009e00788fd004e227416788af118600c42ba82af0ac64d64487403180a2245c408800f11860bec304892511fa1a0c2ec8027113a0d1c1568656804f0b3c02d805f00a20b3417d828b00b9004e85a82872021003e01389011022158c12684470bb6230c0198035006e1b9c341800f06a21be400984071fc20bac7744013806600c401a8d9d05d6374a007c4470bb6185402d8027001e0b3c05b801300be219442e882f0c5609f462a94fd04f207cc726427d888e176c167801300be09f414094fd03e6338a2aac5d1083d009e01385551259159e1ad92d48ac7014448b455580a2245c030824d11860b3c48f88af0d06235418692651225154633f926485cb0ba47b140618d521cd4897405d86a6526a028c8c300be0174028831f1122247c172805f00c215442ce42e585ca243c16788af0026017c0f9891311aa0c342aa42e5806a00dc2b3424d85f62492028c2fb124a014417d8027125a23f439985a680a31a2c0138811125a017c37380370ac60bec39986a900a23bcc2f88575121e244c44e82e50a8e07443078229049915560f48c9887f329a43844289845e0a2217dc56b05f50c6e0f4886c85f70c6c17d8555059e017c03083f9117613442d08573276e22c22b9c2cf09a222e42c08027117a027c45a80310a06460c28a85fb1c1e022c44a43f989a20fe42a38b870bae18240138989013e259c37582fb276e460ca0b89410bf60ce41ef945111510fe617d8027276e24b404f805f00c2155426885a105f60b3c02d890b11fa245c16685030b02460c28a90430bf60ab444e42fb804e1cc449640279022009c17d89170c261ba42b9889d04520ab42aa890f059e016c02f82cd006a230c0e88fcf07f20d147e343f986721c141fc45739022009c17d82cf00b6017c1668613006200d42fd949b235609bc19c88f5044e21d446a43fd880640ca013c02709a224921fdc2d526490fe62aa823d059e00c401a80372b3a230c48785e303a21d5c7e38fcf1b963f241ed870707f635aa158c5ed0d0e0ac217dc02712490ac639c870a855f00d401b94a885170b3c02d8031006a017c2fe8235059a09ba13dc3630c85009e0188037055e10740198037055e1234263802704f624cc45382b10ae60a2c3028035128219ec3c18a3f0aea1f3449d42af804e144c47e427b804e1a2c348827b0a2611e44a0893d127509ee13d86910d1619e4013828b006600c401a8037091a1acc26382af27060ce415882fb1282233c472911b275a22a217dc691147e1d5449d42b1806200dc20e878e855f0a2c431885d10364414157869525961eaca8142af851618144ad8ff512cd09ee348868b051600cc01b8509226a123435984c704f621741579105056109ee02f862300c21a2c34885a10cf200cc01880352706544ca1d817302e221ec46640278516009c13d867907f109ee013828b0bb21814499827b095a0bec1fcc5072a250bee33d868112ce258c2b982fb09fe228c1a586fe84f724cc45389552aa21a0c464402790ba441401386790b35009e42e910510ca20bc14585d90c0a00d401b80270f9a1a44a678575114e24cc2fb862907f20ab41fe88a0804f009c42e910504f6166e453893307f2472446f83fd8516472430287f087f30a2c30282cf116612b445a427b90ba4414432882f12f20a2c2ec86050dd20b3c34588ad119a233c2c0928b1d1218a431383f904f61942013c85d220a00cc01b881707fa1a4441080270a1244d424686b3098e0abc158c95b234a2532157c85d220a218c40d828b0e26017402d805f00c21a54a8192cb0b35009e431881b10ca20bc14585d90c0a188c1678027116a259c43b8795171e1a5424b86290c4e1adc35c82af056211340968b309043205c1fe869110422174882886310360a2c16791c9116e4e0445d48218516181425683fd0d22197c32c881710ca47ec46f84d709760e7c47788e72ab223a21fec85d220a0a2c30282cf114e0ff23cac85d220a0a2c30282cf0f29205e42e9105051618141678033006e1a2ca0983fd92660ff43cac8b512aa47243f843fd90ba44141458605059e12b445991c911bd0a2e44682cf11720a2c4ac88a70d661a4427f896d2512217488291c911d90a2e167888d1172184c14584ad12ca44d449b894a849b0d1c2f288171042204c418879510c609341fe92b6911b2df444f828b059e22344568895116e07441678895115a1bdc018803506ae373a446c89f111a229444b83490df6217488291c911312236455888d2236217488291c911cd22ae1a5828b01161bec42e9105239221943c9828b0452179412681d1117d227e14585e5113e204445592d5118522ae2f888ab067231b411a88f4915722ac4088613113e0a2c2f2927b0d2a1a7c35088df11de00cc01b941291571a04341888c913f0b3c457836911a922465be890e8c8708bc321428b922e23f4289828a911b2df4466487b993e363a408c2cf115d1f4616989488d9f18141b590d08b4f17bc02844c18c0a18a217dc035006e2242167c4c105f6))) (q (q (ReplayFast.packedGroup 6 0x25964b18feb0406406a4b1c201041e082c7f7423381a61fa4119885492c34acc012495d910e059ca05427984f2521a4adc15702b63632443cd7b110d24861b38a3885030a040c9817d031e388a140c92102f605e471540038502000a491c959124605e40bf8e3092b3248c4bb495783464bca4aace9702b23d42201c955080638441ff8e028807100420190c492ab42fc703840721c52536ab8842d08523a024a5c20704163f3a4a3ce211dde3c042188ed11c423a7475d890d823e24324a2c1551bc5250e10292ac9283088444c493f812601ba146c1e90a520e8c146493d9f6e0564759493b89ba150a204c5db105e1f7420491ff0c4d1cce3998d74926f08c43d9c54b0bee174a3bfd12d220a0b6c1af8d388457179c115428d814618548f9828d0f6616d43bf40118d6a00420e0c1c103b524ce1e48c0a925b049c095812d1d4524ae4dd89c90a3a26f2492c25104c20a62491c17b12f9238622388e0838f071c0fa491f829226ca48ec153029a3bea125c1e90495245e3a684908d3b1a8434e869f15c924561ad836315b1244e0aa814f1d4d24461e484d4921f035c037490d85f20a9a485ceb3029e369a484c9091c1a05646d1490982aa057477d4905845e21d2480c045042e01ba0dec2d30379178e09485e291ff04cc3b34245a826090e20a82fa847f4eac121823f048a3782121c2431ba91e26355878891fb128446d4831874620c247dc02f005a00a46e848098fa220221fdc33b07f523e6282956291eb0fc41f9802491df452ca6648ed8cee122c1c5804c904f018c18a449b8d32209c40d92d10ade126c35b433185be0cc2474cedb05d23f6a473c30d0d361aea472c16d1b71238e05682bb2a39237e305860514c9086e10f821b04d5236e09084d3128a0142459c33526c619cc16f88b291b34414a8148d58a2a14ea209c3df0c0a3fd4a0288728703554c1c08a2e820b16fc2e38413284a5162052cb45055a290a003c73b24d900162fb8fec800707fc003875f014a000c0028104918310b405448bb86e24a7a40ec36325dd13ce1ef850309e51ef630587bc8fbf04b4189446588ca3e8c0af8f8688cb054c0a8908c881703f400f81da8423102c1088464881f1aac26e881c8423141410888fb0bca103c3ee886524e22302108c211121a22ec28287de881f179420748bb86922302108c50504211f7e28987de9137075c40fc3e50915142e34584e50e6a1aa436e44659212247434584e50816244489a850908be49f48a5846511fe240c1d1881f122a226c28588fa9137141c22390ca903f244448e84e50a121a2c93e913522961194205890311fe0e8c22f85a91256149c28588fb0a0e434a3efc02f0bea1a441cd88bb210915661b891d288172444491891d08161cec9f7889a88171cec3b08029005e134448a88fb0bba1454936890d0ab2207c3ef840b11fe44d497289088bd317a497248d38be21cfc7ee88b519a915662eb8558919f1b84a47863e881700a401783dd0bb6111c20548cd836a06dc03748c9909e46a48d248c38bb6111c24e48bfaa5244c245ec2d32571178634185e085530da415444658d561192108c02d005e0842207c029005e0f7c280840e8ab300b401785770ab122ee014802f00560e6c03a8e011dd60994a17801b003e11248a848b98a0a1bfc8be82728fc307dc0fc806d00460ec2306c6a30746183428d83e108b61f84219400f801e2f9245bc00f24b522d600795749167003c89148b1801e46b2457c00f274522b600792849157003c88748a9801e44a2453c00f24492296007930c9147003c91144e9801e13a2450c00f240920fe007883e913f003c8e2489d801e472a42bc00f10ad22660079154804b003c012406f801e01ba1fec89907fa40ec200903487fb101c1fe48999bbe37741ff8dda855307a415448978c2e532244aca3506d20d8c55f48918d02453a359d38d0d662142420c5df0cfa4a2442091c28cdf1bc4a7445af801e19bc16f82dd046a448a154c86d235216ba152c1f72546085c37041ad8c32476c05885d1054a0aa47f982bf05820eac8a181b5021606b2446c5470d0a0b4c422487b8ce2199c336865f285121de0da8eec906f187c0f9478f8c121e3a418c51b245507f601681fc9043175ca5148178cfa4e12126c44704992046341943a8fe30f8c9ea47e58c1a1f923dcc67b2a85194e1ad86528ca319f432841dd87760772019c3d10065009e35480268f570dc4a2a47958a2e51a23c8c62117811e3e2ee937a8ebb1b9c3ae464f8cfe193a3c1c67f26c91d5e35291fc8897181c22547558dce52d2385c5bf29d91ace33f937c8d0f19fc96b46798d2a4c6a328c69527e5190e017932e80af011402b4629801e0f6411092048bc7082c16c4187830e3e6c7dd819d1c89061e2f190b3030e3a3a2f1c18b031239ea2d3c34b0692281a2cdc34d09650f96007839b08c6472c1f28091084515cea8187b9251515ae22e84db0515158e91f843d203e4d1225ac2bd0fd110e6aa089c4868f099c12a8298820f05e40834031806230042818bb28063141c018424b84520ab441b879104950bee22e86ab18fd0bae03380650b3d0b3e058862106da498a157c5270a5a2792145c68b091d0a1e1e183cb217109f622d851b0a0a4e62138c9bb138626dc1ee844704e2272499389c084e326ec3988735138e) (ReplayFast.packedGroup 6 0x14e4311859710f9268e0a68ed492fb188c27184cf0a7206240b141658a72062449f416392ee25f40b2816302d63bf20b2d09f02ca3b724becf911d6205c47da496f8b7e4aa24acc5b929f10e5e44e8396927f25bc49f89591b1a05cc756496f92de059c0b1816b1b4125bea49816502d2365a4acc171291a370a49fcdbb291a3a92442c5810af62ea243ec9770b07160c0a9814d1df9160e5f381591f69095612a8eb102aa371a0fec62503f90f461e883b4880f031c2038f6e88df05546df41898e620622172c95914ca0b92174c13512f90b965508fac85b304ec92641fd987e27142bd89a283370ba40fe418989ce138c29c8189090211c423f819b04d2188c07e8353278203ac5f294c31842172c20d85828337062423884810a72139c07e835301d6530c9df8c208313260c0c4819b04ca09a41a981eb0a72138c27386230b2e0bac2cf869100ea4ebc04b944108de006455f8c21022631920c4c4e3033609a4132825f03d614e427386f1098e0d4c0c4846f08fa159461082d90e3e187c99980d323260b7c0d5822502260a0440b893f11090b6612c947f184906260cd895f01a60d4c1328eb7097225bc12f853909c6139c26383b5050e530c1b8811505ca0624491881728c62214049806f03f621f416c42e585ca309c3128aac85cb3db47ba8f731c6a0b942188c568337260c0cd4c458bfa108212ac14d04aa3bf22d0c4e723dd09560b281691b49066e311819b0e461c8412a8a4b03d6138c27386f106a60dc411a836f064e0454999841d23d214e437886230ee21ecc2d080650172318a614c597181217dc3b8915d06a5292e271913684cf14e4622425583361c8c52582550de207ac13385d30a721c84273835306e20dbc1938115266610744428923010202ea54dcc0704e1292e63387710a72066c391954703d6139c19c862306a60dc43dd919d022a25dc5258271180e371c54d815d1851319e271819b0e4207ac29c84e70de20d4c1b88327189a0454999841d18c7248c442419b89c6188c0cd8c09226e319a0cdcc6304aa096c29c84e70c460d4ca6182df29c6044c9a281a904e230c4613819b0c4a314a631cc6318cf0d4c11a94e30b7209ba632c28104e1318e128853909c6139c1a994c305be538c08993450352313462fc2811109292e5428a4b14f9315e5518a9698ab05bc6db4c5397ce3ed40b78dc698a3175c33e938725951ffe1b287fe9313262450c4c4f8c0a564a1cbc691072e0092490c69126c10d761ae892085fb3ca482482fd1fe11dc62df877094972a3453f8a8114962a0a552c5d90bae2dea551c623154a16045514c49855a282c50b94811419305680c8e5503de405a1e0c3c7078242da607d45f0d22077a604c6d116e92ab63898aa19f723ed40f78e429537419c7f182e91de90b9675082e51ecd288e2ec85dd14452a666078c151811183654c8aad1542183454d4b7587b247a22c1c92318910326015802f0052366a063c0c701910a1e2c18287219a0eec85e497b807e25ea203cb751f3a3e847cf8fa91b7e3dec787837f080e082c08f926e96eb00fc01d8f4e92ef25dc5ba8b7883ef07ec0fb8962989b035c48782b9016602e400e808118970ecca044bf9981a2fe2624c623034e223c1384c47807a00ec7824c4592b22212063c0cd018d032606380d1019236fa621c02b005a00a46c7419b9ed63dcc0cd8f06986330c40bc8c070c4a2efa620c98f055a262a603c17902fe3d72534c1911e1d28d621e83d1111d0ff61fe8a3514d218947708165215129a67728165215d28d67cc86251f290ff651a903083030ff44db818114d10a1e1de82868b07160c2c2857d180d30fe61f90531e8a0be48004c3f987e3cbc17a8f1c987f0bdc17e8ff6987b0bdc17e8ff892df19844b74c358b8255724bbc5811869034e069807912ee4ca2618c17902fe3d4a617c89f0ba530a67b886251f692f960698079265202dc5be8aae911f1874445c441087a0fac1d9488980762f92442c62304e12206218905a902f222c442888f1102205c444484b819a212a5f3cbe71d5126064c0884a977f05fc7924ad982fe3cd20c4c12315b106065df818103123c92613cea902b23ea2612c38b009a099413482590aca50c42e94c218de21c8460bc3270ced3046102820b1ec926060688980981b0834102820b11a23f5a600cea908f63ea25fccbed11a307ec468896297db081c1078fcc97cf3a843128eb097cb00fc01e8f1a808b0114109806e97833ddc0bc8f26977f06047124bb3824a049c8374883925a220a487c041121d2e3e5c790e70782433a5c7c3cb077a4362063cb8f018e033c6ee4b8f9b6e032c7b74b7d8e821c840d44ae59c8a063478b41818302061472e4ad98252047474947d389521f4a425d1591096396a55fc1a712fa06aa534ce351e0e06647b9427184e226e2532c9c50b0226fa525c68129fd28d675f81651ed5195e2ec867b0cad0f5e1eb9172814b02945074989855a29424c3c11f1d39261679b818d1cd917fe7d781791ea915762ae85fe9303030c71f497f808e0f3c037497d8de2044c390934292f700e47164977955e02da3d8c03b0f6125d650a82ad149525c609a811289d713ac36f496d86b20bd414f8a2e92d70e0452a496986be0d8c519496798c6055c65449658b76172c20f496392c6259410681ff1ff5)) (q (ReplayFast.packedGroup 6 0x3a12129d03b04a6030c74140038186000a4bdc0c3023e000a4b8d0e302b23bda4aec97721cd05ae0b5850702d6140c4fa493f852a4452478c09b072d094e129903a8bff059c0bc85ff178218947b0489382a2053476e483781fa03ac12b458389020b622b4cde31c2a1894703455d8cd203ca2aacec51e06189477b4493a1c6411431290f48843097ca39417b95ca05ec0bc8e32880f3b143128f0287fb0ff447842e582ce053477b41eb829a3b120c2cef102aa38120b3cfbd1eed02d60bc8f58812302d40b3847109021bc427180910e42061433982d8812302d40b3847b01220e4c398853905ca02d430e872f0cd21cc4a6141858de2061433b41678e6202d4048862302ce0b248ee81ea82cf02440b380b503d70e4c29c826682cf024405a83930a6618740b3923f260a10720b3c0b50a6607ac27284070122188c0b3842109261a442cb44938e42187429986f1146a01041ab81eb26c622ac24986770aba0cb416f8c2e8843477430e86f129c628d417585c110c1059e8ee8091016a0e4c29c91350a66059a205c357066900c60188a98880f25ec05a809107271fa430e844126960fbc04c42e586aa0602140c357072d099e1aa839684ab0f8c2fc842084a73d4483190091d0607f608f883682c717042aa40b582c604ec4498091016a1fa42728539034e095423d86230e2607f4133923505ca25dc12981512146427c0f78e7484ab058c23d847f0902024437881fd186a256c16c86690e420cdc398835482c707f412a85390a66188c2728267246a058a133cc0903a507f629c8091016a1fa404c801903fa514c3f48c6284ab1cc4048835683fb25c40d34181830205440a9814f1be90606133815f080d05ae4e98505139900c601885050a0e15ec5d141678c46518c2c192272af614144ae40b589ca1bc449f847b027603f40758539277e0e4c3908317127e11fc23d84e5083a25ec29c813b01fa00649e08623016a0bac12a40b581221cc449f847f08f613944bd853909020d5c20e813b01fa006400f93c102ce05ac2b4840b2772408c03280b5050207f40c0497b927e12049e0847b09ca1bc431185390e622df49df82d892cf05340a78d92927f1cc4299853901220d5c49f495d92ba25860a6814f1b3925766df81551801256e2dd85cb0835160ea3186250b050cc69d9833112c1255633d827c921f4fd44b348899e2a06447dc4887a8820a0243ed335088120de17c8002902f1874ab58c4a8f6700ec4bd460d82f22efa2bbc26122e9159e5fc8c0d1f8a082480d43fd829a053c6d040918a6602421cbc95d12b6221a18fc9a90686271a12ac0b518c90596ad08c23029e053460f409182ca138c048847f04aa47b418f416b8c46165c0b542558122059427184e7072e223c12a940907660f0601080fc872f024424081650e62138c378818505b219a43908256830b15342e58c4a812717dca1f409182ca18740c2839701220f8c91f8093260a03c21cbc18502ca138c18fd441111d06160b281850bfa52620c2c539030a24fa174c221121d095621b83c112dd06162b3804103d6139427184e702ca14e431181850226008423182550cb24a9ca9a83b301560ba4a04806f03b21dc212ad415034a4a9a0c2c5670082059439884e509c6139c29c8623098e061432c872112be4c14a049431286e1dc460481d907fa01bc0558d81063e062c4e089c5136e271c2839548830b07ac39884e509c6059430e8623030a44dc614418582ca139429c818528124c1425c8254830b159c020873109c6139c0b28539086e06143b88c4d272e0d4a0c2c3ef0e62138c37883972862096c8b88983111206122b3ca3502c9101e133815b1b8509564bb8254863f2f9c629831f0c4a36fc0b78fa88783502421e949d0432243a0c2c0c91b02518c12a8625078225542038de7030a178a1cbc1eb0972075c1cb835305be4cca2b2c9c10aee26fa232c465099f0cec1a48b0488cb18341a18a72863f3dc462a8ea084e3084c0e34257a9860d4a0b2c4e502c9094e849815f21c1062612982630ba505963118165090211fc0c485f709724ebc1ec859e831314e40c4816509021c4409d88930c46165c12b8be502d5095e31185970a72059409d889309021bc438981a705ca248c532926b0aca14e40b2813b1126188c0c48257034e248c23f8271098e0f4423289fb063e159c532897d0b8e4cd439781cb0d2631444df431f834e024c62f42718c46107413842578e6214e40b2813b1126188c12b8be50e2614e40b2813b1126188c27184cf0312095c06d81a705ca094c2638977180e501c40b806f05720c7a2b3c09104e10c7e09d873109021bc418f85658e42493218fc333131e2a944ca899b138e159c4d442679b7605747c642578c46138c2678539031205ae4bb816784ae059c6fc816b1c1d059e0b38169213d095e6e38f9102e63ed20b2c4e310fa1a442fb85390312188ca1f839b02ca510449f416590fa1a4427185f70c4650fc1cd8aa10312059412b82eb1812025c03d826c84af21f434884e30bee188ca1f839b02ca00540f584e70a722afc953818926de2a84aa386f10aca095c0ec806f063e023ca4587b30e4620dc1338281153607f4a314aa189c621f429c81890d2217dc31191370aca409449f42e98bee0ba489b85650432045448781aa92fb03c404b487d92fa) (q (ReplayFast.packedGroup 6 0x3c7a3d0c83922f613e2078c3e301e1192e872933f208d17fe2e881c9113d12e683b8e8f208e42cc807828312d9124e40a8556840f30447b182071ecd11f644a847d16720d6c579447d912a299a23cd431082a44c2018c885006111de5f884770a4214745de4477978e149c5ee42878f4206ca0e9c287038a074c3ec4465a88247b43f444519f723dcc3128faa83b3076449041c5838a054c0ae8dc4889b11340a8815f1f6511367c7815321390ff61fe844d02be0544756444d82ae0ff61fe8ea502a63b621fec159029a3e3218ec31d123a0564757431d9df605347d9428797c632e20e9ccbb02a635ba0e2ce0d029e3eca0cdc3fd13f605740ac8d8c800b076400241679c3a05546c2413b8036071442a40b5827605fc05a413b9e2206447d94135826a3c5c0c88fba826b05e40bf8f5e812337247db814f1c2100c69fd8bac8027059c0188013012250e409d864b2b0228d2018c091002609b4018801300b20244009847f0062139409a862314960f442638177268e066c164831d04be1e6445d81d307ee143c14381cf107e09d4232909484eb031422887e7241a4c520e9c09100264eec23f847b0062139409a813b23de066c06d84e3008a0f4413a81cf03a6438c7ad900d1d1a41d4227890c806300c40b3431d8972527c3e640318026139409a80dd0c46292c09d81b9002602449dd847f08f6139409a83d114524d1c31182c909721e6420e84030062074e8718f5b21e6435486284290fa500c6018815d1c2904d6048801308f6150409a81d300b2004a0e9c01308f602442a081350026120423f84e50c460c741ec81d30b2e024c97b431d826a004c04893bb268e31a423d848108fe0f44389849304ea0fdca38872d06e2124c0e783f9063a433c7aa90e50fa642fa18ec31d21ee07bc748431d8c4a057c8174275802602449a38c6908f60f4497b8a290f32073c2984135826a059e009847b08f904d62728091002604ec0b3847b0372188c175813484db11ec2a04167802611ec23f841d002611ec04885410122004c23d84e50c4609b409a92c902cd09b6311926d0b2e04d20b3c091268e059c2dc872d12ae13941b88359002611ec2ea93bb02ee11fc1e8813b0c4604d41ec82eb1202295c12e41678c460244272801308fe12040b3847b0269059e1ec943f0b2d04d6249815d0ad101ee55090ca8027004c03d8135089a044c00c816701b6144c04b416784da01ec09a8091089a09d408980190c46259c0b342758a6a004e0488541063a01ec226809104ea50e4009427581b604d49e8401381220f44136807b0c4609d40e983f7063a113491c92a7227e31a40bb923500250c763118275012209b40e98aac84eb02442a0807b089a036409a93e5022509b603d813501221bc4354923d0226170c13a417b946a0c7203dc47700f60244311893f08ee09b403d8091121605ec4a6447784da01ec22684e512ba251c04886f10c4625ec994901f264244bca1c829b0cca106497885ff08ee11e24bdc09102f5259e0e982eb012d257603d844d01221bc44a6912f0cca1f6451a494d889a01ec9948091063b0f4418e447996ea165c23c9292928f09b423e431d839e26e20f5c1eb1eed09b622680d9027e01ec0dc41cf929a55ccab8407b812209b40e7807a84db14d4136401392ba20fc5c7894d018a11443f3920d015225dc00942cd818a034472f426d812201ec226819b07ee4d1c31181af09ca074c325923507a2036409f862309c62ab4166831d008a07ec5c7883f12e225340628947005609b241fc9771d2109b63d9894708a21fac17286e484bb259c4bd407b889a51040d3844d0122066c29a807a83374d1c0d1943918d101ee22680d909ca0244311819b09c644dc5ba8597012e4bdc91985f7154a01ec1a9826c833702449a38a3507a2113427192f72a8e1e6406c8097003607e497b823d002a2ab412e883f12e22534298819a955b15540ac84928f3317ec9bb444d889a144c55680910f312ab6556813f20ba113431184e50122074c29a8960955b11342898aad08f91e663cc94d6955b139404893470c4611340e98535268a4d6c393872d0cb20dc43c581b712c20b34164821906a64eb249fd439146a0a54164933725d23132485c93f24724452444cc071111113622680911215113629a844c95232a44395444d89ca04fc22680910c4606e482e82eb12c315a42aa816f0925113622689610a6a0e5a4b0c091089a1c34514854101222584325943892c302441e88961121214c4ab789cd08523bba4afc5410c97068c51a444d889a14540488aa506a51136226847d81221502226c091089a14d44af872b0e4e0dc42dc864b06a5113623b847d01222a941fc419b9676113c22690751fce3bfc806812503350fe61fc8352954b0dc4a9d8a918e5a19a496d4a57880625345cf8a5716124b545484aa188623a0a54dce85032a439254cc14f029a36524b0ceff02aa3842237c96108de3aa2306c60d2921260e19f83431435259e7aa900b05f241a249ec415286210fa146c3670519074e1ec859f043a074a203c983127a054c77f42e58236049479b41f192ce07c20b3c16705ca053420349fb82a60ff24c1c14d1279242e4858983228d27360aa81571bf5260e0a6890a93033d8479386251ea925f62dc95329097212c4c0497ba07a402c8348f5512f6) (ReplayFast.packedGroup 6 0x300a189c5d911722ffa16ac5d9189e1b9c5e98951129e2f5c351867b0af6195c1a8886510c647ec417881b093652b42b7862729561adc16a82db04020e8406884c90625040608083430bb231ec225c14917950a2e284824d89ca14ea080cb5906862e141d185091a0a139487d828b27760d4c847908b09423cea05fc0bf171202fc582952f16ae149c8d288730fc62e0c1d1824d0a1e2d2205fc101089615f45c3867b11f22c9c5e28bfb0686184429388c917f202fc2ba8bf50bca48d45d2457d989e31d42ec869f068605242be8527234a02fc320887317fa1a043f183a311922fdc1268575246a2e9a2bec69f178e30dc5e1444b8202112c2be8b17170e469433d886f0e8a24d4586457d95fe15f429391a507462324439857b0fc609342878b0e8afb2bfc34f8b1914ea30da225c34308962e1c42186110a4e469405f886f0bca1d1497584ff08d60edc2bf850f175d112e1a18c4f0bb2112c29391a5017e21bc3a28abb09fe141c23583b70afa15fe1d1874121ad15f62878bb088970d0c34f8b51186e2d52080c1011602040457b91a510de1d144088a7282031ac4108954716fa0d0c34f8c4f0bb205246438527234a190443786470c921a0c34087451576141c8d288710fea485443987e30a4e1a7c56b835f0b6621d42da8a9d0746232425584af089615fc2be810095af2bac5748ad719174de44644c8782922d3a63fc5050c991dfe42e877f158d31f65d18c0298f722e45b94c79960a31deaa3952e98eb2c043028c7198e221bc8d78c7395ee343c57d4c719fea469458a4c6f8cf623e2421c1bb15b912760ac8eda82d305a424e433b8676210a636c5fd07c90b8640d867f0bae1604170894894eb0d241a18a7498d74c5c9c9935098cb4b64982859098a3116c28d8c65239d0bcea5582f3093517d62fa8c50820304043a94c678cd21b72632c74929e1318e3a4886725bd317e1f0918904e511862a4875c872b11841ca4c578d1e144493e4c55989a465a629d1d10ce244ca628c39b0d2250ba626c359187d312e28286832ac530fe9d288ae9877426c7a184a12149230e905886c87bb022c1ee88c291db19944764bf98d3e1bec2ef886510c619048fd881b0af22fe4aac4c378bb219ec30293830c82219443191fb103615ec3ad8bf9893e1ada54cca9917f1203620680fc8c8b19144064c35846e5452449c15102ae3ac23f7c8931f2116261e585890fde115a617c6f505b1257676f814d1f25210e1b1895d108530a60cd8707072d309e27f8aba90d31a0c8164711869a1c4212ac51904a91f063e08869157523a6474904e9227244c6de814d1b312fe675181551b712dde7c9814d02a63b7c23d90a0915b19d445641fd818607f241ac5bf0b8e18da2e7c5cf0881176e76981551be115a672388348413176c1048fd7040a406a2aac55502aa15a21f3c6f30b7e171c1f3947892030644785418f831e2fe47cb424f87a6093c4804209841a08224b2c04d07162592456c8ad066d1eb63d691cc92ef25dc5bb9561170d23b632e86730ce223b20ecc41503b225fa2c7c9c7137626f44db922d132916362c7858d00dd0cb69b1832d047603cc0124bf1983e2fc475e4c258b7e171c31d4c1f8c32222a0c7cbf9031d305e73c818d1e9130461e683c921c130360e68107192d1b3601e80391ca105f60be94428d8b1b343628676981325646eb4c078b82172431d4c018322065c78646cb807e00e471e46c38d861b2c099944697f305f40bc8f4897e30f4c21e4bed88b613ca5f3c1ff1ffd154e86090ed0aa63f925f2c121025a3c225f1c1890fd1063e0c78f12926f199c24546b5a0e243c435a90e88d93188449b46bf8d921afc33b428b88be0a2a5e0c0672a790c9619293b4977f17041514bbd8cfa1ae250dc34514290cfe97f833f140d0d9658083651385169e2d38a1b068a2a324c1c983141a0d2c5824bad8be2471a5d4c5bf0b8e18f2147c619051e48ba5d1caed2a822cb25cfccb7029e30da5c9cb0116fb05245b64b75970e2b3c1868a88902b227c40a4b099c2605547804439933610e44d442b7810e2bec56481bb16dd0a1e15b80cd050d2bce77181551bf929665798eaf02aa371248aca59122a2c42579c14d029e368a572c5c30b762e4c31b41d190e21ea4439897903a2444ca9f82f0957f185ca0f4aada9663d62550caff160a2c0c55c8a39248e2bf2534c3d90c7d299e5809541159d295e562830d14fd10fe2e58318851f0a3c21f4a4b8082011c21e4a3585860d5a4fdc89f08810b161b682c885830afc160806e85870b0c162806e92f70dc4a6c47a58f4a21ba4b6c619292e10ea4b5c5ef29b9259e1d685908c9b46c437e885d100a4414326495da23220724abccbd029e30ea4a6c3ad0049251e1cc8c1706a5251633d8a9e927f065471d49219f8609fc1418e52923b2514762490d921a063c0c98e32921b39ec0c68f4a91a30e04ad2896a91830534764489587c645ea442c7e9035d0826104820f12c645c47e2410781ce041a228c4510c4a29a22d7c6730b5d220e0918882907f1baca6548158c324f52212c0c51181041e08e8106855f1484157411b823610922edc20b17d904162e781048b23186491f40058b22001224ec5db09391f4e2f992a08f9b180c9c846db8d12164436d4567830a10b40b342f791a2159a17ac2f705ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1474281858a8ab70cec57c833b160e028404a833b07ca028439e833b012a54942c48b0115f6231c57a442f819651ba1f2caf927de156c2da873d160e116c28e842f0bf614543758b011606540c439887110de25e48d783e50af916d6a928afa8b670d3c387458b81ee38322c4c5f90a2e1e54a4c87e9260a10f22adc5fb2aed12ae1568a46881305746ec43fb95060fec524409581420cec2048731268e2bfc2ad858909a22c5c5908a3d157a0e8c28d86a308b607a44368825105646bc3fc8273095613fc04a4589813e2bea2adc0130e622352204c33b0142134458080a106762bdc2ad83f908122c1c19d8af9067610bc29086070e2a21c44398979014216f4375851508b62c0c1a785f907cb206c47b8a730cfe0b8457e807524fe075c1f2440987c2181c2c48b3916222c94223850304e6202c417840910422cca2c4c6070a4210bc38a88730b1220bc1f0860716162c8c22385031042102458f4589885e1484303871510de46bc22d857d89e62bd22adc1ed15f50cee050833b0e62027c28a84d10a76004c5be444b8bda1cf438443f98a2a0e8639d824c86e71cec043433b81421454347833b07f2505a19dc0a10e7607b419d40bf8d2a1a8457340a1817e028458243639bf60574850416d9c2242840b68efe83cb18648bc94410b9d00ce21e8033034d058e48d826e8143028405f80f1a26a54ba05fc0a1017e1bc430e81e50e6e217c349866506c6058c1b980f115fe152427f8af915722bd457d85e508b61d7453943738e6e474c4af853a82c716441f18e9f107648bc9828be302c50d8e39b931881e3079439b934700c244d4078844a84f719ec88486fd0a0a2cfa0f2c0f104f601841d08373155e1a4c57f8b0116062bd40f2867b0a0e0d8a1d0c27b00c22c0455c8b0315ea28e433d8507246e21948fd950715fd09ee030913501e2112c557869306e6018413d83430742141c96f886523f605245b681e516d503c630e934b0a261fc491f80af260a03c2225c27b0cf60d0c1d085e50a0e1c0442e912d029229242d28ac88743052459f427b82922dba05fc27b014202fc142808684f7028405f827b050a44d41d08af8850b1cfc189828484f7028405f913504f60cec189c0b11d0e292c39f887717e220a41604285949621dc27288d326fe22d4467427b87020ddc1a1844b06260a148ec857d045e184c13d88750bbe2b8a189d1350625112e525873f10ee234c893431386ee0d0c189833b82920ada189ca4b0e7e21dc4698355214a41fc28e8968850b0d0c523827b0bca2cf205fc0bf160e02fc05091352a8902fe05080bf160244d45be40bf814202fc57c91350c0a0a14437874515f61414256928915ea476457e42858c0a0c4a05fd135017e0d0c3bf85d9068609ec37f8a270a0a141ca3a8ba0817f1a7c142814928ea0cec05f442f8d2a1a7c59143a195f631bc58143139fea2bea0f2c6030af652b42b781e5073e216a16ac69507f50a26272925e850b2e4c1a185d904f65482080c0b10462448421e81e5296102feaa2834302922db459f81012331028605f80a118f21cdc8e9835910be1a4c9a385a90c2e0b5457c8343148e2b1c5af828906862d34523828506262cf216ac737268e551c16a8149085d0a26981828885ab2bec1a18b4f14922b2416a8b6a86c7537c41242d583d2230c2d242858dce2b445a385e50741028605f954701420a14a978b04850b186caa3828506c62cb45928b1b0a0a343c3a48867067a224416a8b33167217ac2c5855a86c72bec57c85051cc22bda142c149050a0d7eaa38b72850b0524aa38b4f16b6149c1a18353050a429219dc35f15910a1639f82b68457322c5b540a181422c1463b80a1aa8e02841158285165a2c9458d8b39067a0b52142cafb0a0a0a145898b230a4215fc1a48a76850b141451d928d2ada2c62115c1490456551c63e422b82920d0caa38b4f0c220cec52e8bdd045e0d8c13d822b0cf61a5438b85e50bbe0fec4288ba117b2144c142433b94921a7c293833a850b2a4c4658a9f141201d493f81d718d9028605f95470c461ac422585b314822cb45928b1b0c2a141428d83e11a1e202c3a487e323f6219c19e889115fe15241d1884f10da4b0c2198203050a02843aa85888b67112c57c844b1476551c638444baa8e16cc5b3844b02920d0c5768a630b4a1efc8fd831b17fd16ce1a195470b662d34308814914ba241457045b3990e052452485270c221a7c1a1822f06c6052440e887310de445c2d294c115d61d545e48ad686770cec3c342a995a60aa45c1457f8f8e1d1c975457d94be06ec51843138cf60d0c2838644817f31e405f954715f205245ad40bf817e0c4caa3857d1602176457d8b0312aa2bda2bec735268e10be57f8ab915ee28e463981e90f690c4e05f9547062610bc5be44c9a2be0ed2217c3430bb210bc33d938310ca47ec64388b909374c5c5b5442f8bb20d0c5aa88b916dd0e865aa8a51170208bc1ad842f0b490c4e39a93472a8e2df40098735068608b42858575060e0c4c1d0884f104a1d14613853a874305245b5431386862d445628653148902fe05f8b67017e2d9405f954706262c845898b1d0bb246da189d54706862d3463f8b5a8203141c3d240bf817e04045c842d58a0a343c3a4886725d5040605f8b8b160e0d0c08082d52a8e0c4c2ec88b918d6) (ReplayFast.packedGroup 6 0x2a3404a822b006a2e4430286f5011218e411b836d23220b3ca3a8621187e09c419783570aee0f6c5b88f6916910226115803515a62e442f6869f2a02116c28e886f011209e68d784f323b22d22044ca530dd2472435b887080af07a41b4860b0a920b4c34f858b108a4cec3d784a9060900d601a84610456025402b808904f20afc37d4279812a08ac044827b06be08ac04a808904f609e4540427b8a0a0aa49468b8684f3025411580890a0a4ac4431881b0f522194417868311f20c5c37d8b61158e2d8c4818907016246442ec860505a64e34473830d1cda0aac31582ef0b0e161409380c51661022613d808882032a0c564830d16dd022631380891512040405fc69f017d04063228a83189a536a044c5b50d661a7c34186271022536c42e8359220a30fcaaa85931491015e043803584560a140448461020212b411580950dea09e431c823706da02c48c882cf0c42015c1099107249e0d5c2bb82bb09d221dc21e9255006a1b8213cc22b0552126c1788a6c8203022411586d1012a09e408080950456194c53542798b6a204442e91050d0618142ec80950c4e08ac2be8359187e09e42c9d191059e084c883924f0b260d5a13cc09506b230fc2e7410186da30fc5414089812a08ac14280890a0a1b9c0808ab317de304c34192b108b61a9a080c5fd16cd02260448b8b04f20db48c882cf28ea30fc10991070b662ffc5f0924f10ca1a8c301835723f6040213cca8f14aa2e2c408885d220a44d413c4461845602542308741057e1c3c13d86fb8a0a126c545928d1501126e2828683256223e424d427b8c4e0afc32285b50df61c5c1ac8c3f04f51bee28786fb14922dac5b7854b0c1e2fe45b447178e2e182c2be85e70bca2cfc6298a0e8e2f44d45b542bf86da508c8c882cf06ae0afc883924e8e1f118404346fb8c323a7c63291bb0fd1118604a8461045646441678213220e50822c9c69d0c0a51d42d9886523f604045b544618e7e08ac23085930da31acc256c4ad16c11ace89a8b6c8d4f218c57894a088c311845b38ac705e30bc4437874510222a02230c22b012a118434f82a90c4e194c5648a6b187e1a0c1ac94da85530aa447c86830d02476454246538c4e194c513885d220a4c4c6268a488ca70da481686458d0644d45414461aa8e2b542308b728bfb2b54230c50508b617643538b8508c22a3a2e7c5fd2392292213dc5cf04f617f6aaa8a3284f729245b7872904f512b628295630d062a2224dc85d220a2b1c178d1c9148d0aa62828605095a558c3418a7c84f355545b9422b845602548ee8279045602541b887ab004e0aa48e98b7116ca2e34375845b037b2a345298b8917062b4c33f857b03790aa613c822b012a1eac5b88b650e6e009c5c68b8908b61bac5468b830a9215ec3598ad284f3025411591dd012a08ac1b88a91012a08ac154802705e254342828b63169a19eca898865105e17645238b5f0f7209e441f42f18e6e141422d82f10936343c3a4886725622a2224dc737004e2e1c3738bcf152a152495888630d0e2b72178c5050bb20bc433d827d0bb219ec37c886523f629145a8950715890bc62ec845b0a0a009c178827d07cb1a0c54542f18bb2009c54b8bd10a921a8c3ae8ade85531eac5ad83710f56009c5a782f11176474c19c82a885e31eac01387370c4e0aa65b685d9055221941a8881112890aa68fd849b16dd08ae3228b91012a0aa41f2822b06da08dc8bb8758845719145b2864504560254154836d046e1b443ac85030d3e116c3758b5716920bc434f845b234a21c4a1082d1151a17f437589491252194c5bd46d1845619147308b568d6f1f445bd42a98c8a0aa45c846578d164b1a154c64516ca19141548b5685e34694439887112f205640af8b890f522a345a48b8d15a60b8416982f085530aa452945df94a60da4569458b8c260da416992b52a150d7e1a48a80845717b41af80952a8e2d6c2ef858b2a8e189c11591a48bbf189c2ef4649857a186c42945f5a5f24bac96f8a208b6b551c5ad43e5812a16d41f2864517222a341ab86eb16ca2d5c22d91a50d3e0f84308886f1ed22d249b18ad30bea22345bd43e5812a16d4322864917222d945ab83e10c220f92324c6490b69194e34584e50a2601d41cd889a8c931bac5c88b6516ae24a4546845b234a1a7c1f0861110e221bc9398f690f5213fc5a485fd02b22b4c169888d16f60bc43488075073648d45c681d70da2207a322c0950b6a1414322834914fe2a3c54091b111f1191604a85b50a0a19145ac8a8f18a22d9a322cc7f14fe312c5a645b58b6a17b4313c339069223144588a828b6b16d42f6d54716e116d62f6850f0c4e2dcc28785b5045721bc3a286fb16d208ac5ad4641a5d64ac454f46278bda143c5a745edaa8e2dcc2efc58b2a8e2d6c8d285cf90de1d148f88b3e8b6b46945ad45b38b6647c45d245b3957620442838a928b17551c5a7457d8d3e49ea1f2c15f24e50bc633f82ef05e20c340e5807515dd028633d80a0867715ec3c140a1956e1a0c60c40958142025419d83e50f321344398861d0e4e19643c5872d06b24d1c030809f26ee505c2ea833915fe2c0c5808afb1572283457a8a3918921bac1ef822910650f9619d8b0706760f9457c455b8a3a411a1f2c55b0142025419d83e50b662bd4506808b2a4a14548c18afb0b72)) (q (ReplayFast.packedGroup 6 0x17f64d18f888bdb3a540aa8daa8bab30ac654455b91ca3a8a279c14f1be5133e0a88ea283fb39bc79c81fd1ff912b60f384ac898b08740ed43fb82a2055c754433f8066355439880330ab61ab49cb8353223e133c30e944d09e65344378845d23ce1cd4262810d278206941fe83970a66385c27f816107261104743947907f60cfc44f82eb26de2a8c44987ee899f1cc4019855b0d5a4e5c2678735062e0d4c27991e72782164c08081490ba90cfe19f8ab487f72ac41fd8b868bbf1174a9594cc8bab2c0c1868ab88b9f4f0423d84be8ab71cc42ad41bd837a2e322dac03f0072398a2d9cb47061a2b0a2d8c3c91661162601e80391c91161e26b91d48ab7156c9e0873509e6161c1b8835307fa14cc2c445a594ae2d522c9cec7029a3de22c4c37106a60ff401994d108ba14242c494cc8b17053470d458986a60ff427f914b09221a4416781491541161e27980330d5a1cbc0d585c901a60e5c0cd83530a660cdc2c2cfb10cc219d4a9544d38792134a2bec1a10aa113ce01984f3289a06842ad44f380661ab48f393c10a6e14e4279455b8066154635691e68a2f1cd418b44f388ba23bc24644e9a09a056476344ad846a17ec4ac896f0ba5117e22f848e88333b6c0aa8df68647036c19184188937055476c44999da205546f74493826e4932231c065104d113609b942c880f273476f422b82aa3be20e8c68503a100ce019809504561cc41b8872d0b724dda167c2cf14910fee9528a7914560fec537433f970e29c4516833f14f50fee2d291f925d50fa60e585750f4d0dce04a822b06e21cc4a1c433f86861f042d24309a5fe0cfc5394301aaf62db215dc3fb15f5097e30c82352376259412f936a85534bdc15f840684e3133c539834315190936823900f20ee3a3c0fe8f5e817f10ac13a403384561344115827107d249b401980950b5a0c0415d82790d1e4edc8c185d5049a0c241b9926d055202fc2818b4514fa2d1c5a0936d158502fe05f926d0dd2118c2498a8916c2548c2268ace892723848d0845b0fb623645b1437396a62d344638b3a86132d3c5418b6d16de54e41b98b690612184433f849288c71ba453e8b3d16822b0c34f844d88b6202413942a98552282a1f4c51504550dce5a78447167d0da613d8a428677282c1b48a0485772d645b38a1d16e6146c22d93b7169623842688b8a84e30254115803304e2551c39d873d067614dca5c8301010e09e42de92f705760dca19dc3012972551c39e82c90e76021c13c833b05760d7e81581511ee50cee28b844c84e308ac04a8033067609c41af42c59d9e37b40b7907084e306d40f687070e0a1c0c39e830104e20fa4a27801901fa044c44282c504f23b0c0ac904087d309e41b9c909095237840ae904084e306d439d873d06021bd413892f7289e00641f480fd017e044c20d888507160d641b6804d284a18048cb887312f20c5c13c840d16ea49041b9440d9d9e056483842718a721cec39e8301036a06dc37a827912124f0407e88ed00321034231916d016e122c34981af07160d6438c831710e625e42308b750c0a09c487f837288c337b40ae9070857f026435e809a84f30afc290851d169909c6138827886e72624945897485770aec13c435f86760254115803303da1c1c39d873d06020c5c1af93c108c20dcc24c849a89530b242cc880c89374f040d4449996ea0db416284990936054c0a78dde89373dc40ae8db68933262418281c488c34f04180832f06e71fa40d342bb8c260aea197d47d02a60cba1afc22b18521fa40d5822b0e761c1c18b83450e7a2dd404a836d058a518c4c4830506390d161a28153029a3b321a2cf7f02b23a8a19dc37304550cbe0ae8db88627305480a430594ae148408042bfaa3e2d3a15dc2bb04e355ec156827085772d8415f8b6c806708ac0198094850b37948138f7880af42b40ae8dfe8067134415d921f0b12549402b80330509092e1258a48850b0b2413c824b050a0bc2019d2f70fd200cc2a142f18dd62e145478b4b143a2e2c2a483450425092e5418b7316da284c5648b6b167e0d141b4824a8577549439e873b060a162402b808711be09e417882bb0a0609c45618b43168a09ec3cb8b46860b1cec39e9525069a0c0c27f851714960bc4206836d230a4ecc44f42f1810e1ba446f8279059e0bc422d8ff50fda49cc4388ac314fa2d1c2d8868685e32d8c5408ac716c20cec5af42cf82022a0c5b68ac916de15445b542858c260b3c3098271050a0ab42ad8b3c85770aec04342cf96c20afe3f68b4485770b2405f86e9062e04045418b6d14262d6c5648b6f2aaa1e0c169867f068a55ec438886f2a721f4c678901909322112154c6a10dd6281c5088a0f142a0b4c28e845b0a8e1a143c084f2850b182413882ad29d509ee5a58369158509e652a8a4f148e29244638a4284e3287450887ed141d08ae01a822b012a4e5c33483712985084e04583df0f1d022630c87e91d3e03da02bc36d016246441678213241206aa01ac0350456025402b808904e20c5c5b28a8d171a2b4c186913516e2147483b42718e82551c15f83170dd22d945468b8d15a62dc4529830d08b614748e48d130d0e21c2044c0351721015e01a822b172202245b28a8d17120c4c5c18ad30dd2294c2ef913516e2116c28e80570f7a1a14437827916f5022601a8b65006a) (ReplayFast.packedGroup 6 0x296439f83171d7a00562708a988003144c0028033002a510407b870706ae099412c83530a6e069c0d5810d064e0db400084c307e20fcc61280252a120722000c0f70e0e0d4c019833f000a144c1cc94410a6e06ac1b68327034e4f04086853306ae0994134801502c20004316942500ae00b4a8485fe805b058422e834707ea0e1c25d40018a2603dc383803306a6001419f873f062e14dc2999441034e4f0421281ab06da212c1ab826504d20ce427f84971d7a1e9c104800122961f841c78eb7005a162459881f2805b040404384e10b4a1b343268b310aa62dea000c03301ee1c1c002833f0a261cfc18b835704ca09a43d3820928823af429b8533034e4f04212823d0c46125c0bb8001007e00e436585b5050e3962000c317084a212c0eb84eb03ca07cc2d88001005907ce7be814d1d9500b62d88247005a3f420f2d0191cd6417c7ea802d1a35075e18b842509c2169460e8109005605348b48b3081ef144ca208015067e00cc29b81a70356043407b88b104260c6438583770ba2171c2d1933481ef14dc01985132882069c9e080050e7e243c08681ab0a661cf400a84ff067e07cc3168631046210f407b81e505e20f4c032881503ae1672118c45d068e12ec1e9914b0462124404b869100ca16721a3c6590cc61244a639425291645749c5837683e70c5c21283fb1096188c75e8c070b0a0cd413883770b26081c13b861b0546040404384e10b4a0f2431d8dd7277240ac32685eb041207cc493879e859f055c26742bb8ab63de215cc45d0b9d0ab654c84e114b104ee09d8c0710aa4584a574253863210fc1f3423182c2124432d9424814b0494052422587a6213209dd27513c604ea109d38926ad029608f8e94800b00cc4b9800480bb17f46da405784b209a42e94005867e00cc00286390d7a4f0402b845d0a721e2432f86850979015e1cc80330c721af422e81372782001419f8539036e1e2432f84bd091623b43a083cf12fe452c38280570346017418183770f22461411882b9259a465423c405d8c72015c0d18359067e1af49e080330f121d043828539097a479c002845d0cbe122c8a581b7026e25fc1cf83170d260ce407e801f02ee0d3c1ea84a9232252640fc808711be465c439879323f609ec2ba82250396084c18b82cf014a01749d04213862e084c129427ba6162e045668b7f150e1e0c5264213862e089436881cb00ba3ccc23083a520d501765ba86b700ba2864a8b8a1680af0cfc35e93c1006618e43c487410e0a14e425e800508ba197c245914b073223b40d780b10532015c12882c880af18e435e8005073214e4476833f278200cc3c487410e0a12f48f3845d0cbe122c8a581af053204dc07e801f016207e40db897f073e0c5c349833904260c0c1a38259044a52642ba805704f6021c15d930b0a062d0a13dc47d07022e8c281891480af234402b42138d7a4f0401986390a7212f4002845d0cbe122c8a581af016206dc09b897f0f120cfc1ea808729320ab413d874f0426015e02b90a91e8e42ac19dc3c90749084e18b82cf0676084c7e98dea855b0ab420480a5859e140c05242ad859e140c1b4427b867e1af49e080330c721e2429c84bd000a117432f848b229606bc0588087092e05dc13d90a91e8e42ac3688c0a84f70c5c13d810104271ba4109833a84f73ccc839906b176a0f2c831421396ea1adc13d82ad19f6084a079c46905be03ca38bca4b129a10f2387c4bd008e2292232c41d28e2119470b465f8cb2197c25f449b893637d237dd04d02ae3b3235ec033000a15ac35e46d198220f2c87546bd80660cfc92987408d6f28bc5128a508d6751740ae81591b291a9e34a954c89c3138408046858e82122c25990210829194e51b8505146519169e087888c730014279c033078f135c29e407b878e01ea270c5a50a42021a1e3c429085a39fa1c7c4f309c243741e390ba85d711741c791e6849f0bac1274609829a053c6cf45fd829a053c6c843fb87f617f22aed2110dca133401e80391c9d13ce1e4863889d723047bd4425910624b432242f1954e21f214bc8a311521574012424b92322cc401e8f18840f53947c541f3805600b475a41b382562f92055c4f31f15004600881b30efa484426683c909bd00466dd8c471ef23e447d38029002101ae011801f076201ac07e4005867e0014329408f81b60a5ca3c40058e76144c01984db0d5611742e781610d1602ac29b94410d4e144c055803305f61aac22e85cf28260e7c3c4810b021a1a2c26d86b1067e14dca20849702ee001404c809b28e6169c34281ab0bfa006c03280bd08c6048c0f9835903b613ac2c986090aea0844047842504960bc49858b8316fe2a1c4348acc811f3e2c10383c90ea500161c18415002a00149b7897f011e0092342c68b0132026c03e846323b60f5c27540ab867e02ac329c5150e8102ae29b851300661aac39d84dd23ce117417d868b021a042c9e0941302c210543428005062a25fc27583d70156194c353c94703551a161ab8653a7820e5a322cf7d024a04a4755463987860f2c86144e1878a0f3485e44df878a42020fec1fd209101be27084df00dd18ae7c2814d1da5189e13782910391048e0918ea5024e3e2a309c3c90786420a304c03d0072392a212c12903661dec3be920d2422134c84c84251ce1048e09581231dad))) (q (q (ReplayFast.packedGroup 6 0x94c00081a129b209c469690a520a241fc08281a589c2476c0d2417183ca08c412f823882db05b4123817302e2369a11cc033046608e426b85a7046a02aa119c033036e135c12c41658466057c0b2425f806607941188535000205dc05582350b4e089212cc0ab049708d487c42479bf605bc76f423980020d8a118c033000208c4a9342339dbe0564850423184e20794019800102ee089629a84971e86426c4999094843303f4289801928b108565c68a8d061a2b4a109c6690e1d02ae25e8047015507de000952683e70a7c46841e58066000406141d78fd25104324922f18d10146073842d262a1d7c3b1876f0f8601443ce852f20de3b4423d9074835b09c497d85a680df01bc0d5c4b111321b820c0d4f31a3211120b2ceff02ae428207bc6091581033625e82eb0a264dfc0ec40c389ae150a058c4db1f81012607e84d9003212f41d580b6800b41fc853847c80030014000873f062d000600080b1006601248b78005067e030c066804302164f040cf81a112121acc39f873d09c210f41d583ad035a28d41618331034a169c2ed40cd818600040588539006601240028635036a197c25e80dd24f203dc4bf94d50432085420a40c3800202c4019804922de0014319833f019a030c0d0873f0e7a0b8c0b280890b4e13a42708d271a520c920b2c2bd25f609c427481a5020241ec277907c818700cc0028001009202c406180cd8a720374319862f2782479c32f86630cca033493c947908222f8a058c033078e012629b8048815f30d4055d375016101260248005000218cc317833f006602ac1cb8a591852059454c839906ae0d4c2bb82bd0e7e14cc0578043021a04ec0d594c30b5e3c8a09dc25104b60c9c14886270bfe23d427040af834e12f44928f2281570004002833f006602ac021810b015e06ac0c087e928820b0c1d58590815f012400280010c6618bc39f873d02761bd405782e3121d04ee00280010c660cfc019837706a609c415e890f0b26084c044832509c234a2057c0db027502ae89281a903ae069a024c033067e001400093c1224a06a40d381d701ae010423d84bd0c6618d43178623092e05dc3a883770e7a479c3328f2305320a4421380af075a0ca411c8235186a00942d3902303f6038405581b3090a0e3c47d824b1232012479e8e571e15075e0c087e92882097c1bb41a58702021a0c0c4b518d104ee19194788003001439e800081ef1174245914b097900fe208948a80030004019916f007d037e61e82f51e65030e29c80978cbe4a6a01fc001006600fc061818101be0d5c0198001018614e432f8005007e1bd411a81b5036e4a6c32f84bd01fa117424588ed01ee00648a5883b012d037e01f80010066037c29c813b03034f040d08587298504ee01984bd0cbe011c05886690cce530c19a81a30b921744220914b0915037e019818107fa4f048f381a70cd2495c3f440b1897e197c33a88a6807f0004002803304e20d4c05880c3007e1cfc29c81b5036e037c07bd3c108ba12f432f80470916452c30c94d5082a17ac2c6863a81bf0c5c359841900d713bc080403f800202c41a980c304e2001419f80d90e7e0c5c06f806b2782067c274803f0202021c281850507022d245c6907d1d3e0c12035c00101620d4c061827100660cfc06c80df274a001439f8317036a14e444284bd035e17c41cf944100f201ac634813b08ca259c4b5897f0aea08741198025001603dc7f882fd209209fc32940f78202021c282838126162e0a06fc0050a720cfc01981a103460ddc30d80cd8cbe12f406c91e708ba122c331866522f23a7c8a540c3800213ca058c35304e2000481480b1000200cc24b833f2052030c83d8005213a1cfc18b88d1252e138482640c382ee06840d183771e7e39cc13b80e7018650343af876f00a214e484b40b186a609c40028623067e00cc24b818107fa3e349e080cd1e7e041c3b987a3034e06a43f48377047a09dc14e8be7056501ae30d939f0b1a375a01fd20321f24802008c28528ee0aea000c0110a22000200ac84d09790006008803306320fcc1f8911f000200143118177002a010c08693c1004a1cfc29b853308de0c5c1cb8a5903e22a64212835706a6169411e9445085a0694143886a802b0c6429984bd044a3092008c537000a004400a8a4b0c62000401980df007e042c9e08c29072e0d5c1a982350b5e09bca61891b034a3fca01fc001000a004406380150e7a069c19f81a9263a1bd405780b1000a292c318862d0066125c0bb873f0a66479c22e8317097a197ca84866507a60eb421b829922ba0ca419682390b4e1214a1784c5004a02ac2ce88fb01c206cc0fd824b0c26137a00ac011000214dc00286310c5a0cfc019803f14b21cfc18b8014807f4f0423d81a7035212f41e9955f23ae198c8e083b10ba60074010829b089202da008c537002100b69e0847b2762497425e40118002144c0028033005a01ac01f873f0a661864058896d062e18ec6eb81f707560eb42f58357073a0e5c9e091e7035219a4008406b8e7a001201fc02d0002001419f873f062e0ab40028c070e7e0c5c299800100664f048f38485090e06a425e866905ee01ac00883570be209bc607806d00d20f041d84011818e0014603833f0066125c0bb8c09066a169c1bb80ab053a06cc008402d8002001419f81a72782) (ReplayFast.packedGroup 6 0x75e6628cf283930b5c45b41a18db200d409e85c30b7606848ab41a389ca068a0dec92f055e31720d1c66b034606f429b88ec837b19ac47681a3034a1cd439d854d0a2651044a981b10c8a0eda0dbcd0b009a00bc060855d16621d7c6b28d57260231620d8c00d0ce61974338866509fa12ec01a9411124607344f589d713ca46d44e541219966048464041ab807a00ec64141a58ce201341c586e2834719942e186710cba48f436c86dd0446150c06c813d0346226425d803522ad068e3b081e70135056e61585d502b6308a0d0d05d0c7a562a0bac001037105c631088be82df036c1919178823f25dca79411d823a329c08f8c80823b04740948c8482cb185c0574163828a050c57d415f913a123a0a8c22b1c1104ee31686312849046e62089c2821b0c5c0828a988217055474e4105932a2714186899a81f73c340a78dac81e703cc34d86a1140103ce4d28695134d03861de83a72506115206ec149137902369db808c819b25740ab81511d6502c62c58e38815f18fc9aa863c815739bc0c68f38814b05640ae8d96811b1a3c936927680df4b641f19305051d00ce659814f18650016a038cbc800300cc000800500de1e24046805e8127504c1eb82fa811b042c9e14073890230ba037c317000900de89d803680a31a9c0434049859e164a022c2e5130d0016002800100661454a93402d8d56137496940158b6629f2002c001006600540028043005a137425886e104420f4c466893a805b00cc000802d12f600149e0810d002a07940cf81a1187e530ca22817105c60cac028402d806600140858043002a000401680dd008a13749a7806e808b00040198005005a0684a6c801501ba09c41a993c11a5a4144852840702ca41fc0828253034900b6000800527820d4c138895c800b00cc02480cd0002001401980b100920054016835704b60d4c0c081e5036a0b8c06e8535006612f4023825b04c20944000897b073203cc24c8b0900e6138414c83ab075a23cc0d78045004a0c9c0e4407384c230fc09d8318805b01240f28005002a00cc039802d0a6a02ac11a91de80e7012400a81e5000a09c40da80330002125c0bb90511e863b7c052879d0eda1dd43b2880300e605b4812879b023501ce06e84970a6a12f484d909509a625048534049802a079400280010066125c0bb864523ce04dc32c86690d261ab407e84d712e60384024833906a60d5c41b94372a4e50841ac859709fe12141c780af037a3d7c60590ee809300cc0008177009209c41129526809312a411a94b9066a4ba416f80fc800b00cc26b8004805b0004119816c802f1bec0af84e8800b005c0028092802f001400a81e50066000429a84bd008e005c1d588cd044203ec996841505d5005e019952d000b00540f280dd036a06c401980010162201c311849702ee03d48f380fd0cd21a4c26b9547002e038425e839f2a4e13fc2428219000a0ce41a98357146a20dca10823d04c20ee41e983ab00920d6431b8601005a058c039891920c241647338de9080210b404640739e5e3cac6d48e27085a01ca0b1d0fd20da236c79a40af9e6e2464837402d810e040427085a507c243f438e912b10e621bc32387e30e8a1ddc219843502ea01dc97084050e022e32002c1e5036a03f400b803309ae005406e8001000a02bc055806d0442170466a802c800b079401984d7097a06d407e80e1002e551c00080b1100e00540bb827102c60eac46682c104420ddc0024163892e00b41dc816309c2412c1d28f2882c7426448c8f40802b000401981e5036a06dc00a86ab09ba02c40d584b10dc21b740cf81a10db61654251866129b20a7ca61835304e2234483f4125a0ea3b440b78dee802b00cc00a81f6819b135c049c0970065005609281e502e20d4c1ab8235006600044bd8015021a4f040cf81a1187e5114028cb09093213844798716802b04940f2853502e20d4c1ab8235006600044bd8321036e06d425e804702c601445848499010e0054270919111e60eb414b944506b2033200ac4bd002a14341e9855480a300cc000817106a625ec0f281b5036e0d5c11a81250a6a12f40b1865f09fe0ce424b817723ce20dc07e8973090a1a4c1ac81a306da007c0fc8051049a0eac0498597071e06f479b8c0b20dd06f680280870202237c8cb886f0e8a13c411881bc82c717c40b1863e824b07940da821902e20d5c132853500660d4c00081b702ee075c0cf81a12986084c244812520ee4074768906f20d239b47ec802b17660f241668077085a250c05341259f6219d4330894b092e144c24881d9049e0a7c11c802b024a091c49086b6848f122472f903d207e03142d842399dce1ada109c1e50a6a00cc0b8835303ae0684a618fb106ae51140db8253033e06d410c826904ca00044bd84970c7e44f42b481f91132452c0fd8eb704261624768906f20d22ecc16685b08427138425c41d783ca14d40b88353006600040eb8239035e530ca228079042508e61a9835712f606d410c853506b20db404380cd897a0e7c066857504f508c655d92eb170d075e01981e5036e14d425e825302e20d5c1348353000225ec24b8177283e075c89e861b0fc2014612e824d059a138479b80511cd905c60008171278205940f28171034206b49e08001080e07940b881a1036e08c41258332846300cc0f281b702e2)) (q (ReplayFast.packedGroup 6 0xf2426a880106fa0a74424805d018e00f48f54129a882518421e40798dc6142403c86e30d1623ac43d40798c0a1a2c475807902c204a40bec52517bd01e634588eb09fe01e208fc5250a562d6a03cc0790e260de40be87ff023d05f6389831f1256048203cc605115a22ac1ac833915762174882807882432aec090885d220a461c71b86a1133d05864fa89eb0fda274a0adc6032a09053e4f491a513bd05062a18735171504be1f694ba8257222449193eb0c1a30c4228412980e22962090cabb10ba4414a008819158d023e002808e823f221c489411d8956284208bc17f120104563a08542822752fc0a78df6820f4bac4e8404d809a063a07dc18f180205e40c580fa81c31a5434f89e881a7034c0cb80d302fa064c72040d381a605fc49f40d382fa3e5a047d47304c6023a024c04900e20412060c66118cd020e4e38349132901c6a208071124501e634e919680e30454a53811680db43ec264404f8a2643fa022c307008901360bf8c00809717c42d7403f80fa00fa016c73b005900ce37a88b280631a8c3fb400f877e1ec2006c68b122d00160068005009a0e2c4ad400d801e003402685c30b7600cc29c804b0c6e079c018400f8066003429c800e809706842a58597001a14e41ec8ae4801b0034002865d089606842a589770342152c2cb8005278900c60d0803129e50036019854d00e200340278005009a0e2c4ad81a10b86172c2a5804b197a32c465783ff087632e42148b99172e15e45ce40318342152c0188bab056a2eba025c153009d00360278005009a0e2c4ad8033034200bc2e185cb0ce2152c2dd95ab0b2e0f6431e81c90c461cdca139323001a07ec10b84fb00da32c465c8ca307860ffc025803d0fd61f14372811d126210ec657837f08521da428e8b9480db00cc2a68071034200cc1ec9323042e07ec2e1854b0b2e16ecad5863d0e6e0034a1386230392013c026802f0b96078421d8aa909ae01b41ff804b0fd61f2c372838d02520dfc684406d8b9619c400284fb04f2356a027c0050066153465a80c1009e1504036807189ae4e52036c0051ada172c6b8804d1ab20f0c2e185bb1a9a10ec1bf842900da188c39b863b08aa038400687eb0fce15b43e2920d19d21da4acf82930a5609dc0548c5a80db00146ac84291ae201b40d084d700261d02036c04d06fe06842a58b8701c215e45e6404f809a00146ac83c30182068401785c30a9616ecad5859707b218f467e86230e6e509c991800d1a2207ec10b8d6d025233a401e85e30a5a1712025c3ff08ad00ce335800511d9003e6b98005800a11ec00780050a6614d4abc400f800a11ec00285330b76170c0d0854b0a9e003c90c95ab0c6e0604002800f03421682007c0050a66170c2dd93530342152c08f40058a2a0014019804b02c2003c2e585cd0106067c95d404b800a14dc0198161009617343398335009e48a4025c1370ce2199425f85c30e4e080401a905c806700cc00286710cca12fc2e185370e4e058401a805880674f040b04005800a00cc0ad400582c24f042a18161006606842e6854b0b76153c025806d000a4d040388beb03ca144c107407183424f1a002c0330a8617343388665097e19cc19a80950ce61974338866509fa06842e1854b0b7601c431d8977000901c63388665097e06842e185cb0a9615342cb94610e6e10ec0e6800d265206ca036c6710cca12fc339865d09fa173419a854d0fd205044a981a7076e07344f28149135d013e4c18d2c806705849e0854302c201b40d181a10a9601c49a093c7061606ac0f289570242012c026802f009e200c01981bd16621ff4ac740718346170c2dd81d700e218ec4ab81a10a9625da038c6710cca12fc090804b009a00bc2a693cd28c206949ef81cd0e862cc43b58cb3020e3242036c54302c201b4289842080db06840fb812b03b20694036800f0a2601e44a9800f00e203a409781c903460684026802f0cca170c2dd854f257606c431d874102262abc24b81f901a506c60d0854b0b2e557c39b81b081a7342c0db8b31196501b60ec81a103ee06940e4820f0ce2199425f820300da034c01a932880db0fdc3388665097e04840d281c90346013401785c30ce619ac32e8427247e0e2403693d303561d0ca37876b1962323c6ab9311020d080e3388665097e1534101420f8ce2199425f812103460134017854d2882254c0d38923076e4f7c0e68b3113ae24bc62c4203834e248c4a983b7039a26ea100c1d70342170c2a585bb0c7a165c5db93d7170d07de98486d683cf0ffc6af41e583ca083c1018cd883cb345c1008cea83c301341dd83c31a9107662a5854f03c1075e2e685bb27da306a0e4c0c11962034465241a583ae33141028cc682432aac090412b82561b5465941a3809a0f0c1e28d568343139433588ed034614dc0d285150341069632e86650dba1b643388c2d039212ea0d0c1a30cba199429b86dd0b8648f40d041a3834a19140d1412b825a04ac65341bd9972053c61c41b38a9a254c1db81bd1699068e2a187350e7e1cec026838b0346172c2dd841f034a19942e6854d0cba056c0d986df02724fb441b835704de087c9f58953076e06c20d9c04d034600cc1e286730cba19c433284fd034a150c39a873b006a504400685cb0d62170c2a686d328c206cc21d84d50ff61dac13c8c0d1971) (q (ReplayFast.packedGroup 6 0x27944d089ef13e206844f94019801e12142848019009613fc0008083138e150c3a086230716022443288630fba206c045849701e60c5c08284251392271433d86b90d760f3426688010fae26dc4de8c7f0bca203c92c92e48117272404589bb251a26f2045c9d1133227cc2f089e881134b7c0834067811617a200cc001001e12142a1873f0d62012c00c831f13920d4c1fd8027040e048c48887fb241a03141bc862b2aa60d944db844701510066002800f090611cc24285090a861cfc02584ff0dea006404189c900ce0bec3558789073e105475c876726860b4416e8133248615d4049889f0d92026404489c681332b3c4fc94831325022655d886523f61d6c4e04019800a003c24186f5090a14242a1873f00960e2c27f8019011202643c4876706ae018c47840998032019e4958066811327fc4ea8a03131a27dc5118abb0116468c972406780ce27f44f880c9159d019e09081388047007401183f110ad012e0bb800f090a012c02e944106f2034a02ec353072d012e002800f090611cc2428509019e1bd403385f1046a012c02e861b057a4e2c6eb8385007e4abc137405d846a150c0bb805d06fa0cdc8a58fb080bb142439f817700ba047c2af404b800a08d42f886f50a861cfc0bb861900962eb433b94c307d60df415e8dd7255e1abc1378141288212dc7f94067800a1bd4044861b0502026404d94c7003a019c0944141800a248c25e84150bd60a62044c17701120df406992870eb102260448280822305dc0888b730a3e2d9a094c5eb0739033e0948509019d03860be80e0827707a4790412b87da5292094c50909fe05145648b6d16e61b3c3418a828063195401840b1800a185c378816f22f2019c0328164804f0e5ca2080b0801f003c01380dd8e6e150a050c163006703744d4400f800214240198083001e00cc06783430142051457d40a18672060494740338a1200cc00781410142401427f89c7136e27144de85e525be0f7c33d88651382152430591c30b6e0d64113843903020cda050c9c90067142401984ff019e02840a28b3e81434b7c42e9105028a2dacaab91be80670504043401993160d2c4e3400f8a1202840d580270282142400780a109fe006419c803302520c7a019c5f1046a00ca094c33d032605f200cc1410a12028427f80191255044e4d889f32a82268200cc11f003203865f9851f1809028600780270a8614240a084ff025201740508339063e01c40d840a18276028202ec05d0672020c0d6837d00e21f2202ec50909fe0174050c12b02c203840a7867b0afe069c4ec405d80e21bd428484ff14b2044ca08818f064e028402e4129804e003c2a18509028204a413881a4836329643e4941106f6063a0d2c58f09fe04ee0388353022504a600286190be213fc37a804b046a457419b833507d60ce402e80a114b2510421081291d790286002835909fe121c23a86770d261c6443791af014203844e989eb17da27d2070c86f0e8a1d2c32040a186b21c6443787450142033e0a28b7081430514320405d97220066050805d0df9003e01385430a12050427f801906aa260c00780cf0abe11dc90382af0cf6069c58a814313b1033e4c1835501120e5ca0881171255003e0029099212252fc84381131a52033c017814d0132026ca3980891db6007409d806706be504485183af1e820834007908e803314240a084ff0032169c08880e0834727ac28e89f48223047c49540e183462fcc602851f140500660a085430366169c28484ff034a038443787450bea06c4a208099013600640318111124605864f0861102c103860d894410132026c00c823b00c61d6408883591246038438c41b189fe06c20d9c0270a8613fc04485a703630d5c08941ab84f2157a0d3d563028a275a0d2cb91034701742fa419386862be457d928d160504ae501812b13ed0506013873f0a850456aa4849f02b5009e0008026807b19eca8988631036219441785d92a921ee43e69487295600f40ff844f0281009e013850916da009c0a289c2804f009c284811516e204540a289c6822b064c08a850916de13fc33d951310ca47ec28481a308ba53341cf815b16d5068e5ad8ac909fe2dac0d0c67b2a26218c40d86e70c0615ec17987b8832713fc0c985430e82051433d951310ca47ec0a489a923ba266c4c795071381056e34b815a832705144e241818cc219a415c88ea828304b42d84139940618140b0412b9402275491889ec804f009c000868b025623ac284814117122db40c08ace825704ac09c850903172b3c5c58b6d030205144fe41818192147429289e68193270c8cd8b44804f009c09c8001019104e634586f10d5201e428540c9804e0324095c6ab2576479a064c50909fe0324063c92b018e18144dd89bd01ef1fb44db40c793da27dc50189d52556031a064c0f7023e2dcc28f80c917e503de07b814516e21814aab871b10de1d149588a8281ef2e44064c05d018f17649388a8e80f3001409c924c80bb217440289c916ce2dcc8f08b4a804f1a2c475805d006a009c04a405d800a1b8c03c85430e6a2724336868b11d601749b386c3000a222449187d908de03ec312812b043e07c202ec6d30e6a1b8c336868b11d6017443d800512461f641bc80fa80bb1b8c33a866d0d1623ac456887b000a109435889230fb2032407b846f1532) (ReplayFast.packedGroup 6 0xd6c0f486ad0faa03fc8f34099838e07240de82db06e6513488f8359013254820e4d4d106e5071e0de8373223e052456441c58d4a07a41a041bd80c206f40d98b0315fe06cc55c913515f600d428294d10f7207a451c41bd83662c120dbca81158e0c345b141b38c3a0b2c1b941b1a8da0eca0d6c4f909ee171ca8741a7a66204320d2c3d1269a1b620d0d1e10a02318a0c9c401085d05fe25e865f229649e20b4cf8302fe41da0abcb79150a0c3456541279e8205e47c740a7810a248a04cc5d90cf60d0c17f835080ef196449b4047907205a2004c077207e135c023904500120564762400980124eec7934077898e14ec023c047207e14d423d81ea808f00247938043098e003c023849727760024793903d0792411c6818ec502aa378c06c80990912397c166842d032a4c5413a875f07ee049c04d404780123c9c02184c7001e40f41e490471a06011c04c8e5f059a10b403b8195014e1d7c9088193099a04b480e41279d8a064c0158127203a055c817826512961b92023c0091e4e010c263800f008e067c95d891c808f378c72f891d00123c9c823903d085a0f2495d8177090a40dc2008274801340f40d3903f079206b472f81a51eee06842a0800f008e40e425280091231069e0d381a504d906b602081a7034a150423d800e834f3b140d2814d1eed069681e80e7034a14d4823903f032212841e48918834b06947628137208a05746f180d902e906960ac9044834305fc823419381b200048ab418b831639ac832842b20bd062e0c58e63085239920c5c42d1101035e06b8f308313041483b417da36a2a3c0008d55132a2a042918c6124621a0454587331509041e20786ab02fa1cfc0c194fb04861a2c35584dd00f223aa04ec5ef07c61864917809d020e4ed20bec73f051105a624a84f682a718848a5414f813a4522094c61d2a1e13d205fc4dd002502ee007853e81230ef42008e7d03b90226007853c80974a1c02580ba80931aac345845d0091011634785150112000438485fb276e48cc26884e309ce139426b8129012241740dc80bf00ca02f498480d51782100c0f18489041211fc1ce8415024a310c01081cf171e4e6c4b88555008a1712094c5fb055102fe34785150112000438485fb276e48cc26884e709ca135c048905d037216b403280d51782078c74380bf0356004c5d289cf0a462e6a05fc64b0482287a044c0010e62139404387310a72145426b808903da062a044c4d7017e022426b80bf0e62092404540bf89ca271409480bf0a721a3c2688515098e270c4db89bd0c0a28fca8184f9226a26fc43985bf07b626e43ee882f088e437c0b48faa825302fc39885390a2a135c0c4850f035604a44de40bf8e62064c00089c909ae138c28a84d10a721cc40c981a10002053c2fc84ed031205f418e847f0836458c1ed81d307ee02fc4e1414f939214740e2831d057e0c0c4db87ed0c0a053a05fc5390c0a49cc0a9954f1c823e947ce80be834300040c984d71375064e27687310a72145426b818b82ee022c094c1770dde0714042817702520c720c4c6ef09ae09540428110806b0dcc01a417b826e04c404b41118a260f8c2b184411d0e457c7ef947081af1294250905e818f19ec93040b195f62be49188af4811704444954071801e14242898071034202c427f86f7018e062a038c071001e138c0c481a50116479406b817a81170694289850903121bdc27f80830115035e0c9806501ae05920d2c1a1001d01c600792a703121bdc0388135087202c600989c280e311ec28980710872474c058837522ee099a038c47b0a264a9c026807112460de444b8375052a2afc9a9863f031e0d544c192e3043a045c474823f140d06869538134832702e4059801d0102205a0b7d21502dd063e53481648313139400741818a3e14a45e2417d8abe0abc28e852513ad01762f8805c82c32c0c5808aff15ea05843e6416f8d364b72025c0810095003e28a800e82c32bdc2238b00829f051448f414188ba533209cc9c1133607a44c74133992a211a094d4111245022629389ba80df05140444005800a01ba02bc00500ad01ce0028072824700142264121800a124a087c0050d89043600286be820f00140c440fb800a4ea2079c0050b05034e0029478819f001416c40c9800a1de2054c00523750276002942481330014a0d408f800a1b1a042c0050fb101f6002886080bb00148ae404b800a174a024c0050ced009e00286f50d163efc47f8788801f144c0074019861a22f2007c001001e120c23984850032009c356854323ce012400287230cde03bca6684150706043c0348063009600141ba87230cde1bc402e81c72882026c047951c80970b741938025072e01f43dd809a809351342ef40278a12012400c85430e6a1cdc007848509fe009c054831f07160174042804b13ea02260a489b48097022404c804a804f1214054831f260a10f404e8353004d02a6038805c809300642a187350e6e003c2418473090a142427f80cf23ba02a402480c9138d033e1c591dd01520124064804b021a021404180890133219442e87dd100a270c2ec809925ca343c4e540c980e2034c41180fa809300146108397062e0122054c0050de218740548721184219dc9b1839705be51044fd40a98c3a538c98285d1281102664ed89df0127275c0d0899c8097))))) (q (q (q (ReplayFast.packedGroup 6 0x51b43db81b9013a00b41a98357046a0034a07917729ee077c1be9444801b1b84ac485f704de1584006402d8e761d340f040258002033401281a3018200b404540c1819a139400085370dc203040dc80d506a60d5c0d381ab087a45940f1837d2985069e29b8fbe8347009429b828a804b139400081b901aa51b43db809d20ba14ec39d835306ae00942b5808a804b08d427c846b09ee11b40e285c707e61dc41be82a3037e00920cfd35b188a102a0c2c5b9177d05ee29b8b0882e7040421e818b169d058e5c3850d21f9053e08285a50a46040207cd0fd0c962e1a034c0f909ca01a207cc0f9046a4e3c13581c3066903e611a814f00d209ac9c7816300aa03e20b1d4b70669053e034823501820cd207cc21d0dea069a078cb8b0a1a0762034d38f046a53d4078859700d2058c07c89770e8241e207cc26b271e08d4a7a859700d2072c0b1874112ee08540ab8e15015a05cc07c40f184364a6411a94f500d2086c0b1874101e101a64ac814f046a09ac9c780690669024e0bd807b13be276c4f0809313b905ee682816a80d30dc416f933100d21edc07e8396829f538494840e181c2068c501409b8136105c0a7407180e21502002c5ef000904764de8ac902062d6a07fc0450a7503a609e80e881cf064407340cb823a2d82048c0cb0121035e07f80d682cf00cc0b341758cfe2fa20b6c13f02f5020e000808282c71bd42564161877e075a0a8c81305c103ee019856681e71bac62f40e9827e539a06fc0df02a1038e0e3853a814b198449c408f814a126a019c001011e02146b7808f000202140718d33032e1bcc37a803281c7023c0009153010902d626b817e811f038c0748b9f016a494407680eb062e023c07d80ba816b03a45cf832f0002038c29e80f3257602d42a086c10209054680180df1e8e0be482a40e981c604dc06a817481c70004484819b01aa036407480e3030903a674c81551b5d038e0cd81b9027e05441e491570d66064407386b10209036606a819f2b31033623181748007063400140ad819a036461d80cd213603647a180ad1dbe038c074891901b23d0c0c890a481d3033484d83c92129033605680cd000214d409f80ad229a05b2056d09501d2058c29a81a91cee03647a1818d02c6058485090a503de1c4c000847109ee02b4386816a8353058c0748535214234bc0ae8001010a37ea0b1d09b0792058a0b0c1612112135c84d83c502c703647a183a52149058623f84850a7503a613680ba81b303a406c8b7681d302ec06cc0d901d24ec206cc0011dbe04c40dc80d9139904be22e81b28257305c0ca81911c5504a6010929482231a2c3558fbf227201e4122401ba46a087428c839b0be6076c9dc81c1069e006c00f811101fa018c2cc914912fa108c15082a306da2252088c045091900c614681030a520e8c01840e781ce23f2054c61d015102de02080590839001e022800106061a3c094812b28da001c2de8761072a1e2c19c812f016e0ecc2b181ab02220414206412f86060004094812b000e16f434783390f161d842258045026e01640dc804f04aa02dc5e081ab0d6a0444082808d82ba37b2003c00128da0c0c347844b008a1bbc0038121026e03f4334866700ee06e4010801f08860194046839d03b61c1439d9110800f0c0c97b800128da04a402281e10f5a01542f9800706724ddc05b8111020a1aca095c68f08960114929802d24f205ec9e0805901fa05fc0dc84bd003e095403280d5082a3a1ca1e412988c6455a088c68f0896021c0a28b6d2aae04045418a1315923a24327867f05a621c45b486790f5217cc2ba946505d902de4e280b1828a2dba056c1110355027e18b8105068a0afc197406f835e06a406a80b68047008c1fb87310e6a1cdc0378b03160a2be433d8507012a26a40a38afb226a0582037c1d303c9008e30f923d268e008c0378b04813315e42bd8b2e80df26a404f816280472c0c37b809900de079c24b8af7268e04a40388023025604bc1d980ad28d502660f38099084e125c57f83a321ae0ed41e8934d261e43f204cc1e70a524d1c4d4406f83ce07ac04c8b2b00de2c549a389b10a52125c1fb80b083d72c140f3806f268e07ac918809883d7146c28f89ac8133079c0378b29166e140458c82730e92219c0f5406f80de02620f5c3e52aa10266594809903d501be04c8afb00de2bec04c81e70cf6051c4d441eb828a26a20f3d23b15f10796a68845d09ae1ab4ab381b283bb07744ea41e38c42238a0f0c0451fd10776000899713a226ac16a899083b32db429289c283af0f241e690cc83a714dc29980408113142429d40418082022205dc0410175008e020802280e30104038400f8082003a0afc04102bd073602082c08393010416141c7808218a20e2c041115d0276020845280ab0104455405380822282012c0410049001604e800480830004020887e808736c40c68d868083010402a80530f9d01060218041124506f6877951121ad06ce9a4929b091a12ec348841480f701ec7454179a91205e456c40f1a7c2150a04cc0350e6e4d1a01ac035039206cc5808b89149e2dfc3078acf06b60b6c030809916c21ab426b845d23ce533407f839f038902665c3867b226a2db45278b7f159e0d6c16d86ed08b62dd4265403580c206f407881bd038e072404c8b8114a21a9401a8343045e) (ReplayFast.packedGroup 6 0x135c27284e7138e26ec4e286990cf600a44e48737004e00944db85e518c2031c4dc89c10aea4cb42bc89be8053006c4e184d1138e13944e2867b09ae26ecaa388f91379009600d89c30c2e551c4de885323c607240e682e90442262c4c782c72696179c11480db1372013c30a89bf0a8e03ca00dc01b008a271caa389bd0a0a271c00d9547137a135c27289bb0026271494689c88037009442e801b138e176401480830dfd00a600d8026804b006c0128027aa8e26f428289c6804b44144028025138a551c4de80271376540413989c900c226e2013c025138a006c4e385d92a8e26f401489b92366272439a923b29b2009c1ba4029804a2714355845d0fe6018425d89c923ce27041cf83ab075a1d6c2ba85650cae47640e992bb2539009600d802910ba009443189c70d62551c4de85050056144c4ca802d13761ab49228ce7137e2994246838b0f1900b633d85d92a8e26f4375845b04fa1a644dc815123b226fa015c01b138e26dcaa389bd0a0a21e40158497007a2702015d547137a271c4db8501005221948fd89bb0b1e04544e04029938e19ec2ec9547137a141437c402593921a5430286b12a8e44143f98e892a060d6404589c10af615c40ad839f1f6210e49738138803714541d0801b0a2a03fc39884388037551c00d85150d1e1c44003809e8037271434786230a3216f43888339131626544cd81050bba19fc34d864f137e476403a92351372006c2ba8607188220f200fc4d1138d002e00581310a6e36cc09f800b0a6e382c00585371c26002c29b833b1c0d002e09b813f004a002c702813702ce3684072802b026236bc09e8deb003e046470680c5079200ec21684a101ce0a9c1879248801704c409b800b02b236741e483a51211009670481591b3d007e00f8137004a06444844025803e04c409b800a803f04c400f85371b65007e0c8801e801b237400692fc803f14dc709400da7d60a542f880c8801736bc0ac8d8a80070034001800b000206e4a3687b7013a033406a8499003e00940ca8b08804b38840aa8d88801b000c005800103720354a3687b7013a033482e93c1001a122400480251c6636cc79b8f55005205741058f5b0a6a12147af8f571e9a10b41e4812d0325009600f90691bde057483a853520ee0cec837400d8002000c0dc80d5278200340ca81911c6500360068021831a3a3a006d3c11ebd000e00081b901aa009401693c10042000c0cb812a800700040dc80d5001a14e429b8025005a4f04aa380471d0e51b43db809d29320084001800b20ba05ac0039103069e07540ee8503022500b6001800128da1edc04e802d02ba05646ce402d80060574012800120ba0334a3687b7013a06e405e80d5000600b421680390a72016c6c98d9f1b2a082c0968195262a21e4809405b82b2000a016c15d02b235fa012c0010a6e51b43db809d1212000c000800b03720354a3687b7013a03349e0802d004a0232016c15d1b0d0096000815d018236c2001c0010a6e002c0dc80d528da1edc04e80cd000641c401693c1155a0412001c0010a6e14e4006800b03720354a3687b7013a033482e806b0005007e0008104800700040128003003e20e4045401f800228a40d54003800201ec8b793c101fa007c04781f51cd2405c79980df1ff2016c001407b82ce3b045798283033a04bc4dc918d131d01ae0008537001a002c0dc80d528da1edc04e80cd004a008435985a5000214dc29c88391d0e5264097808a8043000429b8539001a06e406a946d0f6e41749e080fd0042007caa38047087a0ecc32f927906f20df40fa823702a60a8a023c17f03550096000842700f603ec02393c1016a06aa006c001001a1cc429b85390e26002c0dc80d528da1edc04e80cd004a4f04aa38093015601ac000815d1b62361c060c18d020902ae04680d5015605748a040ab82ba07bc6c14093a782023c8388f3320c60cec835408f800201a60828049828a0402012c0010d66242410a8105004a06540b340258a0a551c080400d801600040dc80d528da1edc04e80cd20ba059404880250a6a00349e080fd008a06b42a8847f07a2107490e8173028a024a012c53b0a2a002c000905d037251b43db81650b3e033407c853b01aa024404e802500924f04242954713020e3c0a783a520dd0096005800120ba06e4a3687b702ca167c06680f901aa024404e8b8700d20094190833902c6023a048d217111d023e29d8513029e023c0a0855102520ec2047c3b502e6062c5ea89dd177606845cd4025804a429a034c35304e2429a024c1650b3e1552006c00128da417400587b702ca167c04e853512c203345ba81248017033428586b1000206e406a80bd28da1edc04e80cd20ba139400693c101fa03ac0768021003e002c1cc8123009250ac10881f50f660fe41a9835704ae08d41be818502e209bcaa381ab03be013c0348537021a258c047853120e243a4608812d0ea5023e084818b025a05843a940698dc20e448638e1321ca073c0de809121ad00de28a80fe8017007c000928f06f200dc00581f503e602ac0fe403784e20c2439d8036801b139400081b928da1edc04e80cd20ba003403485370dc2023c012913b05625622047c0690a6e02b2034c53b0e76023c012c5a700d209c2006c00128da1edc04e8025001a00b629b8908801b0334272800120ba)) (q (ReplayFast.packedGroup 6 0x4a52026d46d27ba119a01fc823009900de0038356806b14145b9402fa5e61512011c2c9004500a666a87851fe5001e0038036804b15045d480e31069001e39e80170e76021c0148007007e00945c38b6106422a24000800501e20dac40c810302de21c2012c03f000e1cec00b8051010e074c30280250be61a342598339006a015438a88710002001402b802f0161015e0a28a8280ab00040454035802e1cec0438605007e00a40288035233231541b58004806b074c01284b3067200a42cd868d0be6005c39d80870c0a00fc43987dd105e00d450c850f226a2d1c1ee8b54806b21cc41787dd10e218140178a070a1e44d453e83dd14fd00be40d87a9271a519c0ba40258e760c5c01f80070052005c028808703a601544398871004a25e43d4881b16f2055c5428b5d006a1aec263868f0606015c5b48c5708be0e2c07a802e80af1ba428e845b1a261a1a02ac0170e76021c01f805123320dac022c0010009009601f80070052005c39d80870dd201440e9886f00aa521419c834d0e060004002836b008a2a2c50c82d3004a223202ac87110361fd4439882f12f221bc2eb86e900aa19f42c0928b2702155c26092c1177a00045418a81040a034418880050116116c20981030c8612ba02aca8b16c62dbc22d888c808b21cc4bc935d008a4a2a01fc0170e76021c39e8acf0c0a001c5638ad10dd20144535803f159601545648ff508b605444384055800200142958573147e01161c584c718ad00fe00b873b010e1cf45678605000e2b1c568802903a617cc346859b14160004002852b2a0621cc3ee882f007e2b3c89a850f158a0f74561403f800200140a28ac8805f00bc542928b151500be0178b7922262862017c2d3006a0c349458a1b05dd001e014897303a60114003853c80531cec00b873d03a600bc01f8a6709660ce42f98087000200143ff8e8910e21ea440d8029010e06ec539938d07d205d2017c73b007e005c39d80870dd2014439e81d314ce015400080050ffe19447449369105a4d74439887104160f2406884c712f24a2c1c5802f0d1e49f493c848d09160adc22c815100ae016c0dd8af908262bd202dc8d70fbd015e0e980b680ab2bf4aa08aca809f005c3a0401b92e6006a023d46d0f6e167a01ac67d0cfe2a12011c0cb0011005e00b873118f2000400b8023000a00a655c814b2a8e2b22011c0470e6a074c39b80170046050c00240238046551c57d402396021764002867b009e00d41ba802315ea00a40098af90a3e040c02a848d257614147ac405587160e6c57e85810a0a1e32014c69b0aa2135c92292bb15fa12342c0838b14e60c340144035806a2be4a26855109ae050495d914b091900d65808aff0af6001424b851f246200d48588af523b2165a027c00506b20d7430f802315fe1cbc57a86ad002601dc982923f0069011e39a8017007f2c0c0a4954716dd00d62bd803502922be201ac0050fca052457b402b8fca15d491a8098802f000400b802b0e6a0714034402b806a00fc00b802b252a4bd407786ad2a960cda015c03f0e6a0c5c01a80170a721cdc0e986f1008e00ac2e4871f066e198433a8121091d00ae0e291dd0e261cbca7186ad046a00aa023d1dd01aa02e4059861d00fe538a01ac03f006a005c29c81d30e624754a614035807e06d439b8731006a005c8ee93c127b601ba01fc51703a60d1400b87310de2530c3308669019e010201ec4d7008100ee06b8f311e6a127c796403983220654717402b85920c4c180811b0196147c735818d1e69005e00b802b008100b61b8800480570dc4002801706e21c840e986f100e6135c0cd92a7014d005e1b8872303a61cd437885390f6e4a640158a2900d2000c0318137091a1acc00b809b007e015a015c36f06e200aca3685390e461cdc0e987310de24754246803900c64ba40169321016601f4040807f066a50240cf83570bee1052016c48d1c2e3a1c220893d01a617441f7869102be00b49b1403986e200ac29c81d3091a1edca3687230e6206e482e809d01aa385c21e8e87088224f41c185d107de1a4494e815f00aa00b6a778356805751b4390872319ce04dc0dc80d51115009622c81d0803f26cc0518b168037004c05d4005803e009c00d89c32a8e26f40158025137639844dc802d03062704002860b01ed00b600d89c30e7e00aa012d547137a006c4e18027005600e40128739138e020c3a5802c804b00ac355845d0d16007c012801b13863efc02f81832272043c2ba8079137e02941c5878d138e4edc08840398e26041c045402b804e1c4c012801b1386551c4de86eb138a1a5401c8521011626e426886190056271c02089bf138219ec2f591d90a92182c4db83df0bca554443287dd23f616dc113803b03a6335489e857520ba15bc09895188077006c4e185eb0d220094aa389bd253649e40b6805907164174033863b267a262a01cc01f062e041401c81d320e100e618b8188805b47d44e0402b8036270c26889c7003e009caa389bd0d02558c4dd8107138a2704420899a803f006c4e19547137a141400f4029a6e249a2013c9c90036270c00f80271372006c4e19547137a16a44e2867b1aaa1cdc4dd851b18c227044db83a30bde144c03690d6804f009400d89c300c21cdc06e91d328da1edc048800d02c9009600d89c32a8e26f426384e309a2) (ReplayFast.packedGroup 5 0xe601480c2806f005c897403182fa0152017c045028a551c5b6402d802e55a4393402ba54e0102012c017004900a60268018804f1a2405d80e90f6e51b418a9456804b0034897402380722ab2008c01700321374008401f804a13e200ec3710033005c91c801729b2008c00b91d3000a007c014801729b201cc00e802700322b3a00ec01729b201cc00e8535007e061a00fc017152200a400b94d900e600b400f899313f227744f3802b104a0c6c567402ba35e343a00fc073002e536401484ed003e296c5dd8b1703020d84859401f8052293c039801729b200a4016861502962bfc590801f0fca14042ba8af5005608b45c3402d80c6052c02b401f94722bfc00f8b1710622c8200cc01913e100a600b94d90052008e3958023012900a6002801729b2004c00e4027802e1caca25872c803b005c0398177001e5364025400f805e4bcc007401997b629845e2803117f5004602680ba801b008c1b886ad002e003405d801300e2016c00b802306de0dc4356800d00e21bc4392801900520e4c2a080bb0d520c5c035847b006e004200cc02306e2005c356800d00e202ec953836f0d520f4400c831700d6436c0c580668033242c05c8065031d003600e802306e21ab4392801700321aa43db946d004e4a6497a80af001a307c1da803b020a551c0a28172804f014c057401d803a00b4011401daa8e008c1b886ad25ea0dbc00b80190d52009c009805d023a147c0de818d1d1e0354059801d036101767af81950a3e38cc06a915702023cda013cacf02063d7c28f8b6c804701cc00b86ad0cd21c4c5528023004e012e0c392f51219006600b91e50d5a291c356801700da0dc403b86f10e4a0064508805f0be2012c02e90fb00f201ec7299007201e10c45a6407b839e2ee40f48ada80f3542489f951a80bf1ab4354807900be2b1c5af8b6316c219ec0db926480f31ab452340778d5a291c37886ad002e01b439283710d520064508802901522cf402f8ac716be2d8c5b081e90f724c642808b5a805317c49e5807d005101b6356800100da005c35486ad062e06dc82b4073802e50e2036c9bb148e0d9c563402380e60cda00cc6ad0d5208f48ee80230c2e2b1c5af8a47002e08a42ac800506ce2d8c56381b715020b4c00c806d0eae15d4155944916b9008e0278022806307a4307803080eb01a402880ac804300847af4073846e4a1a037c117024d01b630786a52831001e00380e080d7001c10a4069800e09c2027c007009d019e00389e080c7001c4fe405f800e2d9202dc0071711015e0038b3480ab001c5464051800e0d4a026c57d09ae005c90b86ad28da0134233806322fe))) (q (q (ReplayFast.packedGroup 4 0x3e0988002801b01a400080050322000c09881371c52322404285ec8013003c00b803900120404284803b0026007a004c00f002e00e400880ad001200540068050801f01ac0438001020a0514080800f226a25cc2d281b7234a21bc3a289350a1e005200fc01f005d0096083802e803b16a4017401b8c46013a007c67b07c90036007800d10bd004603581b700d20044545867b0036005400e800f00020414a9880250aea16943f28a86803b01ac0db801114d6000408281030a3e01a4545867b0d320ce422d86e7010e2064438928f05a216ac099401b80d621640a38087003a0412008c34900d50026035801b001200946aa85a5036e004463082e70061006e00b8074803301a4056401180d6179428091b50dfe021c42e8d55100a09cc0db4009801a0064016836f0011003e8ee850f0013002400e81450009002652480170012018413b92bf06e200bc05f8011000a003c5a68ac50206009c00d92f5054a04ec5a8402780c200140a28b4e801f002495f837100c209dc01780bf001e00440068027034a073a004c277005e00a40098aa5001a00dc01f80bb00820024007946d062e00dc01783a91536011c0e786250b4a41e2020c02f00262a94a3d80ba807f2a94002402992f600a40028973062e01240b4403b802e022200dc0170035) (ReplayFast.packedGroup 3 0x2601e802b001a0014001800909ca14f2004c1d30269000e18b800900224f0400080050006129c0bc40038002001400893c1062e002486d8137000500460008005062e002437a801103a605a424c800f010a2612008c001000a0c5c0048011003200540cc8013001e0d1200cc001062e002437a80850d65005673481591c31004e79981591d25004600080050dea002418b8011000604dc0988f35031a39ac04282c503a641da008c009062e3e04000800502f24f040a68ece801b014400c8011000200140068069278201ba008c00d03a60ff2006c06900ea014400685370006427409b849c801b000400281950019)) (q (ReplayFast.packedGroup 2 0x540019547003a009404540038006003200ac009003204c495d946d0f6e027400a401980320024002802103a6008c0ae81590086016470f818d1d3500660048011010a129c00ac17b1211001e06c84a7012e002406a87a1000e00ca009d547000d003e0078008800f0014003811f0069004637a86f30141) (q (ReplayFast.packedGroup 1 0x36425380d50372042c00540078006001400a8191032a003c7194003802a002429c81d3002e001c001801b03a6001400780230f12005c00980148007) (ReplayFast.packedGroup 0 0x2001400a81910012000c0038011010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29722 : (runProg 6 (evenMask 217) (s29722,get4 s29722 0) p29722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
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
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h14 h32 h64 h78 h90 h91 h96 h104 h106 h111 h112 h115
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29722 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R Z7599 u104 104),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),Z5055,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z5835,Z1937,Z1937⟩,⟨Z2806,Z6859,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),Z4080,(R Z7742 u104 104),(R u65 Z214 65)⟩,⟨Z1135,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1135,Z1135⟩,⟨(R u106 Z2178 106),Z6174,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2951 57),(R Z7021 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z503,(R (R Z4426 u32 32) u96 96),Z503,Z503⟩,⟨Z1364,(R (R Z5517 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2356,(R Z6490 u64 64),Z2356,Z2356⟩,⟨Z3183,(R (R Z7171 u64 64) u111 111),Z3183,Z3183⟩⟩,⟨⟨Z710,(R Z4702 u115 115),Z710,Z710⟩,⟨(R u1 Z1674 1),(R (R (R Z5644 u32 32) u96 96) u115 115),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2677,Z6716,Z2677,Z2677⟩,⟨Z3486,(R Z7441 u111 111),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,Z7644,(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z5135,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1974 u104 104),Z5962,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2848 117),(R Z6900 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z291,Z4154,(R Z7765 u64 64),Z291⟩,⟨Z1177,(R Z5395 u90 90),Z1177,Z1177⟩,⟨Z2196,Z6294,Z2196,Z2196⟩,⟨(R u57 Z3012 57),Z7070,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4459 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,Z5555,Z1447,Z1447⟩,⟨Z2415,(R Z6546 u104 104),Z2415,Z2415⟩,⟨Z3244,(R Z7226 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z737,(R Z4958 u91 91),Z737,Z737⟩,⟨Z1773,Z5672,Z1773,Z1773⟩,⟨Z2718,Z6744,Z2718,Z2718⟩,⟨Z3548,(R Z7468 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R Z7682 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z5234,Z1088,Z1088⟩,⟨(R (R Z2027 u104 104) u111 111),Z6030,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2911 u104 104),(R Z6943 u111 111),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z7809 u111 111),(R u4 Z339 4)⟩,⟨Z1218,(R Z5429 u91 91),Z1218,Z1218⟩,⟨Z2239,(R Z6348 u64 64),Z2239,Z2239⟩,⟨Z3084,Z7114,Z3084,Z3084⟩⟩,⟨⟨(R u68 Z592 68),Z4502,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R (R Z5592 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6614,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R Z3312 u96 96),(R Z7254 u111 111),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),Z5724,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z6788,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3596,Z7492,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R Z7718 u104 104),(R u68 Z167 68)⟩,⟨Z1117,Z5288,Z1117,Z1117⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6100 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2934 121),Z6982,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,(R Z4336 u91 91),(R Z7838 u104 104),Z387⟩,⟨Z1290,(R Z5473 u91 91),Z1290,Z1290⟩,⟨Z2278,Z6422,Z2278,Z2278⟩,⟨Z3103,(R Z7139 u104 104),Z3103,Z3103⟩⟩,⟨⟨(R u14 Z663 14),Z4620,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1567,(R (R Z5621 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2602,(R (R Z6672 u64 64) u104 104),Z2602,Z2602⟩,⟨Z3386,(R Z7292 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R Z915 u90 90),Z5010,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u53 Z1885 53),Z5795,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z6826 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3683,(R Z7540 u104 104),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z7619 u104 104),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R Z5080 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1945,(R Z5855 u115 115),Z1945,Z1945⟩,⟨(R u53 Z2810 53),Z6874,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z243 14),Z4100,(R Z7747 u64 64),(R u14 Z243 14)⟩,⟨Z1151,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1151,Z1151⟩,⟨(R u106 Z2182 106),Z6196,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2974 121),(R Z7030 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z517,(R (R Z4437 u32 32) u96 96),Z517,Z517⟩,⟨Z1396,Z5521,Z1396,Z1396⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6506,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3205,Z7191,Z3205,Z3205⟩⟩,⟨⟨Z714,Z4726,Z714,Z714⟩,⟨(R u65 Z1700 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2692,(R Z6730 u64 64),Z2692,Z2692⟩,⟨Z3501,(R Z7447 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,Z7648,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5200 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1982,Z5986,Z1982,Z1982⟩,⟨(R Z2881 u64 64),Z6907,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z306,Z4178,(R Z7783 u104 104),Z306⟩,⟨Z1181,(R (R Z5408 u90 90) u115 115),Z1181,Z1181⟩,⟨Z2207,Z6310,Z2207,Z2207⟩,⟨(R u121 Z3026 121),(R Z7076 u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4464 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1475,Z5563,Z1475,Z1475⟩,⟨Z2419,(R Z6560 u111 111),Z2419,Z2419⟩,⟨Z3259,Z7238,Z3259,Z3259⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z4966 u32 32) u96 96),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1790,(R Z5693 u115 115),Z1790,Z1790⟩,⟨(R u53 Z2725 53),Z6753,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3566,(R Z7475 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3839,Z7688,(R u4 Z144 4)⟩,⟨Z1098,(R (R Z5239 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2034,Z6054,Z2034,Z2034⟩,⟨(R u57 Z2918 57),Z6960,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4278 u90 90),(R Z7817 u64 64),(R u4 Z346 4)⟩,⟨(R Z1230 u96 96),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2252,Z6362,Z2252,Z2252⟩,⟨Z3089,(R Z7122 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u14 (R u13 Z609 13) 14),Z4530,(R u14 (R u13 Z609 13) 14),(R u14 (R u13 Z609 13) 14)⟩,⟨(R u14 Z1519 14),(R (R Z5596 u32 32) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6630 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,(R Z7262 u111 111),Z3337,Z3337⟩⟩,⟨⟨Z859,(R (R Z4990 u32 32) u96 96),Z859,Z859⟩,⟨(R u4 Z1836 4),Z5730,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R Z6792 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3633,Z7504,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3879,(R (R Z7722 u64 64) u104 104),(R u68 Z171 68)⟩,⟨Z1122,(R (R Z5313 u90 90) u91 91),Z1122,Z1122⟩,⟨(R u121 Z2125 121),Z6122,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z6988,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4350 u91 91) u115 115),(R Z7843 u111 111),(R u65 Z415 65)⟩,⟨Z1302,(R Z5482 u91 91),Z1302,Z1302⟩,⟨(R u112 Z2285 112),Z6434,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7146 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z667 14),Z4642,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1571,(R (R Z5626 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2610,(R Z6686 u64 64),Z2610,Z2610⟩,⟨Z3420,Z7424,Z3420,Z3420⟩⟩,⟨⟨Z935,Z5026,Z935,Z935⟩,⟨(R u117 Z1907 117),(R Z5807 u115 115),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),Z6834,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3690,(R (R Z7565 u64 64) u111 111),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7632 u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z5118 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,Z5861,Z1957,Z1957⟩,⟨(R u53 Z2820 53),(R Z6880 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z264,Z4118,(R (R Z7756 u104 104) u111 111),Z264⟩,⟨Z1160,(R Z5352 u90 90),Z1160,Z1160⟩,⟨(R u106 Z2186 106),Z6214,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7036 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z541,(R (R (R Z4449 u32 32) u96 96) u115 115),Z541,Z541⟩,⟨Z1404,Z5531,Z1404,Z1404⟩,⟨(R u106 Z2380 106),Z6518,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3209,Z7198,Z3209,Z3209⟩⟩,⟨⟨(R u13 Z718 13),Z4925,(R u13 Z718 13),(R u13 Z718 13)⟩,⟨(R Z1736 u42 42),(R (R Z5652 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2707,Z6735,Z2707,Z2707⟩,⟨Z3528,Z7451,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,Z7656,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5213 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1995,(R Z6006 u104 104),Z1995,Z1995⟩,⟨Z2896,(R Z6914 u111 111),Z2896,Z2896⟩⟩,⟨⟨Z327,Z4206,(R Z7794 u111 111),Z327⟩,⟨Z1192,(R Z5413 u90 90),Z1192,Z1192⟩,⟨Z2219,(R Z6326 u104 104),Z2219,Z2219⟩,⟨Z3052,Z7080,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4468 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u77 77),Z5575,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2425 u48 48),Z6586,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨(R u112 Z3293 112),Z7243,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z758,Z4971,Z758,Z758⟩,⟨(R Z1814 u115 115),(R Z5699 u115 115),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2731 53),(R Z6761 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3575,Z7481,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3858,(R Z7696 u64 64),(R u68 Z159 68)⟩,⟨Z1104,(R (R Z5244 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z2052 u48 48),Z6070,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2926 57),(R Z6968 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4303 u90 90),(R Z7824 u111 111),(R u4 Z353 4)⟩,⟨Z1235,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1235,Z1235⟩,⟨(R Z2266 u42 42),Z6394,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3095,(R Z7127 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u14 (R u13 Z655 13) 14),Z4551,(R u14 (R u13 Z655 13) 14),(R u14 (R u13 Z655 13) 14)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5603 u32 32) u96 96) u115 115),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2560,Z6646,Z2560,Z2560⟩,⟨Z3353,(R Z7279 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z882,Z4999,Z882,Z882⟩,⟨(R u68 Z1853 68),(R Z5744 u115 115),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z6798,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3642,Z7515,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z175,Z3883,(R Z7727 u111 111),Z175⟩,⟨Z1126,(R (R Z5324 u90 90) u91 91),Z1126,Z1126⟩,⟨(R u106 Z2166 106),Z6142,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2942 121),Z6996,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4362 u91 91),(R Z7849 u111 111),(R u65 Z428 65)⟩,⟨Z1313,(R Z5505 u91 91),Z1313,Z1313⟩,⟨(R u13 Z2308 13),Z6449,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7159 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z671 14),Z4682,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1595,(R (R Z5630 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2635,Z6694,Z2635,Z2635⟩,⟨Z3427,Z7430,Z3427,Z3427⟩⟩,⟨⟨(R Z964 u91 91),Z5032,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1914 117),Z5815,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2783 117),Z6839,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3696,Z7578,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7640 u111 111),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R (R Z5124 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1970,Z5872,Z1970,Z1970⟩,⟨(R u117 Z2835 117),Z6890,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4130 u91 91),(R Z7760 u111 111),(R Z279 u78 78)⟩,⟨Z1165,(R Z5371 u90 90),Z1165,Z1165⟩,⟨Z2190,(R Z6224 u111 111),Z2190,Z2190⟩,⟨(R u57 Z3002 57),Z7049,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z546,(R (R Z4455 u32 32) u96 96),Z546,Z546⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),Z5539,(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u106 Z2391 106),(R Z6530 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3234 u64 64),Z7217,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z723,(R Z4949 u90 90),Z723,Z723⟩,⟨(R u106 Z1749 106),(R Z5658 u115 115),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2714 u115 115),Z6739,(R Z2714 u115 115),(R Z2714 u115 115)⟩,⟨Z3538,Z7459,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R Z7672 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,(R Z6018 u111 111),Z2022,Z2022⟩,⟨Z2907,Z6936,Z2907,Z2907⟩⟩,⟨⟨Z332,Z4238,Z7801,Z332⟩,⟨Z1209,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1209,Z1209⟩,⟨Z2235,(R Z6338 u111 111),Z2235,Z2235⟩,⟨(R Z3074 u64 64),Z7098,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4489,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z5585,Z1500,Z1500⟩,⟨(R u112 Z2499 112),(R Z6600 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3301,Z7248,Z3301,Z3301⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4980 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1818,(R Z5720 u115 115),Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z6782,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3589,(R Z7486 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,Z7707,(R u68 Z163 68)⟩,⟨Z1110,Z5257,Z1110,Z1110⟩,⟨Z2083,Z6082,Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z6975,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4322 u91 91),(R Z7832 u64 64),(R u68 Z371 68)⟩,⟨(R u57 Z1245 57),(R Z5453 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2270 106),Z6406,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3099,Z7133,Z3099,Z3099⟩⟩,⟨⟨(R u14 (R u13 Z659 13) 14),Z4606,(R u14 (R u13 Z659 13) 14),(R u14 (R u13 Z659 13) 14)⟩,⟨Z1553,(R (R Z5607 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2583,(R Z6658 u104 104),Z2583,Z2583⟩,⟨Z3373,(R Z7287 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z903,Z5004,Z903,Z903⟩,⟨(R u68 Z1864 68),Z5790,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z6820,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3651,(R Z7521 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4069 u32 32) u96 96),(R Z7732 u64 64),(R u65 Z202 65)⟩,⟨Z1130,(R Z5336 u90 90),Z1130,Z1130⟩,⟨(R u106 Z2174 106),(R Z6158 u111 111),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2946,(R Z7006 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z452 14),Z4386,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1349,(R (R Z5512 u32 32) u96 96),Z1349,Z1349⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z6470 u104 104),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R Z3179 u64 64),Z7163,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u13 Z706 13),Z4692,(R u13 Z706 13),(R u13 Z706 13)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5640 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2668,(R (R Z6706 u64 64) u111 111),Z2668,Z2668⟩,⟨Z3456,Z7434,Z3456,Z3456⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z5047 u115 115),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1925,Z5826,Z1925,Z1925⟩,⟨(R u117 Z2787 117),Z6846,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3722,Z7584,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z7601,(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z5056,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,Z5836,Z1939,Z1939⟩,⟨(R u53 Z2807 53),(R Z6862 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z225 u77 77),Z4086,Z7743,(R Z225 u77 77)⟩,⟨Z1137,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1137,Z1137⟩,⟨(R u106 Z2179 106),Z6182,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2953 57),(R Z7023 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z512,(R (R Z4433 u32 32) u96 96),Z512,Z512⟩,⟨Z1365,(R (R Z5518 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u14 Z2357 14),(R Z6492 u64 64),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3197,(R Z7172 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z711,(R Z4708 u115 115),Z711,Z711⟩,⟨(R u65 Z1689 65),(R (R (R Z5645 u32 32) u96 96) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,Z6720,Z2678,Z2678⟩,⟨Z3489,(R Z7443 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,Z7645,(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z5136,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,Z5970,Z1975,Z1975⟩,⟨Z2859,Z6902,Z2859,Z2859⟩⟩,⟨⟨Z301,Z4158,(R Z7766 u111 111),Z301⟩,⟨Z1178,(R (R Z5403 u90 90) u115 115),Z1178,Z1178⟩,⟨Z2197,Z6298,Z2197,Z2197⟩,⟨(R u57 Z3013 57),Z7071,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4461 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u13 Z1450 13),Z5556,(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨Z2416,Z6550,Z2416,Z2416⟩,⟨Z3246,Z7228,Z3246,Z3246⟩⟩,⟨⟨Z739,(R (R Z4961 u91 91) u115 115),Z739,Z739⟩,⟨Z1782,(R Z5682 u115 115),Z1782,Z1782⟩,⟨(R u53 Z2721 53),(R Z6745 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3550,Z7470,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,Z7683,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R (R Z5235 u32 32) u96 96),Z1090,Z1090⟩,⟨(R (R Z2028 u104 104) u111 111),Z6034,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2914 57),Z6944,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4262 u32 32) u90 90) u96 96),Z7810,(R u4 Z340 4)⟩,⟨Z1221,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1221,Z1221⟩,⟨(R Z2240 u111 111),Z6350,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3085,(R Z7115 u111 111),Z3085,Z3085⟩⟩,⟨⟨(R u14 (R u13 Z602 13) 14),Z4506,(R u14 (R u13 Z602 13) 14),(R u14 (R u13 Z602 13) 14)⟩,⟨(R u14 Z1510 14),(R (R (R Z5593 u32 32) u96 96) u115 115),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6618 u111 111),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3323,(R Z7256 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4987 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R Z5727 u115 115),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6789,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3613,(R Z7500 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R Z7719 u104 104),(R u68 Z168 68)⟩,⟨Z1118,Z5291,Z1118,Z1118⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6110,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2935 121),Z6985,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4338 u91 91),(R (R Z7839 u64 64) u104 104),(R u1 Z389 1)⟩,⟨Z1299,(R Z5475 u91 91),Z1299,Z1299⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6425 u104 104),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3104,Z7141,Z3104,Z3104⟩⟩,⟨⟨(R u14 Z664 14),Z4626,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1568,(R (R Z5622 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2607,Z6674,Z2607,Z2607⟩,⟨Z3390,Z7399,Z3390,Z3390⟩⟩,⟨⟨(R Z916 u90 90),Z5011,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u117 Z1900 117),(R Z5802 u115 115),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2760 53),(R Z6828 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3684,(R Z7555 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R (R Z7622 u64 64) u104 104),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1947,(R Z5856 u115 115),Z1947,Z1947⟩,⟨(R u53 Z2817 53),(R Z6877 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4104 u115 115),Z7749,(R u14 Z248 14)⟩,⟨Z1154,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1154,Z1154⟩,⟨(R u106 Z2183 106),Z6202,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7031 u111 111),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z526,(R (R Z4438 u32 32) u96 96),Z526,Z526⟩,⟨Z1397,Z5523,Z1397,Z1397⟩,⟨(R u112 Z2376 112),(R Z6510 u104 104),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3206,Z7192,Z3206,Z3206⟩⟩,⟨⟨Z715,(R (R Z4908 u32 32) u96 96),Z715,Z715⟩,⟨Z1712,(R (R Z5649 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2703,Z6731,Z2703,Z2703⟩,⟨Z3503,Z7448,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3791,(R Z7649 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5204 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,Z5990,Z1984,Z1984⟩,⟨(R Z2883 u64 64),Z6908,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z316,Z4182,Z7787,Z316⟩,⟨Z1182,(R (R Z5409 u90 90) u115 115),Z1182,Z1182⟩,⟨Z2210,Z6314,Z2210,Z2210⟩,⟨(R u121 Z3028 121),Z7077,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4465 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1478,Z5564,Z1478,Z1478⟩,⟨Z2420,Z6562,Z2420,Z2420⟩,⟨(R Z3260 u111 111),Z7240,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z4967,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1796,Z5694,Z1796,Z1796⟩,⟨(R u53 Z2726 53),Z6754,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3568,(R (R Z7476 u104 104) u111 111),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3840,Z7692,(R u4 Z154 4)⟩,⟨Z1100,(R (R Z5241 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2040,Z6058,Z2040,Z2040⟩,⟨(R u57 Z2920 57),Z6961,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4284 u90 90),(R Z7819 u104 104),(R u4 Z347 4)⟩,⟨(R Z1232 u96 96),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6366,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3091,Z7123,Z3091,Z3091⟩⟩,⟨⟨(R u13 Z615 13),Z4538,(R u13 Z615 13),(R u13 Z615 13)⟩,⟨(R u14 Z1520 14),(R (R Z5597 u32 32) u96 96),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6634,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3341,(R Z7264 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z864,Z4993,Z864,Z864⟩,⟨(R u4 Z1837 4),Z5731,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6794,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3635,(R Z7509 u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3880,Z7723,(R u68 Z172 68)⟩,⟨Z1123,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1123,Z1123⟩,⟨(R u121 Z2126 121),Z6126,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),(R Z6989 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4352 u91 91) u115 115),Z7844,(R u65 Z421 65)⟩,⟨Z1305,(R (R Z5483 u91 91) u115 115),Z1305,Z1305⟩,⟨(R u112 Z2287 112),Z6442,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7148,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4674 u115 115),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1572,(R (R (R Z5627 u32 32) u96 96) u115 115),Z1572,Z1572⟩,⟨Z2611,(R Z6688 u64 64),Z2611,Z2611⟩,⟨Z3422,Z7425,Z3422,Z3422⟩⟩,⟨⟨Z938,Z5027,Z938,Z938⟩,⟨(R u117 Z1909 117),(R Z5808 u115 115),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2780 117),Z6835,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3691,Z7567,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,Z7633,(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,(R Z5865 u115 115),Z1959,Z1959⟩,⟨(R u53 Z2821 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z270,Z4120,(R Z7757 u104 104),Z270⟩,⟨Z1161,(R Z5355 u90 90),Z1161,Z1161⟩,⟨(R u106 Z2187 106),Z6218,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2999,Z7042,Z2999,Z2999⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4450 u32 32) u96 96) u115 115),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1415 u32 32),Z5533,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z6521 u111 111),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3211,(R Z7199 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u13 Z719 13),Z4933,(R u13 Z719 13),(R u13 Z719 13)⟩,⟨(R Z1738 u42 42),Z5654,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2709,Z6736,Z2709,Z2709⟩,⟨Z3531,(R Z7452 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R Z7661 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5214 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1998,Z6010,Z1998,Z1998⟩,⟨Z2900,(R Z6916 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z328,Z4218,(R (R Z7795 u64 64) u111 111),Z328⟩,⟨Z1205,(R Z5414 u90 90),Z1205,Z1205⟩,⟨Z2223,Z6330,Z2223,Z2223⟩,⟨Z3066,(R Z7081 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u68 Z580 68),Z4470,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u77 77),Z5576,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u112 Z2492 112),Z6588,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3295,Z7244,Z3295,Z3295⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4975,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1815 u115 115),Z5705,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2732 53),(R Z6763 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3577,(R Z7483 u111 111),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,(R Z7699 u104 104),(R u68 Z160 68)⟩,⟨Z1105,(R (R Z5245 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2053,Z6074,Z2053,Z2053⟩,⟨(R u57 Z2927 57),(R Z6970 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4306 u90 90),(R Z7827 u111 111),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2267 u48 48),(R Z6398 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3096,Z7128,Z3096,Z3096⟩⟩,⟨⟨(R u14 (R u13 Z656 13) 14),Z4552,(R u14 (R u13 Z656 13) 14),(R u14 (R u13 Z656 13) 14)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5604 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2576,(R Z6650 u64 64),Z2576,Z2576⟩,⟨Z3355,(R (R Z7280 u104 104) u111 111),Z3355,Z3355⟩⟩,⟨⟨Z885,Z5000,Z885,Z885⟩,⟨(R u68 Z1854 68),(R Z5746 u115 115),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z6800 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3644,Z7518,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3884,Z7728,(R u1 Z176 1)⟩,⟨Z1127,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1127,Z1127⟩,⟨(R u106 Z2167 106),(R Z6146 u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2943 121),Z6997,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4368 u91 91),(R (R Z7850 u64 64) u111 111),(R Z436 u77 77)⟩,⟨Z1343,(R Z5507 u91 91),Z1343,Z1343⟩,⟨Z2316,Z6450,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7160 u104 104) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4683,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1599,(R (R Z5631 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2639,(R Z6698 u64 64),Z2639,Z2639⟩,⟨Z3428,(R Z7431 u111 111),Z3428,Z3428⟩⟩,⟨⟨(R Z966 u115 115),Z5033,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u117 Z1917 117),Z5816,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),Z6843,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3716,Z7579,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3778,Z7641,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1971 u104 104),Z5903,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2836 117),Z6891,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4137 u32 32) u96 96),(R Z7762 u64 64),(R Z280 u78 78)⟩,⟨Z1169,(R Z5388 u90 90),Z1169,Z1169⟩,⟨Z2191,Z6226,Z2191,Z2191⟩,⟨(R u57 Z3003 57),(R Z7050 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4456 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5541,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2412,(R Z6532 u64 64),Z2412,Z2412⟩,⟨(R Z3235 u64 64),Z7220,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z724,(R (R (R Z4953 u32 32) u91 91) u96 96),Z724,Z724⟩,⟨(R u106 Z1755 106),Z5659,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2715 u115 115),Z6740,(R Z2715 u115 115),(R Z2715 u115 115)⟩,⟨Z3540,(R Z7460 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R Z7674 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z5224,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6022,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2908 u104 104),Z6937,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z333,Z4242,(R Z7803 u104 104),Z333⟩,⟨Z1211,(R Z5422 u91 91),Z1211,Z1211⟩,⟨(R Z2236 u111 111),(R Z6340 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3075 u64 64),(R Z7106 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4490,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1506 14),(R (R Z5587 u32 32) u96 96),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6602,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u112 Z3302 112),Z7250,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4982 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z5721,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6783,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3591,(R (R Z7487 u64 64) u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R Z7712 u104 104),(R u68 Z164 68)⟩,⟨Z1113,Z5264,Z1113,Z1113⟩,⟨(R u57 Z2095 57),Z6086,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R Z6976 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4326 u91 91),(R (R Z7834 u104 104) u111 111),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R Z5455 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2271 106),Z6410,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3100,(R Z7134 u111 111),Z3100,Z3100⟩⟩,⟨⟨(R u14 (R u13 Z660 13) 14),Z4610,(R u14 (R u13 Z660 13) 14),(R u14 (R u13 Z660 13) 14)⟩,⟨Z1564,(R (R Z5617 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2585,(R (R Z6662 u104 104) u111 111),Z2585,Z2585⟩,⟨Z3382,(R Z7289 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z911 u90 90),(R Z5007 u115 115),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1871,Z5792,Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6821,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3671,(R Z7528 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4070 u32 32) u96 96),Z7737,(R u65 Z207 65)⟩,⟨Z1131,(R Z5337 u90 90),Z1131,Z1131⟩,⟨(R u106 Z2175 106),Z6162,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2947 57),(R Z7008 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4421 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1353,(R (R Z5513 u32 32) u96 96),Z1353,Z1353⟩,⟨(R Z2346 u77 77),Z6477,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3180 u64 64),(R Z7167 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u13 Z707 13),(R Z4694 u115 115),(R u13 Z707 13),(R u13 Z707 13)⟩,⟨(R Z1603 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2671,(R (R Z6708 u64 64) u111 111),Z2671,Z2671⟩,⟨Z3469,(R Z7438 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z970,(R Z5048 u115 115),Z970,Z970⟩,⟨Z1931,(R Z5828 u115 115),Z1931,Z1931⟩,⟨(R u117 Z2788 117),(R Z6847 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3725,Z7586,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R Z7604 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R (R Z5060 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1940,Z5837,Z1940,Z1940⟩,⟨(R u53 Z2808 53),(R Z6870 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z228,Z4088,Z7744,Z228⟩,⟨Z1141,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1141,Z1141⟩,⟨(R u106 Z2180 106),Z6190,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2955 57),(R (R Z7026 u64 64) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z514,(R (R Z4434 u32 32) u96 96),Z514,Z514⟩,⟨Z1367,(R (R Z5519 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u14 Z2358 14),Z6493,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3199,Z7189,Z3199,Z3199⟩⟩,⟨⟨Z712,Z4714,Z712,Z712⟩,⟨(R u65 Z1692 65),(R (R (R Z5646 u32 32) u96 96) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,Z6727,Z2683,Z2683⟩,⟨Z3493,Z7444,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R Z7646 u104 104),(R u65 Z34 65)⟩,⟨Z1018,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1018,Z1018⟩,⟨(R Z1976 u104 104),Z5974,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2878,Z6905,Z2878,Z2878⟩⟩,⟨⟨Z302,Z4166,(R (R Z7767 u64 64) u111 111),Z302⟩,⟨Z1179,(R Z5404 u90 90),Z1179,Z1179⟩,⟨Z2198,Z6302,Z2198,Z2198⟩,⟨(R u57 Z3014 57),Z7072,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4462 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,Z5558,Z1469,Z1469⟩,⟨Z2417,Z6554,Z2417,Z2417⟩,⟨Z3255,(R Z7235 u111 111),Z3255,Z3255⟩⟩,⟨⟨Z748,(R Z4963 u91 91),Z748,Z748⟩,⟨Z1787,Z5683,Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z6746,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3563,(R Z7471 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R Z7684 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R (R Z5236 u32 32) u96 96),Z1093,Z1093⟩,⟨(R Z2029 u111 111),Z6042,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2916 57),(R Z6945 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4264 u32 32) u90 90) u96 96),(R Z7814 u64 64),(R u4 Z341 4)⟩,⟨Z1224,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1224,Z1224⟩,⟨(R Z2241 u111 111),Z6354,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3087,(R Z7117 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u14 (R u13 Z603 13) 14),Z4520,(R u14 (R u13 Z603 13) 14),(R u14 (R u13 Z603 13) 14)⟩,⟨(R u14 Z1517 14),(R (R Z5594 u32 32) u96 96),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6626 u64 64),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3331,(R Z7259 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4988 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),Z5728,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),(R Z6790 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3620,Z7501,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R (R Z7720 u104 104) u111 111),(R u68 Z169 68)⟩,⟨Z1119,(R Z5303 u115 115),Z1119,Z1119⟩,⟨(R u121 Z2121 121),Z6114,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),(R Z6986 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),(R Z4340 u91 91),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u13 (R u1 Z392 1) 13)⟩,⟨Z1300,(R (R Z5476 u91 91) u115 115),Z1300,Z1300⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6426 u104 104),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3105,Z7143,Z3105,Z3105⟩⟩,⟨⟨(R u14 Z665 14),Z4634,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1569,(R (R Z5623 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2608,(R Z6678 u111 111),Z2608,Z2608⟩,⟨Z3413,Z7400,Z3413,Z3413⟩⟩,⟨⟨Z917,Z5021,Z917,Z917⟩,⟨(R u117 Z1903 117),Z5803,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),Z6829,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3686,(R Z7558 u111 111),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7629 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R Z5102 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,Z5859,Z1948,Z1948⟩,⟨(R u53 Z2818 53),(R Z6878 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z251,Z4110,Z7750,Z251⟩,⟨Z1155,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1155,Z1155⟩,⟨(R u106 Z2184 106),Z6206,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2977 121),(R Z7033 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z532,(R (R Z4445 u32 32) u96 96),Z532,Z532⟩,⟨Z1398,Z5528,Z1398,Z1398⟩,⟨(R u112 Z2377 112),Z6514,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3207,Z7193,Z3207,Z3207⟩⟩,⟨⟨(R u13 Z716 13),Z4920,(R u13 Z716 13),(R u13 Z716 13)⟩,⟨(R Z1734 u42 42),(R (R Z5650 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2704,Z6733,Z2704,Z2704⟩,⟨Z3505,Z7449,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3792,Z7650,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5205 u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1986,Z5998,Z1986,Z1986⟩,⟨Z2890,Z6910,Z2890,Z2890⟩⟩,⟨⟨Z317,(R Z4190 u90 90),(R Z7791 u111 111),Z317⟩,⟨Z1186,(R (R Z5410 u90 90) u115 115),Z1186,Z1186⟩,⟨Z2212,Z6318,Z2212,Z2212⟩,⟨(R u121 Z3037 121),Z7078,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4466 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1484,Z5565,Z1484,Z1484⟩,⟨Z2421,(R Z6566 u64 64),Z2421,Z2421⟩,⟨(R Z3261 u111 111),Z7241,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z756 u111 111),Z4968,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1802,Z5695,Z1802,Z1802⟩,⟨(R u53 Z2728 53),Z6755,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3570,(R Z7477 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3841,Z7693,(R u4 Z156 4)⟩,⟨Z1101,(R (R (R Z5242 u32 32) u96 96) u115 115),Z1101,Z1101⟩,⟨Z2042,Z6062,Z2042,Z2042⟩,⟨(R u57 Z2921 57),(R Z6965 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4290 u90 90),(R Z7821 u104 104),(R u4 Z351 4)⟩,⟨(R Z1233 u96 96),(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6386,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3093,Z7124,Z3093,Z3093⟩⟩,⟨⟨(R u14 (R u13 Z653 13) 14),Z4542,(R u14 (R u13 Z653 13) 14),(R u14 (R u13 Z653 13) 14)⟩,⟨Z1535,(R (R Z5599 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6638,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R Z7271 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z873,Z4994,Z873,Z873⟩,⟨(R u4 Z1838 4),Z5739,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z6795,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3639,Z7510,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3881,(R Z7724 u111 111),(R u68 Z173 68)⟩,⟨Z1124,(R (R Z5318 u90 90) u91 91),Z1124,Z1124⟩,⟨(R u121 Z2128 121),Z6130,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),(R Z6991 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4354 u91 91),(R Z7846 u111 111),(R u65 Z422 65)⟩,⟨Z1310,(R Z5487 u91 91),Z1310,Z1310⟩,⟨Z2295,(R Z6446 u64 64),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7155 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4678,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1593,(R (R Z5628 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2623,(R Z6690 u111 111),Z2623,Z2623⟩,⟨Z3424,Z7427,Z3424,Z3424⟩⟩,⟨⟨Z940,Z5028,Z940,Z940⟩,⟨(R u117 Z1911 117),Z5811,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2781 117),(R Z6836 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3692,Z7568,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7637 u104 104),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,(R Z5866 u115 115),Z1968,Z1968⟩,⟨(R u53 Z2822 53),(R Z6883 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4122,(R (R Z7758 u64 64) u104 104),(R Z275 u78 78)⟩,⟨Z1163,(R Z5369 u90 90),Z1163,Z1163⟩,⟨(R u106 Z2188 106),(R Z6221 u111 111),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3000 57),Z7043,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4453 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z5534,(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z6522 u111 111),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R Z3232 u64 64),Z7200,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u13 Z720 13),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u13 Z720 13),(R u13 Z720 13)⟩,⟨(R u106 Z1743 106),Z5655,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2710,Z6737,Z2710,Z2710⟩,⟨Z3534,(R Z7455 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,Z7663,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5219 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2003,Z6014,Z2003,Z2003⟩,⟨Z2903,Z6934,Z2903,Z2903⟩⟩,⟨⟨Z329,Z4222,(R Z7796 u64 64),Z329⟩,⟨(R Z1207 u32 32),(R Z5415 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,Z6334,Z2224,Z2224⟩,⟨Z3072,Z7085,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z581 68),Z4478,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1498 u77 77),Z5582,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u112 Z2493 112),(R Z6592 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u112 Z3296 112),(R Z7245 u111 111),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u112 Z791 112),Z4977,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1816 u115 115),Z5717,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u53 Z2735 53),Z6780,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3579,Z7484,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,Z7701,(R u68 Z161 68)⟩,⟨Z1107,(R (R Z5246 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z2055 u48 48),(R Z6077 u104 104),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2928 57),Z6971,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7829 u64 64),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6400 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3097,(R Z7131 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u14 (R u13 Z657 13) 14),Z4590,(R u14 (R u13 Z657 13) 14),(R u14 (R u13 Z657 13) 14)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5605 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2581,(R Z6652 u64 64),Z2581,Z2581⟩,⟨Z3357,(R (R Z7282 u64 64) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z887,Z5001,Z887,Z887⟩,⟨(R u68 Z1859 68),Z5748,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z6803 u111 111),Z2753,Z2753⟩,⟨Z3645,(R Z7519 u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),Z3886,(R Z7729 u64 64),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1128,(R Z5329 u90 90),Z1128,Z1128⟩,⟨(R u106 Z2169 106),Z6150,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2944 121),Z6999,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z440,(R (R Z4370 u32 32) u96 96),(R Z7851 u64 64),Z440⟩,⟨Z1346,(R (R Z5509 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2342 u111 111),Z6454,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7161 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u14 Z678 14),Z4686,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5638 u32 32) u96 96) u115 115),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2666,(R Z6700 u64 64),Z2666,Z2666⟩,⟨Z3430,Z7432,Z3430,Z3430⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z5034,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1919,Z5824,Z1919,Z1919⟩,⟨(R u117 Z2785 117),Z6844,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3719,Z7580,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3780,(R Z7642 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1972 u104 104),(R Z5950 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2846 117),Z6897,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z281,(R (R Z4138 u32 32) u96 96),(R Z7763 u111 111),Z281⟩,⟨Z1172,(R (R Z5392 u90 90) u115 115),Z1172,Z1172⟩,⟨Z2193,(R Z6230 u64 64),Z2193,Z2193⟩,⟨(R u57 Z3010 57),(R Z7052 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4457 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5551,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2413,Z6534,Z2413,Z2413⟩,⟨Z3237,(R Z7221 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z725,(R Z4955 u91 91),Z725,Z725⟩,⟨Z1761,Z5660,Z1761,Z1761⟩,⟨(R Z2716 u115 115),(R Z6742 u104 104),(R Z2716 u115 115),(R Z2716 u115 115)⟩,⟨Z3545,Z7461,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R (R Z7677 u64 64) u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z5231,Z1076,Z1076⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6026 u64 64),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2909 u104 104),Z6939,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z334,Z4250,(R Z7806 u104 104),Z334⟩,⟨Z1212,(R Z5427 u91 91),Z1212,Z1212⟩,⟨(R Z2237 u111 111),Z6342,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3076,Z7108,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z589 68),(R Z4494 u115 115),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,(R (R Z5589 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6606 u104 104),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u112 Z3304 112),(R Z7251 u104 104),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z833,(R (R Z4983 u32 32) u96 96),Z833,Z833⟩,⟨(R u4 Z1825 4),Z5722,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),Z6784,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3593,(R Z7488 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,Z7713,(R u68 Z165 68)⟩,⟨Z1114,Z5277,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6090 u111 111),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2932 121),(R Z6979 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4328 u91 91),(R Z7835 u104 104),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z5460 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2274 112),Z6414,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3101,Z7135,Z3101,Z3101⟩⟩,⟨⟨(R u14 (R u13 Z661 13) 14),Z4614,(R u14 (R u13 Z661 13) 14),(R u14 (R u13 Z661 13) 14)⟩,⟨Z1565,(R (R Z5619 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2598,(R Z6666 u104 104),Z2598,Z2598⟩,⟨Z3384,(R Z7290 u111 111),Z3384,Z3384⟩⟩,⟨⟨Z913,Z5008,Z913,Z913⟩,⟨(R u53 Z1874 53),Z5793,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z6823 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3675,(R Z7530 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4071 u32 32) u96 96),(R Z7738 u111 111),(R u65 Z208 65)⟩,⟨Z1132,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1132,Z1132⟩,⟨(R u106 Z2176 106),(R Z6166 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2948 57),(R Z7015 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4422 u32 32) u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1358,(R (R Z5515 u32 32) u96 96),Z1358,Z1358⟩,⟨(R (R Z2347 u77 77) u111 111),Z6478,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R Z3181 u64 64),Z7168,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u13 Z708 13),(R Z4697 u115 115),(R u13 Z708 13),(R u13 Z708 13)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5642 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2672,(R Z6710 u64 64),Z2672,Z2672⟩,⟨Z3471,Z7439,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z973 4),Z5052,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1933,(R Z5829 u115 115),Z1933,Z1933⟩,⟨(R u117 Z2789 117),Z6852,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3726,Z7588,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7617 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1942,(R Z5854 u115 115),Z1942,Z1942⟩,⟨(R u53 Z2809 53),(R (R Z6873 u64 64) u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z242 14),Z4090,(R Z7745 u111 111),(R u14 Z242 14)⟩,⟨Z1146,(R (R (R (R Z5347 u32 32) u90 90) u96 96) u115 115),Z1146,Z1146⟩,⟨(R u106 Z2181 106),Z6194,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2973 121),(R Z7028 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z515,(R (R Z4435 u32 32) u96 96),Z515,Z515⟩,⟨Z1394,(R (R Z5520 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u14 Z2368 14),Z6494,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3200,Z7190,Z3200,Z3200⟩⟩,⟨⟨Z713,Z4722,Z713,Z713⟩,⟨(R u65 Z1698 65),(R (R Z5647 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,(R Z6728 u111 111),Z2684,Z2684⟩,⟨Z3495,Z7446,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3787,Z7647,Z35⟩,⟨Z1023,(R Z5196 u90 90),Z1023,Z1023⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨(R Z2880 u64 64),Z6906,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z303,(R Z4170 u115 115),(R Z7768 u64 64),Z303⟩,⟨Z1180,(R Z5405 u90 90),Z1180,Z1180⟩,⟨Z2204,Z6306,Z2204,Z2204⟩,⟨(R u57 Z3015 57),Z7073,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4463 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1474,Z5562,Z1474,Z1474⟩,⟨Z2418,(R Z6558 u111 111),Z2418,Z2418⟩,⟨(R Z3258 u111 111),(R Z7237 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R Z4965 u91 91),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1788,Z5684,Z1788,Z1788⟩,⟨(R u53 Z2724 53),(R Z6747 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3564,(R Z7474 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R (R Z7686 u64 64) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1097,(R (R Z5238 u32 32) u96 96),Z1097,Z1097⟩,⟨Z2033,Z6050,Z2033,Z2033⟩,⟨(R u57 Z2917 57),(R Z6958 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4266 u90 90),(R (R Z7816 u64 64) u111 111),(R u4 Z345 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2242,Z6358,Z2242,Z2242⟩,⟨Z3088,Z7118,Z3088,Z3088⟩⟩,⟨⟨(R u14 (R u13 Z606 13) 14),Z4529,(R u14 (R u13 Z606 13) 14),(R u14 (R u13 Z606 13) 14)⟩,⟨Z1518,(R (R Z5595 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6628 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3335,Z7261,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4989 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),Z5729,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6791,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3632,Z7502,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R Z7721 u104 104),(R u68 Z170 68)⟩,⟨Z1120,Z5311,Z1120,Z1120⟩,⟨(R u121 Z2123 121),Z6118,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z6987,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R Z4346 u91 91),(R (R Z7842 u64 64) u104 104),(R u13 (R u1 Z398 1) 13)⟩,⟨Z1301,(R Z5478 u91 91),Z1301,Z1301⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6430,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4638,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1570,(R (R Z5624 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2609,Z6682,Z2609,Z2609⟩,⟨Z3417,Z7423,Z3417,Z3417⟩⟩,⟨⟨Z930,Z5025,Z930,Z930⟩,⟨(R u117 Z1905 117),Z5804,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2762 53),(R Z6833 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3689,(R Z7563 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R (R Z7631 u64 64) u111 111),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z5115 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1949,Z5860,Z1949,Z1949⟩,⟨(R u53 Z2819 53),Z6879,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z257,Z4112,(R Z7751 u111 111),Z257⟩,⟨Z1158,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1158,Z1158⟩,⟨(R u106 Z2185 106),(R Z6210 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7035 u64 64) u111 111),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4446 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1403,Z5529,Z1403,Z1403⟩,⟨(R u106 Z2379 106),Z6517,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3208,(R Z7196 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u13 Z717 13),(R (R Z4924 u32 32) u96 96),(R u13 Z717 13),(R u13 Z717 13)⟩,⟨Z1735,(R (R Z5651 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2705,Z6734,Z2705,Z2705⟩,⟨Z3527,(R Z7450 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3799,(R Z7651 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1990,Z6002,Z1990,Z1990⟩,⟨Z2894,Z6913,Z2894,Z2894⟩⟩,⟨⟨Z322,(R (R Z4202 u32 32) u96 96),Z7792,Z322⟩,⟨Z1189,(R Z5412 u90 90),Z1189,Z1189⟩,⟨Z2215,Z6322,Z2215,Z2215⟩,⟨(R (R Z3050 u91 91) u115 115),(R Z7079 u111 111),(R (R Z3050 u91 91) u115 115),(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4467 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1495,Z5573,Z1495,Z1495⟩,⟨(R Z2423 u48 48),(R Z6568 u64 64),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨(R Z3263 u111 111),(R Z7242 u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4970,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1813,(R Z5698 u115 115),Z1813,Z1813⟩,⟨(R u53 Z2729 53),Z6760,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3574,(R (R Z7478 u64 64) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,(R Z7694 u111 111),(R u4 Z158 4)⟩,⟨Z1102,(R (R Z5243 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2046,Z6066,Z2046,Z2046⟩,⟨(R u57 Z2922 57),Z6966,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4302 u90 90),(R (R Z7822 u64 64) u104 104),(R u4 Z352 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6390 u111 111),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3094,(R Z7125 u111 111),Z3094,Z3094⟩⟩,⟨⟨(R u14 (R u13 Z654 13) 14),Z4549,(R u14 (R u13 Z654 13) 14),(R u14 (R u13 Z654 13) 14)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5600 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6642 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,(R Z7272 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z879,Z4998,Z879,Z879⟩,⟨(R u68 Z1848 68),(R Z5743 u115 115),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z6796,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3641,(R Z7511 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3882,(R Z7726 u64 64),(R u68 Z174 68)⟩,⟨Z1125,(R (R Z5323 u90 90) u91 91),Z1125,Z1125⟩,⟨(R u106 Z2164 106),Z6138,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),Z6992,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4358 u91 91),(R (R Z7847 u64 64) u111 111),(R u65 Z427 65)⟩,⟨Z1311,(R Z5497 u91 91),Z1311,Z1311⟩,⟨(R u13 Z2299 13),(R Z6448 u64 64),(R u13 Z2299 13),(R u13 Z2299 13)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7157 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z670 14),Z4681,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1594,(R (R Z5629 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2634,(R Z6692 u111 111),Z2634,Z2634⟩,⟨Z3425,(R Z7428 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z942,(R Z5031 u115 115),Z942,Z942⟩,⟨(R u117 Z1913 117),Z5813,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2782 117),(R Z6838 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3694,Z7576,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,Z7639,(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1969,(R Z5867 u115 115),Z1969,Z1969⟩,⟨(R u117 Z2834 117),Z6886,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4126 u90 90),Z7759,(R Z276 u78 78)⟩,⟨Z1164,(R Z5370 u90 90),Z1164,Z1164⟩,⟨Z2189,(R Z6222 u111 111),Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R Z7047 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4454 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),Z5538,(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R u112 Z2388 112),Z6526,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3233 u64 64),(R Z7201 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u13 Z721 13),(R Z4940 u90 90),(R u13 Z721 13),(R u13 Z721 13)⟩,⟨(R u106 Z1746 106),Z5657,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2713 u115 115),Z6738,(R Z2713 u115 115),(R Z2713 u115 115)⟩,⟨Z3536,(R Z7458 u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R Z7666 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5220 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2016,Z6016,Z2016,Z2016⟩,⟨(R Z2906 u104 104),Z6935,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z330,Z4230,(R Z7797 u104 104),Z330⟩,⟨(R Z1208 u32 32),(R Z5416 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2230,Z6336,Z2230,Z2230⟩,⟨(R Z3073 u64 64),Z7087,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4482,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1499 u77 77),Z5584,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u112 Z2496 112),Z6594,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u112 Z3298 112),(R Z7247 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z4979 u32 32) u96 96),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1817 u115 115),Z5719,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u53 Z2736 53),Z6781,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3586,(R Z7485 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,(R Z7704 u64 64),(R u68 Z162 68)⟩,⟨Z1108,Z5247,Z1108,Z1108⟩,⟨(R Z2056 u48 48),(R Z6078 u104 104),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2929 57),Z6972,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R Z7831 u64 64) u111 111),(R u68 Z366 68)⟩,⟨(R u57 Z1244 57),(R Z5446 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6402,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3098,Z7132,Z3098,Z3098⟩⟩,⟨⟨(R u14 (R u13 Z658 13) 14),Z4598,(R u14 (R u13 Z658 13) 14),(R u14 (R u13 Z658 13) 14)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5606 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2582,(R Z6654 u104 104),Z2582,Z2582⟩,⟨Z3359,(R Z7286 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z897,Z5003,Z897,Z897⟩,⟨(R u68 Z1860 68),Z5751,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z6819,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3647,Z7520,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z186 1) 13),Z3943,(R (R Z7731 u64 64) u111 111),(R u13 (R u1 Z186 1) 13)⟩,⟨Z1129,(R Z5331 u90 90),Z1129,Z1129⟩,⟨(R u106 Z2173 106),Z6154,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2945 121),(R Z7000 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4372 u32 32) u96 96),(R (R Z7852 u64 64) u111 111),(R u14 Z446 14)⟩,⟨Z1347,(R (R Z5510 u32 32) u96 96),Z1347,Z1347⟩,⟨(R (R Z2344 u77 77) u111 111),Z6456,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3158,(R (R Z7162 u64 64) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z705,Z4690,Z705,Z705⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5639 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2667,(R Z6702 u111 111),Z2667,Z2667⟩,⟨Z3452,(R Z7433 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),Z5035,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1924,Z5825,Z1924,Z1924⟩,⟨(R u117 Z2786 117),(R Z6845 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3721,(R Z7582 u104 104),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,Z7643,(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5134,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1973 u104 104),Z5958,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2847 117),(R Z6898 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z290,Z4142,Z7764,Z290⟩,⟨Z1176,(R Z5394 u90 90),Z1176,Z1176⟩,⟨Z2194,(R Z6232 u64 64),Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z7069,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4458 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5553,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2414,Z6542,Z2414,Z2414⟩,⟨Z3242,Z7223,Z3242,Z3242⟩⟩,⟨⟨Z736,(R Z4957 u91 91),Z736,Z736⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R Z2717 u115 115),Z6743,(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3547,(R Z7462 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R Z7681 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,Z5232,Z1087,Z1087⟩,⟨(R Z2026 u104 104),(R Z6028 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2910 u104 104),(R Z6940 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4254 u90 90) u91 91),(R (R Z7807 u64 64) u104 104),(R u4 Z335 4)⟩,⟨Z1215,(R Z5428 u91 91),Z1215,Z1215⟩,⟨(R Z2238 u111 111),(R Z6346 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3083,Z7109,Z3083,Z3083⟩⟩,⟨⟨(R u68 Z590 68),Z4498,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1508 14),(R (R Z5590 u32 32) u96 96),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6610,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u112 Z3307 112),Z7253,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4985 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z5723,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z6787 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3594,Z7490,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R Z7715 u111 111),(R u68 Z166 68)⟩,⟨Z1116,Z5282,Z1116,Z1116⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6098 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2933 121),(R Z6981 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4334 u91 91),(R (R Z7837 u104 104) u111 111),(R Z384 u104 104)⟩,⟨(R u121 Z1280 121),(R Z5461 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2276,Z6418,Z2276,Z2276⟩,⟨Z3102,(R Z7136 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u14 (R u13 Z662 13) 14),Z4618,(R u14 (R u13 Z662 13) 14),(R u14 (R u13 Z662 13) 14)⟩,⟨Z1566,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1566,Z1566⟩,⟨Z2601,(R (R Z6670 u64 64) u104 104),Z2601,Z2601⟩,⟨Z3385,(R (R Z7291 u64 64) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R Z914 u90 90),Z5009,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u53 Z1879 53),Z5794,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z6825,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3677,(R Z7538 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4072 u32 32) u96 96),(R Z7740 u64 64),(R u65 Z213 65)⟩,⟨Z1134,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1134,Z1134⟩,⟨(R u106 Z2177 106),(R Z6168 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2950 57),Z7018,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z493,(R (R Z4425 u32 32) u96 96),Z493,Z493⟩,⟨Z1363,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1363,Z1363⟩,⟨Z2348,(R Z6482 u111 111),Z2348,Z2348⟩,⟨(R Z3182 u64 64),(R Z7169 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u13 Z709 13),(R Z4698 u115 115),(R u13 Z709 13),(R u13 Z709 13)⟩,⟨(R u1 Z1663 1),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,Z6713,Z2673,Z2673⟩,⟨Z3472,Z7440,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z976 4),Z5053,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,(R Z5831 u115 115),Z1935,Z1935⟩,⟨Z2805,(R Z6853 u111 111),Z2805,Z2805⟩,⟨Z3727,Z7593,Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29722 ok29722)
