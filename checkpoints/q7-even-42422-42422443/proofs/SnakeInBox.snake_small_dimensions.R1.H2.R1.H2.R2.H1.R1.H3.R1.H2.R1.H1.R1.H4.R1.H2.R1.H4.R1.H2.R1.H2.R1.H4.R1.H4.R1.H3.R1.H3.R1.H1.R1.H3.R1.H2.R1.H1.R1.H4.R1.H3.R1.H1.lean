import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s36876 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 139647037456468) (lf 15503515811) (lf 15503515811)) (node (lf 118211393167559) (lf 1144027563506171982) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 990873291411587086) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793767374980) (lf 3473749) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 126455514972206) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960662733) (lf 1022418280012775438) (lf 130306960662733) (lf 130306960662733)) (node (lf 1663147) (lf 1044956069761974292) (lf 1663147) (lf 1663147))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 138553095848026) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579089) (lf 1022408385884373028) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 8191183119025716002848) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119857170497674) (lf 94566926155820) (lf 119857170497674) (lf 119857170497674)) (node (lf 9224227824150620029082) (lf 963865983540953134) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350227) (lf 1022435875957178438) (lf 122610379350227) (lf 122610379350227)) (node (lf 1711436586065756268) (lf 8191291214212866113584) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1204363) (lf 3457327) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 125351037239303) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 125351037239380) (lf 5973286981) (lf 5973286981)) (node (lf 1044962122311188646) (lf 990888684574605326) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 113262180548666) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523139599) (lf 1022425976996937748) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484325) (lf 990910675344359446) (lf 16980484325) (lf 16980484325))) (node (node (lf 5704425491) (lf 12080685108) (lf 5704425491) (lf 5704425491)) (node (lf 134702591025301) (lf 139654889193596) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 1022424878693253158) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395718072385586) (lf 8560172043696106668064) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6509830161) (lf 95666572099630) (lf 6509830161) (lf 6509830161)) (node (lf 8523341883) (lf 7600977391653600460852) (lf 8523341883) (lf 8523341883)) (node (lf 14832845004) (lf 1044959923018727518) (lf 14832845004) (lf 14832845004)) (node (lf 14093884496544902529086) (lf 882809993186279486) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 1135032459349426276) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 1035953265466703968) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 8191048004439824875540) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961448974183116652550) (lf 3178857) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 126457528238156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 124809334931478) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735087) (lf 855787293628678170) (lf 8523735087) (lf 8523735087))) (node (node (lf 118207768879251) (lf 1106004) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819259543) (lf 1144008871808499756) (lf 12819259543) (lf 12819259543)) (node (lf 119311441748167) (lf 1022435874480783408) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564565) (lf 120958896865316) (lf 7852564565) (lf 7852564565))) (node (node (lf 1351717) (lf 1144013270325116980) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 9371981916323250487348) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 8191048000041778364428) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326211) (lf 990910678028714046) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598057) (lf 3342663) (lf 598057) (lf 598057)) (node (lf 11068532859376786243596) (lf 119858310889516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388921869) (lf 124807187365900) (lf 44535388921869) (lf 44535388921869)) (node (lf 811051) (lf 990888684977258516) (lf 811051) (lf 811051))) (node (node (lf 5435957263) (lf 3359091) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 15301640276) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434573) (lf 1022439171539320858) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 990882088712699936) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805780631) (lf 15436144742) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 810743596075876398) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348809) (lf 124809066807384) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443580601) (lf 936852088397889584) (lf 16443580601) (lf 16443580601))) (node (node (lf 6641602578041397330052) (lf 1144026464464650316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311491) (lf 1080966172667281466) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401054597152) (lf 855787292689154060) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244303)))) (node (node (node (node (lf 286731) (lf 3211559) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 1026938371710943318) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 9298122896727891165262) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 5903651735997144842254) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812062219) (lf 3424599) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 102266661453876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 1022431474152505358) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 846764700942467094) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 11363716797751741530148) (lf 16107044960) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1080978823360086160) (lf 1022421580024102948) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16174948529) (lf 972880884343177248) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983751221386) (lf 1026915281966759980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399665325) (lf 8855401021365870575662) (lf 103916399665325) (lf 103916399665325)) (node (lf 121510733439131) (lf 1022435876628267088) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711436586065756268) (lf 936852088934760504) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 126450683084807) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 1144040757645852756) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498697) (lf 990906276760911886) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 12483035194) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104534031) (lf 138003474448404) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980484269) (lf 7231844337501482516506) (lf 16980484269) (lf 16980484269))) (node (node (lf 83418980840614172431630340) (lf 12483338298) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 7895990184446622285868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 124809335062566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007219) (lf 8560181050895361425440) (lf 2007219) (lf 2007219))) (node (node (lf 10805772432) (lf 1144009971790233646) (lf 10805772432) (lf 10805772432)) (node (lf 17114325179) (lf 98962489638964) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 5903624713299868942348) (lf 1826911) (lf 1826911)) (node (lf 17114718431) (lf 1044939579771912254) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 1135033558861054054) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 1080990361923141728) (lf 6107521091) (lf 6107521091)) (node (lf 15638241449) (lf 846764700808249364) (lf 15638241449) (lf 15638241449))) (node (node (lf 113809185431691) (lf 3342697) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288719401) (lf 13825114190) (lf 3288719401) (lf 3288719401)) (node (lf 131406606491847) (lf 1022405086678351898) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194319) (lf 990896381961420826) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 14630821978) (lf 1253401) (lf 1253401)) (node (lf 101167016493206) (lf 9371909854331165917228) (lf 101167016493206) (lf 101167016493206)) (node (lf 119311441649815) (lf 124807187726392) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 990896382766727206) (lf 2007269) (lf 2007269))) (node (node (lf 55528894308389) (lf 963872583764852794) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 8855355991966666555450) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530088654) (lf 7674566187574735667212) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3547567) (lf 999920076709412932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3490125) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 131952938975276) (lf 103915460059301) (lf 103915460059301)) (node (lf 12248998395249496195084) (lf 1022435872064864268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941731) (lf 972880883537870868) (lf 1941731) (lf 1941731))) (node (node (lf 3288604689) (lf 3539315) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026295952) (lf 17046683732) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62128917192781) (lf 1022413883174158368) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 6789194540624220913696) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393365) (lf 16912523388) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957909034) (lf 9297969756748374245422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691760790363645214744) (lf 1022424880303865918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1777849) (lf 1044938479454978096) (lf 1777849) (lf 1777849))) (node (node (lf 8412526040113757855876) (lf 1026933973664432206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026930679425286276) (lf 8412643151291691417676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 999902480765272076) (lf 1876195) (lf 1876195)) (lf 3277077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1144031962022789206) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 1080977167783559246) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 6493974567954688507918) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 117659824472116) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 1044959917650018318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 846773497035620374) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 139646903238663) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 131956697071716) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107603027) (lf 1022435873675477028) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7305766425083811184672) (lf 958547) (lf 958547))) (node (node (lf 2214764557) (lf 1135001673023848492) (lf 2214764557) (lf 2214764557)) (node (lf 103916332548268) (lf 1135002771931267118) (lf 103916332548268) (lf 103916332548268)) (node (lf 120410684874907) (lf 1044959922079203408) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980484317) (lf 7674701319752812838968) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 106501) (lf 3309881) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 138547391594592) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1026938369496318038) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227497) (lf 5903633724897170210836) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112711552868493) (lf 3375461) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904783) (lf 138550948364346) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300615) (lf 1022408384944848918) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 8191075029336124031002) (lf 7584211047) (lf 7584211047))) (node (node (lf 810731505810817156) (lf 13691314252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 9371729710346070769708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775720983) (lf 1022418282294476848) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 999920074293493792) (lf 1859795) (lf 1859795))) (node (node (lf 10805772432) (lf 98964972666932) (lf 10805772432) (lf 10805772432)) (node (lf 4228325425) (lf 8412679166894570913844) (lf 4228325425) (lf 4228325425)) (node (lf 53332690001999) (lf 990873291277369356) (lf 53332690001999) (lf 53332690001999)) (node (lf 2089213) (lf 972891881338503248) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1630343) (lf 3260741) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 1144046255673950320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 1022395190134030348) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 7969714097152671875092) (lf 909421) (lf 909421))) (node (node (lf 927820697673220230) (lf 3285391) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703057) (lf 125358150811726) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 1022418280818081818) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 990910675612794906) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 1089632) (lf 5972893719) (lf 5972893719)) (node (lf 3825639465) (lf 1080958476085887020) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 124809335210040) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 7674674293757002055728) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274414891845003001860) (lf 1135009369605242938) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 102261024522298) (lf 1613893) (lf 1613893)) (node (lf 139652943757518) (lf 6493992581253686394892) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227913) (lf 999920076843630662) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384581) (lf 3178833) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 102266258800686) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1044959917515800588) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958115) (lf 990896381558767636) (lf 1958115) (lf 1958115))) (node (node (lf 10805715087) (lf 3219847) (lf 10805715087) (lf 10805715087)) (node (lf 1482931) (lf 126458199326806) (lf 1482931) (lf 1482931)) (node (lf 101553901283135817486237712) (lf 1022424878290599968) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074449) (lf 7969786161343779700768) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14564139161) (lf 17046741118) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559987) (lf 918829987938271278) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384921) (lf 1044959920871243838) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 8191210149419573297200) (lf 1040507) (lf 1040507))) (node (node (lf 88859811084653856798556166) (lf 117656670355540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151012419) (lf 981896875395989580) (lf 56630151012419) (lf 56630151012419)) (node (lf 1876069) (lf 8191246158425383026700) (lf 1876069) (lf 1876069)) (lf 3227927)))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 1080983766262743130) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 9372026966613175435342) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 8191075022739054264334) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 131953475846196) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 1022413882368851988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 999902481436360726) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 11543830572) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1044959919126413348) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 8191210140623480274976) (lf 974899) (lf 974899))) (node (node (lf 156132798791692) (lf 918829990421299246) (lf 156132798791692) (lf 156132798791692)) (node (lf 1135011022429913260) (lf 9298194936729743179822) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9224362949183415074970) (lf 1044959922616074328) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 8560145035292481929272) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3473723) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 139647037456480) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 9298194958719975735382) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404901) (lf 6493947549655459119124) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 918828891447050372) (lf 3539301) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 117661435084876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967751) (lf 1022424877619511318) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735143) (lf 990883187821690906) (lf 8523735143) (lf 8523735143))) (node (node (lf 1252013892092182534) (lf 13825531982) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308711) (lf 9298077842039919706156) (lf 12819308711) (lf 12819308711)) (node (lf 103366625961301253300994070) (lf 1022421580829409328) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 7231916400593078714404) (lf 2007157) (lf 2007157))) (node (node (lf 11476967587) (lf 1026919680013271092) (lf 11476967587) (lf 11476967587)) (node (lf 175926021652528) (lf 1035926877187604532) (lf 175926021652528) (lf 175926021652528)) (node (lf 69825364451415) (lf 6493947545257412608012) (lf 69825364451415) (lf 69825364451415)) (node (lf 17047716080) (lf 999917877149286488) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 335889) (lf 3211591) (lf 335889) (lf 335889)) (node (lf 11068262641749675245580) (lf 102266124582956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893197963) (lf 1022407284762116108) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 846766899831537684) (lf 909411) (lf 909411))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 139651802185806) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125265038) (lf 1022431474957811738) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762097385646) (lf 6493992592248802672672) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825475609) (lf 15301927012) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 9371981911925203976236) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962077846) (lf 124807321976894) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2007273) (lf 8560118009296671146032) (lf 2007273) (lf 2007273))) (node (node (lf 99517413531813) (lf 112159112298572) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 981886979791339578) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 846773496364531724) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 1044956073788506192) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646737) (lf 3342673) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 117659421818926) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 1022405085873045518) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859787) (lf 8191246162823429537812) (lf 1859787) (lf 1859787))) (node (node (lf 11879456909) (lf 3441021) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 14630518874) (lf 1532083) (lf 1532083)) (node (lf 114912858316945) (lf 124809335013408) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175177961) (lf 846777895753285664) (lf 16175177961) (lf 16175177961))) (node (node (lf 50031738707987) (lf 810742499852582956) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399583387) (lf 927837187193028654) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844703002650) (lf 124809335308356) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089211) (lf 990900781484392496) (lf 2089211) (lf 2089211))) (node (node (lf 11745435815) (lf 126452763508820) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821732469624815622) (lf 1135019264605683788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 1044956069225103372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391773))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 117654187327493) (lf 15503581351) (lf 15503581351)) (node (lf 118211393151171) (lf 963883576398102606) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229124) (lf 5903633721598635327502) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 131953073193006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 124807187382286) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023323630321834) (lf 5903651740395191353366) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118984) (lf 1022413883442593828) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175145169) (lf 8560118000500578123808) (lf 16175145169) (lf 16175145169))) (node (node (lf 119859250946194) (lf 963864887183458348) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227824150619963546) (lf 1026916379263664174) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350219) (lf 124809335324742) (lf 122610379350219) (lf 122610379350219)) (node (lf 1711436586065756268) (lf 990910677089189936) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 125353386082400) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 131948912312404) (lf 7047028805) (lf 7047028805)) (node (lf 1071983720075411622) (lf 936852086116188174) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3020038157) (lf 3277151) (lf 3020038157) (lf 3020038157)) (node (lf 97318524510351) (lf 12482936890) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 1022431474555158548) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676941) (lf 6493974574551758274586) (lf 15906676941) (lf 15906676941))) (node (node (lf 5704458261) (lf 12080021511) (lf 5704458261) (lf 5704458261)) (node (lf 103915996881045) (lf 6641611587432091074604) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1022425978204897318) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 7674737335355692335136) (lf 2056437) (lf 2056437))) (node (node (lf 794657) (lf 1026916381478387758) (lf 794657) (lf 794657)) (node (lf 8523341871) (lf 918833286473154612) (lf 8523341871) (lf 8523341871)) (node (lf 16913244378) (lf 5903597691702104670220) (lf 16913244378) (lf 16913244378)) (node (lf 14093884496544902398014) (lf 936853188714823742) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 122887) (lf 3408193) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 1144039658604183652) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 1080989262411497568) (lf 5302231115) (lf 5302231115)) (node (lf 15638257833) (lf 6051252713483388846100) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961593089371192508422) (lf 3211625) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1450033) (lf 131955086458956) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 138003474464790) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449731119) (lf 936852086921494554) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429659287) (lf 14362386518) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 8043744281021662281772) (lf 12819161239) (lf 12819161239)) (node (lf 119311441748119) (lf 124809335144496) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 990906278237306916) (lf 7852564533) (lf 7852564533))) (node (node (lf 29140078338083) (lf 918836587491065914) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 9372080995515052818484) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 6493974566855176880140) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 990906280384790596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014184452) (lf 3375437) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 11543511084) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1022424876948422668) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 7969822183543728963604) (lf 614443) (lf 614443))) (node (node (lf 2214731789) (lf 3391859) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 15435874388) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750412361) (lf 1044959918455324698) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 846768000148488224) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393367) (lf 16107217008) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 7896017207143898185774) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 15235514556) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443449529) (lf 972880885416919088) (lf 16443449529) (lf 16443449529))) (node (node (lf 8412490009117514285188) (lf 113258623828046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 1135009369001033786) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 936852085981970444) (lf 1859683) (lf 1859683)) (lf 3260687)))) (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 1026938371845161046) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 981897974907617358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 6125012664882062114830) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5033385995) (lf 3473751) (lf 5033385995) (lf 5033385995)) (node (lf 8707709974640019669132) (lf 112162266251316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1022435872199081998) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 7010483406417541988374) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 16912449632) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1080978823225868432) (lf 1022424878559035428) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8892402629997261095088) (lf 120958896832544) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214813717) (lf 1035922481221517356) (lf 2214813717) (lf 2214813717)) (node (lf 139100906021045) (lf 9298122879135705120814) (lf 139100906021045) (lf 139100906021045)) (node (lf 121510733373595) (lf 124809335406672) (lf 121510733373595) (lf 121510733373595)) (node (lf 208915598835820) (lf 120958897029176) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 131948912312325) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1144046255204073556) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498665) (lf 990910674807488526) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95117487743115) (lf 3473761) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458762415) (lf 125356808634426) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232104501263) (lf 1022439171136667668) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906480301) (lf 7674566195271317061658) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516071190675) (lf 12482723847) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 8043564137036567134252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 138003474595878) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056419) (lf 990906277968871456) (lf 2056419) (lf 2056419))) (node (node (lf 10805772432) (lf 1144009971924451374) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866543) (lf 1026919677798547508) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034775) (lf 6493920523659648335884) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114718399) (lf 120959433932868) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1171591) (lf 3178821) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 1144040758115811430) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 1135033558256894048) (lf 6107521035) (lf 6107521035)) (node (lf 16175145161) (lf 7010483405318030360596) (lf 16175145161) (lf 16175145161))) (node (node (lf 113811198713999) (lf 3359083) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719377) (lf 117661569302606) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1022407285701640218) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194287) (lf 990899680496353306) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 14630469639) (lf 1677910037) (lf 1677910037)) (node (lf 104465954029718) (lf 981879283209945132) (lf 104465954029718) (lf 104465954029718)) (node (lf 122609976631495) (lf 1022421581366280248) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 990906278371524646) (lf 2007221) (lf 2007221))) (node (node (lf 55528894341157) (lf 102263507648570) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 9371864826031473524794) (lf 14161600707) (lf 14161600707)) (node (lf 122610177982670) (lf 7969714092754625363980) (lf 122610177982670) (lf 122610177982670)) (node (lf 3383707) (lf 990906280519008326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646727) (lf 3408207) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 138550008840236) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386380) (lf 124809334849548) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056429) (lf 120958896734228) (lf 2056429) (lf 2056429))) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (node (lf 1080961228892078224) (lf 119861129461846) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192777) (lf 1022418281220735008) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 846773497706709024) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563877013) (lf 16912449543) (lf 14563877013) (lf 14563877013)) (node (lf 11585104751532957909018) (lf 9371756733043346669614) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12691792317210438467608) (lf 1022431477373730878) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 15638143161) (lf 7674701315354766327856) (lf 15638143161) (lf 15638143161))) (node (node (lf 1368103) (lf 1080977169192976462) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 9371873843126332932172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 990896381021896716) (lf 1892579) (lf 1892579)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 119855827910746) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 1135020364117311566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 846764700405596174) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 3293529) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 119858847760436) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 1022401787740766228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 7674674279463350894614) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 11543085061) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995749) (lf 138553766936676) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107619411) (lf 124809335046180) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 7674701306558673305632) (lf 958515) (lf 958515))) (node (node (lf 156132798840852) (lf 1144008872278605868) (lf 156132798840852) (lf 156132798840852)) (node (lf 1135011022429913260) (lf 1144009971320225838) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9224371956933029675210) (lf 124809335472216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980484285) (lf 7969849224932702535736) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 172037) (lf 3359035) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 138547525812320) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 1080981565830070358) (lf 14027399365) (lf 14027399365)) (node (lf 13282128667113555558440) (lf 6789077440436839301140) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774698310208405636) (lf 3391845) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105872015) (lf 139650460008506) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609573945547) (lf 1022413882503069718) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523751535) (lf 6789140494130157486106) (lf 8523751535) (lf 8523751535))) (node (node (lf 98966046916740) (lf 13825064965) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819308723) (lf 8855247897879028072492) (lf 12819308723) (lf 12819308723)) (node (lf 48934106488855) (lf 103365904982064) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 1044956070567280672) (lf 1859763) (lf 1859763))) (node (node (lf 10805772432) (lf 963869285229969460) (lf 10805772432) (lf 10805772432)) (node (lf 4228325409) (lf 981883681256456244) (lf 4228325409) (lf 4228325409)) (node (lf 69825498701911) (lf 8191020978444014092300) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833137) (lf 120960239239248) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 139271) (lf 3293509) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 1144052852743716988) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1022398488668962828) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 990879888884105236) (lf 893027) (lf 893027))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91882494582086001678942224) (lf 126457662455886) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191291231262545068174) (lf 124807187480602) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 999920073890840602) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797333) (lf 786439) (lf 2214797333) (lf 2214797333)) (node (lf 3825639449) (lf 1144008871808598060) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962176198) (lf 138003474743352) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8523800679) (lf 7969822198936891752496) (lf 8523800679) (lf 8523800679))) (node (node (lf 99517413499043) (lf 1144016568860000314) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 1144016568389894202) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 846766899294666764) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260681) (lf 990910679236673616) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646725) (lf 3211601) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 112161863598126) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301387) (lf 1022398488803180558) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056431) (lf 8560145015501272629268) (lf 2056431) (lf 2056431))) (node (node (lf 11879456911) (lf 3375485) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 131955757547606) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298454544) (lf 1022425977802244128) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194321) (lf 990888685782564896) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269787) (lf 17046683655) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 9371864819434403758126) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311374549144) (lf 1022425980218163268) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007707) (lf 8560145030894435418160) (lf 1007707) (lf 1007707))) (node (node (lf 10847144904496058220550) (lf 119855693643860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 1026932871938179148) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 990906276626694156) (lf 57731139018789) (lf 57731139018789)) (lf 3277079)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 1144034161046044762) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 117654187327572) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 990883187016384526) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 3440987) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 138550545711156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 1022418280415428628) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 8191246163922941165590) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 11678031918) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569923) (lf 1022413883576811558) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 7305793446681575456800) (lf 811091) (lf 811091))) (node (node (lf 1318945) (lf 927837189676056622) (lf 1318945) (lf 1318945)) (node (lf 138551150149804) (lf 9371981913024715604014) (lf 138551150149804) (lf 138551150149804)) (node (lf 9224371956382669815962) (lf 124809469722718) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69826975227967) (lf 990906279579484216) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1220741) (lf 3506491) (lf 1220741) (lf 1220741)) (node (lf 3959775267) (lf 1035953267547095140) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 1026940568519573594) (lf 15638077641) (lf 15638077641)) (node (lf 15638257893) (lf 846761402273316884) (lf 15638257893) (lf 15638257893))) (node (node (lf 918828891648401540) (lf 3359079) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781442908838841073806) (lf 119860458373196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 1022425977131155478) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 846773497304055834) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777027746147745798) (lf 688133) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308695) (lf 9371864818334892130348) (lf 12819308695) (lf 12819308695)) (node (lf 103367511432038939215151126) (lf 1022424879364341808) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 990888686051000356) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013838499) (lf 1035926879268028468) (lf 12013838499) (lf 12013838499)) (node (lf 175926021652512) (lf 1080962874132398132) (lf 175926021652512) (lf 175926021652512)) (node (lf 69825364451407) (lf 846761401736445964) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162371) (lf 122060556173406) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598033) (lf 3227975) (lf 598033) (lf 598033)) (node (lf 11068532859376786292772) (lf 113261241024556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698504387) (lf 1022408384273760268) (lf 14698504387) (lf 14698504387)) (node (lf 909387) (lf 990882087907393556) (lf 909387) (lf 909387))) (node (node (lf 1140973581) (lf 3482023) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849705) (lf 14362001492) (lf 132503030849705) (lf 132503030849705)) (node (lf 8781650092016033906830) (lf 1022435873004388378) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 6789140497428692369440) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 15435874309) (lf 5972959257) (lf 5972959257)) (node (lf 1515701) (lf 9298239971626505338924) (lf 1515701) (lf 1515701)) (node (lf 999917328870719638) (lf 124807724630084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007257) (lf 855787295105073200) (lf 2007257) (lf 2007257))) (node (node (lf 125905692598437) (lf 1026932874152804428) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 8855419042361449857082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 7674638245168773726220) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244301) (lf 999920078051590232) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384601) (lf 3375445) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 119858445107246) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 1022407284896333838) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859755) (lf 990906277163565076) (lf 1859755) (lf 1859755))) (node (node (lf 14026940557) (lf 3473789) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 125358956118106) (lf 1466531) (lf 1466531)) (node (lf 132505178595529) (lf 138003474546720) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856721) (lf 7674674284960909033504) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120409073868947) (lf 837764097616855084) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 8486430111093989425198) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844702937114) (lf 1022439174357893188) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056411) (lf 8191246178216592326704) (lf 2056411) (lf 2056411))) (node (node (lf 15503532199) (lf 131950321729620) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848774) (lf 1144026463994642508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132901) (lf 5903624714399380570126) (lf 130307766132901) (lf 130307766132901)) (lf 3473693))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 117656670437462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 8412679181188222074958) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229092) (lf 7305586271203111387150) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 138550143057966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1022424877082640398) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 990876590483390486) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 15301640288) (lf 29140480991253) (lf 29140480991253)) (node (lf 941365585509941392) (lf 1022418281489170468) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16175145137) (lf 855787294031331360) (lf 16175145137) (lf 16175145137))) (node (node (lf 119859250946186) (lf 981879285692973100) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224218816401005428890) (lf 1035923578652622894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350171) (lf 138003474858054) (lf 122610379350171) (lf 122610379350171)) (node (lf 208915598884980) (lf 8191327243009885143088) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 1597579) (lf 3375413) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 126450683084805) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 139646433230932) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 990896381156114446) (lf 1908841) (lf 1908841))) (node (node (lf 5167521805) (lf 3318163) (lf 5167521805) (lf 5167521805)) (node (lf 105015240155303) (lf 117660227125306) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 1022435872601735188) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 846764701210902554) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801155093) (lf 12080701492) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 7600842279266732589100) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308436063486623812) (lf 1022431475763118118) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007267) (lf 990900780410650656) (lf 2007267) (lf 2007267))) (node (node (lf 6509830169) (lf 1035923580733145134) (lf 6509830169) (lf 6509830169)) (node (lf 69823216705583) (lf 927840485727911988) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553297944780) (lf 6493893502061884063756) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544365527102) (lf 972881985733853246) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 188423) (lf 3473729) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 1144039658738401380) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 1135032458745249888) (lf 6107537483) (lf 6107537483)) (node (lf 16175145189) (lf 6493974571253223391252) (lf 16175145189) (lf 16175145189))) (node (node (lf 81605370723237347941498886) (lf 3228009) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288719405) (lf 138552156323916) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 1022439171270885398) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 972880883940524058) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429642899) (lf 14362402902) (lf 14429642899) (lf 14429642899)) (node (lf 104465954128038) (lf 963864884700430380) (lf 104465954128038) (lf 104465954128038)) (node (lf 122610110881991) (lf 138003474677808) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 846773498109362214) (lf 7852433461) (lf 7852433461))) (node (node (lf 29140078370853) (lf 927843786745823290) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624713411) (lf 7600977394952135344186) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 846764700271378444) (lf 140202699612367) (lf 140202699612367)) (node (lf 3449251) (lf 8560226106682844512324) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187975) (lf 3440973) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 125355869110316) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 1022425976460066828) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 855787293226024980) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473613) (lf 3424627) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328744) (lf 16107044948) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62128917192783) (lf 1022407286104293408) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 7010510433512864399392) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563877015) (lf 16107233392) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 810743596881182766) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 16846127292) (lf 53332287332377) (lf 53332287332377)) (node (lf 1908953) (lf 120958896963632) (lf 1908953) (lf 1908953))) (node (node (lf 8412526037914533249156) (lf 963883578881130574) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 918844288368394372) (lf 1144016568389992506) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 972880883000999948) (lf 827491) (lf 827491)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3260711) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 1035945570965700694) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 1026933971449806926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7010456380421731205134) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3178841) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 113261777895476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 124809334865934) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194605) (lf 7969714098252183502870) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 17046683744) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728595) (lf 1022425978070679588) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 999902482107449376) (lf 974965) (lf 974965))) (node (node (lf 2214813709) (lf 1080958477495304236) (lf 2214813709) (lf 2214813709)) (node (lf 139100906021037) (lf 8855419035764380090414) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245066907) (lf 138003474939984) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549853) (lf 999902483718062136) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 131950321729632) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 1144052852273938516) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243913) (lf 8191327224318187470862) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112709673787531) (lf 3490145) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221903) (lf 126456320278586) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465414) (lf 1044959918052671508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007367613317292) (lf 7969714100451206758426) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 810731505810817156) (lf 12483354682) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 783720899605282860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1022439172344627238) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 8191291205416773091360) (lf 2056403) (lf 2056403))) (node (node (lf 1319064) (lf 837768495663366196) (lf 1319064) (lf 1319064)) (node (lf 17114325167) (lf 1144013269855010868) (lf 17114325167) (lf 17114325167)) (node (lf 53332690034767) (lf 846758103201513484) (lf 53332690034767) (lf 53332690034767)) (node (lf 17114587327) (lf 972886383780364358) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 1144040757645852679) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 1144040757645852768) (lf 13893214411) (lf 13893214411)) (node (lf 16175145129) (lf 7231844334202947633172) (lf 16175145129) (lf 16175145129))) (node (node (lf 113811198697611) (lf 3391851) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703087) (lf 119860592590926) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 1022408385213284378) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 990900780007997466) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 14630838362) (lf 2214797335) (lf 2214797335)) (node (lf 104465551376534) (lf 8855419034664868462636) (lf 104465551376534) (lf 104465551376534)) (node (lf 122609976631447) (lf 1022424879901212728) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 990910676418101286) (lf 16980549861) (lf 16980549861))) (node (node (lf 88253503491431971867082756) (lf 1026922978548154426) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 927843784262795322) (lf 14161633475) (lf 14161633475)) (node (lf 139652943790294) (lf 990879888347234316) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178761) (lf 8191291226307494019142) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187973) (lf 3440975) (lf 1187973) (lf 1187973)) (node (lf 103915460059277) (lf 139649520484396) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124496039062568972) (lf 138003474382860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941707) (lf 999902481302142996) (lf 1941707) (lf 1941707))) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 14362083414) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 124807187529760) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312604388730732592) (lf 7010555469509138186272) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416458905) (lf 16912539772) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957843482) (lf 7527109347266800336942) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12691792317210304249880) (lf 1022435875420307518) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 134155989614776) (lf 7969849220534656024624) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 56628003282983) (lf 1144027563976278094) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026932878649892996) (lf 1144026463994544204) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 990899679556829196) (lf 1859779) (lf 1859779)) (lf 3162391)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 1026940570734198874) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1144027563506270286) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 7010483402019495477262) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3342681) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 12080382004) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 1022405086275698708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 891816090379272214) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 11543814188) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 139653278580836) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698602707) (lf 138003474579492) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7969849211738563002400) (lf 974947) (lf 974947))) (node (node (lf 156132798840844) (lf 810743599364210734) (lf 156132798840844) (lf 156132798840844)) (node (lf 138551150198964) (lf 9298185929530488422446) (lf 138551150198964) (lf 138551150198964)) (node (lf 9224371956933029675162) (lf 138003475005528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980353213) (lf 990896383974686776) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 303109) (lf 3391803) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 139646903238752) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 8486529212276024311894) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960348811304) (lf 7969669061156398088212) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 918813498284261508) (lf 3424613) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131404458745999) (lf 113263388508236) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 1022418280549646358) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 990882088310046746) (lf 7584211023) (lf 7584211023))) (node (node (lf 98966248267908) (lf 13825515598) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416606375) (lf 837764095133827116) (lf 12416606375) (lf 12416606375)) (node (lf 52232641372183) (lf 124807187660848) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 8560289137286418513952) (lf 1728691) (lf 1728691))) (node (node (lf 2617548835) (lf 981883683739484212) (lf 2617548835) (lf 2617548835)) (node (lf 4228259873) (lf 9371927873127721943092) (lf 4228259873) (lf 4228259873)) (node (lf 69825498701903) (lf 5903633720499123699724) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089201) (lf 999913479102775376) (lf 2089201) (lf 2089201)))) (node (node (node (lf 139269) (lf 3342661) (lf 139269) (lf 139269)) (node (lf 24741897609229) (lf 95669054717996) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 1022401787203895308) (lf 13893198019) (lf 13893198019)) (node (lf 893003) (lf 8191075026037589147668) (lf 893003) (lf 893003))) (node (node (lf 927837190414786694) (lf 3408241) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524526761) (lf 131955220676686) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781587041621250719886) (lf 1022424877887946778) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 1044956070164627482) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410069) (lf 1106016) (lf 3825410069) (lf 3825410069)) (node (lf 1405154423310975000) (lf 9371972904725949218860) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 999917878962176150) (lf 1022439173552586808) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523800663) (lf 990893084902883376) (lf 8523800663) (lf 8523800663))) (node (node (lf 125905692565667) (lf 112159112200268) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 8043744288718243676218) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 990882087370522636) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293449) (lf 8191327260602071187536) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253521) (lf 3244369) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 113261375242286) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 1022399588314824718) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 990899680093700116) (lf 1958091) (lf 1958091))) (node (node (lf 14026940559) (lf 3391869) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 138552827412566) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461164236816) (lf 1022431475360464928) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194289) (lf 8191147090228696973344) (lf 16175194289) (lf 16175194289))) (node (node (lf 3959644179) (lf 17046757502) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 927837186387722286) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 1022431477776384068) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 7674728336952530599984) (lf 1007675) (lf 1007675))) (node (node (lf 10847144907794660253702) (lf 8926265428) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98530627489893313900199942) (lf 1035940071327137868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 990910674673270796) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293463)))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 1144034161180262490) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7047028807) (lf 1026938369496236116) (lf 7047028807) (lf 7047028807)) (node (lf 1071984270166999238) (lf 846773496498749454) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 13624369291) (lf 3473755) (lf 13624369291) (lf 13624369291)) (node (lf 91277957880799342247591950) (lf 139650057355316) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535523139655) (lf 124807187431444) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177933) (lf 990906277297782806) (lf 16175177933) (lf 16175177933))) (node (node (lf 7748434236364146507923) (lf 11678048302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 1022418281623388198) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 7674728328156437577760) (lf 811059) (lf 811059))) (node (node (lf 270361) (lf 95666437783598) (lf 270361) (lf 270361)) (node (lf 1564735) (lf 9298239972726016966702) (lf 1564735) (lf 1564735)) (node (lf 139103053766861) (lf 138003609256030) (lf 139103053766861) (lf 139103053766861)) (node (lf 69826975096895) (lf 990910677626060856) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1351813) (lf 3522875) (lf 1351813) (lf 1351813)) (node (lf 3959775243) (lf 1035953267681312868) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 1080983764853325914) (lf 15638143177) (lf 15638143177)) (node (lf 16175145191) (lf 7674539170375017906196) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3424615) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 13690994764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606508239) (lf 1022431474689376278) (lf 131406606508239) (lf 131406606508239)) (node (lf 7449927727) (lf 990888685379911706) (lf 7449927727) (lf 7449927727))) (node (node (lf 1252047977019793414) (lf 1089620) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12416508055) (lf 927836086876094508) (lf 12416508055) (lf 12416508055)) (node (lf 103367511405016791359471638) (lf 1022425978875985968) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566549) (lf 990893084097576996) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476983971) (lf 1080962875541815348) (lf 11476983971) (lf 11476983971)) (node (lf 175926021586976) (lf 1144013269855109172) (lf 175926021586976) (lf 175926021586976)) (node (lf 69825364418639) (lf 7674539165976971395084) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195139) (lf 127558114312296) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335897) (lf 3260743) (lf 335897) (lf 335897)) (node (lf 11068532859376786292748) (lf 11543412780) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698504331) (lf 1022413881831981068) (lf 14698504331) (lf 14698504331)) (node (lf 909355) (lf 7010510426915794632724) (lf 909355) (lf 909355))) (node (node (lf 2214731791) (lf 3506545) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849681) (lf 14630469716) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 124809334964250) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 846766900636844064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5973155865) (lf 15436128358) (lf 5973155865) (lf 5973155865)) (node (lf 1515689) (lf 9372026947921477763116) (lf 1515689) (lf 1515689)) (node (lf 1777753) (lf 124807858847814) (lf 1777753) (lf 1777753)) (node (lf 2007225) (lf 882808892869345328) (lf 2007225) (lf 2007225))) (node (node (lf 125906229469349) (lf 1080976069681348684) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 1026922976333529146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315872) (lf 990888684440387596) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162383))) (node (node (node (lf 1646745) (lf 3391829) (lf 1646745) (lf 1646745)) (node (lf 130304812884133) (lf 11677728814) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 1022408384407977998) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056395) (lf 990910675210141716) (lf 2056395) (lf 2056395))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 126458467762266) (lf 1466515) (lf 1466515)) (node (lf 132505178595473) (lf 1022439171941974048) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177937) (lf 7969822190140798730272) (lf 16175177937) (lf 16175177937))) (node (node (lf 120409073868939) (lf 918828890909671468) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 9298086850338686091310) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 1044959921273897028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056379) (lf 7969930285327948841008) (lf 2056379) (lf 2056379))) (node (node (lf 11745419427) (lf 138547391594580) (lf 11745419427) (lf 11745419427)) (node (lf 113812943986883) (lf 9372026965513663807564) (lf 113812943986883) (lf 113812943986883)) (node (lf 134705812644037) (lf 6124985643284297842702) (lf 134705812644037) (lf 134705812644037)) (lf 3490077))))) (node (node (node (node (node (lf 155659) (lf 3162407) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 117656804655190) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 8486466157483194499150) (lf 127008023044291) (lf 127008023044291)) (node (lf 8707908163813707907236) (lf 8191029986742780477454) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1812045835) (lf 3408215) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 139649654702126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 1022425976594284558) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194661) (lf 6789122477532624715798) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 15435874400) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823360118928) (lf 124807187562532) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132506789224625) (lf 936852087324147744) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981886983751221386) (lf 94566926254124) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 1144009971320127534) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 1022439174492110918) (lf 121510733439179) (lf 121510733439179)) (node (lf 208915598884972) (lf 999920075367235632) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 126452763508832) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 1144039658134208596) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243941) (lf 990900779202691086) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5167751181) (lf 3375457) (lf 5167751181) (lf 5167751181)) (node (lf 97318524477583) (lf 119859250413626) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 124809334915092) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484301) (lf 7010483408616565243930) (lf 16980484301) (lf 16980484301))) (node (node (lf 5704687637) (lf 12482723845) (lf 5704687637) (lf 5704687637)) (node (lf 6936804533563976614036) (lf 783720898799976492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486623764) (lf 1022435873809694758) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007251) (lf 8191246169420499304480) (lf 2007251) (lf 2007251))) (node (node (lf 6509830161) (lf 1080959577006932014) (lf 6509830161) (lf 6509830161)) (node (lf 12819325103) (lf 9371873829932193398836) (lf 12819325103) (lf 12819325103)) (node (lf 16913244364) (lf 990869992742436876) (lf 16913244364) (lf 16913244364)) (node (lf 115457101795695841518534718) (lf 999903583498125374) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 319495) (lf 3522881) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 1080990363332509798) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 1144039658134208608) (lf 6107553867) (lf 6107553867)) (node (lf 15638241481) (lf 6789122476433113088020) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593105863934074886) (lf 3309929) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695688749) (lf 139651667968076) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439694991) (lf 1044959918186889238) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114734831) (lf 120958896783386) (lf 17114734831) (lf 17114734831))) (node (node (lf 963853893275631750) (lf 14630469637) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 104465954128022) (lf 8855401020266358947884) (lf 104465954128022) (lf 104465954128022)) (node (lf 122610110881943) (lf 1044959919931719728) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072821) (lf 990888686185218086) (lf 2072821) (lf 2072821))) (node (node (lf 55528357437477) (lf 102263507550266) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 918836585008037946) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 7231844329804901122060) (lf 140202699579599) (lf 140202699579599)) (node (lf 3514795) (lf 8560262135479863541828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 3457357) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 1022431474018287628) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958125) (lf 936852086518841364) (lf 1958125) (lf 1958125))) (node (node (lf 5435957261) (lf 3506547) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 16912449620) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53331750412305) (lf 1022408385615937568) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992432) (lf 990883188224344096) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780629) (lf 16912449541) (lf 10805780629) (lf 10805780629)) (node (lf 32439015923739) (lf 8855247898978539700270) (lf 32439015923739) (lf 32439015923739)) (node (lf 103971162662587912732344344) (lf 127558584074344) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1908921) (lf 999902483181191216) (lf 1908921) (lf 1908921))) (node (node (lf 8412526040113556504708) (lf 113258623926350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 927853679867445324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 120958896668684) (lf 843875) (lf 843875)) (lf 3195157)))) (node (node (node (node (lf 548899) (lf 3309863) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 1080981567239487574) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 1035941170838765646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 6125039686479826386958) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403029131) (lf 3227993) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 12080283700) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1022439170734014478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 990879889018322966) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 131950455947269) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 126459138850916) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5839167571) (lf 1022431475628900388) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 1044938478381236256) (lf 958563) (lf 958563))) (node (node (lf 1812111373) (lf 1080958476085460999) (lf 1812111373) (lf 1812111373)) (node (lf 139100905971885) (lf 1080959575597514798) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245001371) (lf 1022439175163199568) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980549821) (lf 1044938479991849016) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 15637815465) (lf 131948912312327) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 8855419057754612645974) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227529) (lf 999920073085534222) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904807) (lf 131953878499386) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929465358) (lf 1022405086409916438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 990879889286758426) (lf 1957999) (lf 1957999))) (node (node (lf 83572884127876) (lf 13691297868) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857884217955877012) (lf 9297942734051098345516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 1044959919260631078) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 990910676015448096) (lf 2056371) (lf 2056371))) (node (node (lf 1319056) (lf 918833288956182580) (lf 1319056) (lf 1319056)) (node (lf 139650796044462) (lf 963869282746941492) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825498701915) (lf 7674512144379207122956) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148555359906676926) (lf 999907981544636486) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 1135039056419192944) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 1144046255204073568) (lf 13758980291) (lf 13758980291)) (node (lf 8855486620552901755048) (lf 7674566191972782178324) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 783705509597364358) (lf 3457387) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7583703085) (lf 13825212494) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491791) (lf 1022413882771505178) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040911055) (lf 990906277566218266) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410071) (lf 786437) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 9371927868729675431980) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1022425979412856888) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 846777896827027504) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274378863047984037892) (lf 1080966174076698682) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 8855364999165921312826) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139652943790286) (lf 8191075021639542636556) (lf 139652943790286) (lf 139652943790286)) (node (lf 3211529) (lf 8191327255104513048646) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253509) (lf 3457359) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 98967723868206) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531337228) (lf 1022439170599796748) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941675) (lf 1044938477575929876) (lf 1941675) (lf 1941675))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 125358687682646) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 1022421579755667488) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194345) (lf 7674638256163890004000) (lf 16175194345) (lf 16175194345))) (node (node (lf 14563942553) (lf 17046683653) (lf 14563942553) (lf 14563942553)) (node (lf 11585104749883086422042) (lf 7600977388355065577518) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564384969) (lf 138003474792510) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 990896383437815856) (lf 1024123) (lf 1024123))) (node (node (lf 10846892702916925472774) (lf 1144027564110495822) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1630279) (lf 963882476886474828) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 990900779068473356) (lf 1859747) (lf 1859747)) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 1026940570868416602) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 9298194954321929224270) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 990879888481452046) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476787339) (lf 3359067) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 126455917625396) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854107422429315212) (lf 1022407285298987028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 972880883672088598) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 11543085063) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 131956831289446) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 1022439172210409508) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 990896382364074016) (lf 974931) (lf 974931))) (node (node (lf 156132396138508) (lf 837765197128482862) (lf 156132396138508) (lf 156132396138508)) (node (lf 138551150198956) (lf 9371972905825460846638) (lf 138551150198956) (lf 138551150198956)) (node (lf 9224371956933029609626) (lf 1022439175700070488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9335178535360133824700) (lf 8191210153817619808312) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 565253) (lf 3440955) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 139646433230855) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 9371972927815693402198) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960214593576) (lf 5903651739295679725588) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7527046280383705464964) (lf 3457381) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 13690896460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945543) (lf 124807187447830) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584210991) (lf 7010510430214329516058) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 13825064967) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 918828888426643500) (lf 12416606359) (lf 12416606359)) (node (lf 103367511432038939215151174) (lf 138001327194160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1126034062429536434) (lf 846773497975144484) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 11208532131) (lf 98964972765236) (lf 11208532131) (lf 11208532131)) (node (lf 3825606689) (lf 1026919677798645812) (lf 3825606689) (lf 3825606689)) (node (lf 52232909938767) (lf 990874390789013516) (lf 52232909938767) (lf 52232909938767)) (node (lf 2072817) (lf 120960776110168) (lf 2072817) (lf 2072817)))) (node (node (node (lf 204817) (lf 3162439) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 1022405085738827788) (lf 14698537163) (lf 14698537163)) (node (lf 892971) (lf 6789140490831622602772) (lf 892971) (lf 892971))) (node (node (lf 927837190347636870) (lf 3441009) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318524526737) (lf 138552290541646) (lf 97318524526737) (lf 97318524526737)) (node (lf 8781650092566125297806) (lf 1022425977399590938) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 6125057710773940551712) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893717) (lf 15301910628) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 8855473077860397006892) (lf 12416622761) (lf 12416622761)) (node (lf 972895731106496662) (lf 1044959920468590648) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 8191183127821809025072) (lf 7986798679) (lf 7986798679))) (node (node (lf 125906229436579) (lf 963882479369502796) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 963872581281824826) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 990883186882166796) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326217) (lf 999920077514719312) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3293521) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 11677630510) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 1022401787338113038) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 990900779605344276) (lf 1958059) (lf 1958059))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 1022435873407041568) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191877809) (lf 8560081971703559094304) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6107389979) (lf 783720902088310828) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 7896134300734210031662) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844703002698) (lf 1022435875822960708) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2072827) (lf 7969876242132420296752) (lf 2072827) (lf 2072827))) (node (node (lf 127004935774371) (lf 125353251864660) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217785703672605851654) (lf 1080976068271931468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 999920072951316492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326231)))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 125353251864672) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 1144031961552699476) (lf 5436416069) (lf 5436416069)) (node (lf 1071984270166999206) (lf 7010555459613533536270) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 112162668904506) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784587) (lf 1022424877485293588) (lf 52232238784587) (lf 52232238784587)) (node (lf 16175177901) (lf 8191291199919214952470) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 12080021509) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 139654083887216) (lf 134702591025317) (lf 134702591025317)) (node (lf 981902380672499858) (lf 124807187578918) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 679987) (lf 990899680899006496) (lf 679987) (lf 679987))) (node (node (lf 270353) (lf 963865986695086126) (lf 270353) (lf 270353)) (node (lf 4228341807) (lf 9372026949020989390894) (lf 4228341807) (lf 4228341807)) (node (lf 138553297944780) (lf 127558584336488) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544902529118) (lf 999920075904106552) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 1080989263820882020) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 1144034160576036954) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 990876590349172756) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863553039) (lf 3457383) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 125358016593996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945487) (lf 1022435872735952918) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735119) (lf 990893083426488346) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268893331) (lf 688135) (lf 10268893331) (lf 10268893331)) (node (lf 12819259559) (lf 94564443127852) (lf 12819259559) (lf 12819259559)) (node (lf 122610110882003) (lf 1022431476434206768) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 855787294299766820) (lf 8389566517) (lf 8389566517))) (node (node (lf 8338730055520019054755) (lf 1135006071070359604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175925618933792) (lf 9371972909123995729972) (lf 175925618933792) (lf 175925618933792)) (node (lf 12913153249393756520526) (lf 990876589812301836) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227907) (lf 990906279982137406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598041) (lf 3293511) (lf 598041) (lf 598041)) (node (lf 11068532857727317475340) (lf 117659287601196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 1022418279878557708) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 846773496901402644) (lf 811083) (lf 811083))) (node (node (lf 3288473615) (lf 3539313) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833321) (lf 786516) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750412365) (lf 138003474497562) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 7674584212968361459744) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893333) (lf 15435874311) (lf 10268893333) (lf 10268893333)) (node (lf 1515673) (lf 7600869301964008489006) (lf 1515673) (lf 1515673)) (node (lf 53332287348821) (lf 124808529936464) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580633) (lf 891816092124102704) (lf 16443580633) (lf 16443580633))) (node (node (lf 125906229502117) (lf 1135019265209892940) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904068) (lf 1035930175722487866) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401457250336) (lf 990893082486964236) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211535))) (node (node (node (lf 1646761) (lf 3424597) (lf 1646761) (lf 1646761)) (node (lf 130303739076749) (lf 125356003328046) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1022413881966198798) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056363) (lf 999920073488187412) (lf 2056363) (lf 2056363))) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 131956025983066) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579145) (lf 1044959918857977888) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177905) (lf 990893083829141536) (lf 16175177905) (lf 16175177905))) (node (node (lf 102264984453258) (lf 927836090164428844) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 9371873826633658515502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825607806998102042) (lf 1022431477910601798) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 990906279042613296) (lf 2072701) (lf 2072701))) (node (node (lf 127005338427555) (lf 139646903238740) (lf 127005338427555) (lf 127005338427555)) (node (lf 118210990497987) (lf 963883575726997582) (lf 118210990497987) (lf 118210990497987)) (node (lf 134705812644005) (lf 7010429358823966933006) (lf 134705812644005) (lf 134705812644005)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p36876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177c81888968f4b1dcc2d787a4911323b44445157820202028aac849107922fe46d88be8f4b0e843d25153881218728a8c90110661e863b887a10e320da28a7c8a90bb9453681a88f2a2971b9c16182b8a293144c2d58576a28f0404285807f05d545163998682a2871a34853514191ee22a284cc5e7213144fe3a986b90f3d44f610182baa27703cc06851398cf21cc42cc50c187e61842456c8ad218144de31386e6a26b1a64053902ea267029c1eb846ca26315441a6512f89ee1352896c2c5077944ae3be8fe5070a3f9c17f830121b144a63e980629fcb1df4340824d049e3f92418c8a510611f2e3e58814a12b42543cf48cf8d661e7a332c8cf0cc9449e34f912588ae43da891c6cb057144863b787550f4543563be873505fe0c0486a859aa23f146c01647c38f8623d288ec4e10dd142563b98901120a1f2c3e188f31132425432a8786a15b1dcc22286952159444e3e59112a23709243415119a1a61a0a88ac773115a445486051178efa0eac36a87aea22b225c3cf87cb0e1a444e4798780a2230d3c1df510f9206225a860c7730af615e432d90c0a21b1e54798502d8efa05f422e902d2211442e3b887a4a2131df4127817d0709441e03c807d0355441620481aea2071afc3d251018ede1a5c162878721ff0ef487ec8f511ee210a874c6c920c922b63b78901120a1f2c3e188f3113243a23e3c7c711593fee3be8ffaa1d315ec2bc86550e221e0229dc55f0a750b9e34b90e90f3d0b96173807705c943ee3be83a90f5d43e634a90f2a1ef1b2434150f588b2115401650f38ee21e04878d0a121df1dc43a986b90f4118562f38614a1db17ac36784090c4543ae22690ae8f171cf43c550e9a1421e1a873c225043e1812872c5eb0bde0812465c7cb11961992871c66511e6240c46550e18f8e227a86fc6950b761dc486e878111e61f2c44b8901203943762dd84470d7e1dc438687110f3e141c2bb50db91ee226286cc45d21a9435e04e817b21ab116c01650d388a6113c01650d18f3e141e2838898a19f00a40c050cd813a0f3408d802ca1970e343548284a1930a9417450c7859e1b9a862c6270c25430e84e8906a1831c5c3cf50bf8bda17bc01650bd8eaa16f43cf50bb91f6219e46d8866a1731a342708443014e11aa85bc4dd09ad42d637390b391ea23dc46a50b19fd6234a857c6ab20c942b648287c3113224043e588f30f021c442bb50ab8d6642a63b887a0a14f0b3c37450a58bd21d343508604a147092415e50a1a116240284fc3470e6a156a84ec8ed1179426e11a82c7053523364668664a1330fcc30a488b917e236c445509781f20ba284ac7730aee1c443c250938a1e14da3cfc7710f3d42462bb846b112e240c431508f84720b3414d508d912e422e48188f29043236c41050899042236c48447d391a21f4a843c2fd0e6e045c1a3508587861032198c03d043e06dc0f24327864e1ca4198508381fa06ca059c03904ea02ca840c5150b2941fe088810f0e6d41f6179837ea0f70bc41a3507980761d2c09a50778a7e1cda83ad0751dd2086c77b5075842e08647815073807605a40405071836e078a837c74b065541b602883c9089a102a835c04f047e09041024f298442087c1424f2199e6106467a4f1b9e363ca420b8f209e3710742118f1aa0d3130c1e4840a837b0abc1be81bd04a1419e215842d091d41963be82430d05418e3679061889a1a0a76bc20f042a3b5a82fc03904fe121405b505d8432085476c412d821a04b282dc58f0d05416608681690259415e11f86ab20ab114434150538a961cda828c42d096e1422827c7030a15413602884310101412e13a82eaa09317ac823c7790e6d411613d903ea08740fc05a86ab0509410607b81a8a07f00e4059480191e2200281ec16d0361215e47788568f8b072c3e2478988760202329c6530f1223cc3e5883311c20da433087208ca7194c32b872106d22394476883690cb042c09947c587ae1d0405385e50bf222d43e2881910ca3ffe7ff866308d940ee03a8572a073143c2af8536a06f1b5c26d5035920620ca819d0150bb540c648188a68a0f1f0c48245038a0601e4283502f89be110c235502d8e6a166a7f1cfe30b3540ae26f85dea0530b147f44fff8d323ffa7fcc5e50e861a4c7fc502785e60cba812c8970a220f5c3e5887b0a49408e2af85daa04317a4301501f8ef611442cc501d8ee21afc223879f0e2e15da80dc7770d4e11443cb87270b3140660e581271cb1211e48683bd0f931f24423501785f21cda80acfeb114d404e3c3865706d140461f0802ca01f1dec28a85c108ae164a806c77b0a2a170422b859aa0171cfc34b8782a0131df417c837ea00f1e543dc50018ee2401a41ac77120021f2c4798ff7106a1f0c48290078f461e9438686510f053fde1b587131fed4016482900391ee20d2800c771106624041b587190f453ffe053825e9ffb0bbc1b44ffb85f209241bf4ff9839617e27fbc36d0cae1e0a7fac771112e22643e587c311e624143c086510f3d233647b88cc9fe71dcc28885769fe30f0c215874907d13fbe16286c107460ee43d08fed90823fae48189009fd3068c1de4fe78b321cd41c24195814e06527f2c5991fc7146c28e802c835f17ac36882030c4506b60d68075035d3f861e484129fbf16c422183f309593f7603a807b05d5) (ReplayFast.packedGroup 6 0x23ac40547f191d61fc2424c8eb10b520ae424882a903b212440e4883915e220a434c8af10d11ff645787fc8ccb236c332421d91b6087245ac8db11b1209e476882690ff23b443f485591da22d241fc83f10a9229641f88c8912b20fc44a4879907e21e2430c83f10c1213645288c690472294411480f914a203a3dec8f10f79204e478884c8f7723bc3dd480791de201a390c8e90e411f5e47387208fab2384390421d90260872031c7d700c51f3e3ea80628f9b1f3c03147c18f9a018a008c7c100211efe3df80108f7b1ef4008520587ae1a443a0846d01420a2c0e085f8a18b1ac42f390c49133241447b88990afd440e3b8910286d31dd41b4436b8eea0daa1b7c77506dd1e1e3b787868f4f1dc43d3457b8ee615ea2bfc7730afd15de3b985768af31dcc2bc457d8ee615f22fbc5e50bed17e62f285f88f8b1a643e251f9809647e289dc04b2275468e2f591a2a3c313dc8f05167847e459a059c0f90165439e2f490e6a10b014484250cb8486432a85ec6bf217942063bd9080a0fb1df483e506980a241a2838c21f20e106f604d81bca0b300ec82c412d807604b282fc0fb20bd41160479044840b013c102440f80a2103a209c05108251036028840c88170144205441180a210427f0c0511fc11ebe3bc87ae83c700f40f145978ef6165a2cac77b0b290e1e3be83868b371dec2cd45938ef6164a2ccc77b0b31406e2ce901a817300e405c40b5807202d20dfc5ef037d0f3e2f683ce826700ec099412f807604ba069c04b01a5035e02580d68c4717ac3114865807621920a3c04d028d035602580d4819f012c06740d18096034205bc039016d02ee01c80ba826300ec0984135807604d2302c5e90c0918262f486088c4317ac310461f8bd6187a30ec5eb0c39078601e81e083d300f40f441e5807a07920f3c03d03cd0f9e01f83e687cb00fc1f243eb807e0faa1f4c03f07d10fb601f83ec86ff1df41bf43818efa0e021c1c77d07050e163be8384a0171dbc80546078bd2181a305c5e90c151e5e3bb8796896b012c25a51d3807a474a301c69b0c0546c634f91b0a2731dec89c50e5809e43927f8c03f1fe11eee3dd80108133033c04b80990d052e762c2818296b72d6c597c2cd059e2cba5adcb9d058a2d6a741c40f0bda0f2c39b4db59b6a38c40c78e82a3ff1cdc08e91fea40719ec127824d0e6e480628b8519005947fe33d8679013e42fa8fec4b30a0947ee35c8612896b03d425a91f9813203428fbc249074e0af28fac04b009e0aea8e0c5eb040647028f9c6930396096a8f8cb0b0b5e2c028a9c6c90bd618f48a951ef80a215628f6c5ef0cf6079414351eb8886137c2574c398ea61d5461c51d786be475a8eec14323b947a678f85f31dc1462601284592311479e6f58e7103223c5a8f2c16f0365478e0c581911b7d478636491df889a135a8eec5710ab1476e8c38027022608141a651d9a30e0d341a291630286475e1ae8080a3ab39fc0c88df6a3a701a400e81e49c1338246d1818f1bf546ce1eb91b2a3a3006400d8180a36739d4765818f1bd945060d18b0a907b20f442491b2a2271dbc889508b8d1e1cec11c83a5211523d68a088f4a1171b04419c76f21151f2e3e588329203240c48090eea39f1cec34787838ede1e0a8e6c5eb238120a6414881b91b6206a8e5c4471fe547260c78cc8a38f00ec01e874b204d3a8e7518e45031e370a8e2d1ab1241470e7f683ba8f0b1dbc3c24ffd84723ff28e0c63d234546fe1328682a2a3144c2dc8578a1171e0c7d4d08b22a13e867d08fa890df236c43751bd87460e844cb4fa18be63e82754c5b90f3d39366dd8dc5031e3a926ddc18b032236ea6e3c03b007200fc7268dc7031e3aa2889d113106546ee47f91b98f920ee28dbc5410e6d46d60f582b8a367243487748b7916e236c41451b1807200f416c823f050d46ae3a591aa917b0b1445e51af904220e28d6c395051546ae01d803d05e246aa40fc903103d46ae1ad832ca3530824697518da31a018a8d3c6cb04920e9c16051a580da01c41714e59807600f4093839b1cb1468e362861ea34340d442048bd846a0a6a44bc8971206229c2ed46038bd2180a436c8bd11da21b28cfc2f90689180e3a486450c0546761ad839aa337236c45b47dd808623bc3ee80c2a3331de43be82a9075d1f4647587d100c513ce2799177a2ee018a8bdc06322f607328cbc3310691465645a88ed11f1464e1528204a32322343f6c8ef0fd9463e45f889ca30705b48c148e391ee238c39047e791e21f9a8c6c7d90f9d462e083813aa313103c26d5187809a013c1a648e591da2394390518591de1f72439c8730fb323c43ec518381fa02028c0c04d009e0d2250bc77b0b45285650b8a15010145fe50f8a23010145f603181cf22f720043e747d380c61f4c448517986360e528bbd1770fa1223e212815b0bb215b427a888f22ef23ac43a517585c20202401c8eb100545ce5218a45010145c607a8080a2df3fb41dc516d82e2020244fc77b0efa060a0c2c7550b72144c2bc889f115e20ec485836d0cba1e9a0c1c1850042060a8b5c275072d45a611b836ca2cf0b648b2c6cb05791e067f9873d0caa1e028b1c34d068a044c0b18146a2c31dec2cb86750f5d457e89c85990d06147428d8245048200b28aec1a31e15456e34b8786a2b30c0417f90d2a063)) (q (ReplayFast.packedGroup 6 0x363a98cc2a9019d4c3e34e84f7089a18345d8852d2136124c3649319261e1d9c150870aa63303e498bc7670e154c3e34e84f7089a18345d8852d2136124c36487670e1608b498753159de63e0c2ec8f7ea62748042aa52318e7e48c2988c239053d30de1548c372136124c983c08d019d426e215909a986f08b4028844d2606100c200808102c6155439387350e6230dc98383e909254c3e13382e2a61b0b641d7530b836a0732984c27103c54c1e829868309ae099c9824c3780a217a430290530d061cdc0dc84d7012e48025d8c0510c1a13dc34e844d26061b243db87b50ece1d743858bb1186e475c2008af4986f113434e84f70d9201e407980f905ba135c249909b078630da5d8c35f09ee1b2434e870b045a014422693031762100c200808101e603e416e84d7092630de2a583af202e17a41f44bb186b6183427b86c90d3a1c2c161839d069e4c1c61b868f176246ec9424c37986e1cec8dd8782986f30dc5d8873f21e54c1e81083e321354c1615480f305c54c0e01f80390925405688590150bbd45163be82490dae45141c250178efa405a980c16b02694bfe1218382a4ef05bc93b8572a5fb1ca41c252fba1421e1a97cc0a703314b5e17c92d6a5ef0c041c252f5a1421e12979c55f024e4bc62878526a5df1b3c1008622a5db1b3c34152eb811e0602974c09503014b9e07780baa5cb1b043d352e3824e0c2a442c2f9068d14ee2af88850a754b8639e921aa5bf0be41d48380a5bb1a4494e52db85de0daa96cc07505d14b5e1d392d584920e1a969c44508d94b46093852aa59344a496452cfa32215a2966cbbb1886072c5a852cb8236147c0128180a59322442b452c7a4060dfa962c7550f454b0e101834c90e7039c27a887301514b0634a8786a57f044c0a348858bba221445352bd8e2e196c2bb4ea783063a9a95dc35b25612f3e48588fd20012f265e784df17914ae603a812ea56f1b3c204861ca56b072c3a185f6a5671b0488552b185e241ba957c7590c394ab639e8784a5570bec10252a985e20d6c19452a7847e0a22952c23f05794a8e3a88736a54308fc341529f8a2215e294ec3d70bf14a6e0ef832ea5330bcc901907ca52f0ddc39b5295a1ea1a0a90ec75124394a4e3c190a10f4521f643e8904a523480c1c2524f8d9e493a947c7512041197e32f8576a51b0234016418582ee0612945c73f0f054a260ef8604a50f189430f52858e7e1e12941c7d10fc114ee287853aa5031a04144527f81ee124a93ec44d0b9549ee03b927980f606aa93bc079036149d632c879ea4e701d4285527185e60caa937c373030549b613e8682a4d7077c934c6a50c15499e35183e8a4cb1cf4905908d2121498e1c58796a4c30bbc1b7525f8dae1a0a92ec7550abe1e8c80a85dca4b7090c1bf525985e61cda92bc73d0abe1e1447a85dca2ef45dc27840d7812e035a92ac24320f9494e048903ea4a3074c14247818a221e02927c40909a149363678727081218743af8552a4971cf43aa855f2487490c2ee5249878e0f92923c173070d3fd67fa85770caa196c91dc78321421e7a3c0c73d0f023fd42bb89052475491680287a29093212443a52439152229c3e18feb24831e0c91fc6510f3d48f67f585772477196c3cf5239a1c215e291bc127032548d68508782a46706ec0f05231824e14ac3c1888311f948be1e1840aa45b436c2bb483f87b220fc03143e38d460f8c810522b91c62412909c6a1242548a604a80cea44f157c8a7c781229d226e29b8889113548960b48130a44709241bf5221812a035a90fd07f026145463489150a43b077c194521b8d2e1e0a3c0d0db0f861e0290cc3d70abe143c3a08524a42f04ec90ac7ed0f81484e3a69020a423025489d520f812a0342906c4451191482e34a8782a41342343c248ed89be23b2903c695232647f68468782a3f745341b651ed81ea03528edc0ff0355464e289918b888a15da8c4c22703d1460e117864ea2d3111c2bb516390fe226a8afc5150b25456e34790f2a2a30f5c2fa5149911214da860c0f301a9134e33a84d2a1370f0c2075091888a3fca72cc3031cb1412e3bd915ea0871dcc84842e78ede0b9a329c76f0ca5404e3b790128133012c04c501d8bd247b27fec01923113fde17e91da9fdf461c8b141858eea06123c0c76f0f013f8e3bd8fe29fcf00e48214fdf8ede3fda481c7711fdd223e075888e91ef1d5c86048f18efa3f9a477c5bb203923b635d8fde88e711cc8fe48eb8bce47ea474c7751ff9239e022918a91c3013c8c948db845a460a46cc77122a123463ba916891931dcc8a448c78ede456a462c6b7213522ee07c904a86db1dd41b645f58bca17d2308c5e70c21073e01a81ce83a300d40e841cd806a07321edc03707b50f6601b83d887bb00dc1ee40a9806202a209dc045027504f6022813c8273011409c4129806604a2060c0430181031602180c48187010c06140c78086031a0f8c04703e107ce02381f283df011c0f743df806e0f7a0fac04703e90fde02483f687f301241fc43f580920fd21fdc04907f51e8e3b887a28c27179c309481791ee205a3fcc8f70ff121f647b887c916723dc45947d592061f52457c90311752216481888490a32344428480d91a22032402c8d110091f8e46887e290bb234442e47bf91d61efa42dc8eb1189213e475884e9017) (q (ReplayFast.packedGroup 6 0x23daa01c161028d500639a85810b1a3f941c353ff8f0642348b453fd912e45a29fdd21b2166431a9fcc3a9070d4e1610a9384a7ef170c3d753f5a17e405a9f9ceef1e260ec477d53f18da61eba9f7c8fb116a1b9286ac59b08ba43529f6c5150aa54fae0e993ca9d531d5475453e98b1a44aa831c5eb20c54f9e8aa890d21514f9631386b1218d4f8e854865d06d14f86167825aa18f1a3486353dfa33622729eec22b03d14f6e35983a1264d4f6631d876ca7af438447e8786a7ab171428153d3a3420ee246ec77926b521a643488dca7a31acc34584e90dc94f3e11b8368a79b189416186e6a7770b0c9dd53cb85e6409c1948169025d4f263448786916722cc46a53c782de476a9e2cfeb21514f0e40e88dea7830a3414481d3048a00b29dfc137068d4ef61ad907aa777070414253b982d615ca944c6a525114a663be9298a76f045408b875f8ebe1cda0a0c0270042050498953b5881e102c83692eca767045c08a8736a7630234077903f016a4cb406793af889a1b5c9c353ad8da20ae29d5c0f103514ea69cf87c0a74f148c08381288933199c33a8492892312643368490a74b123423c8682a7470bfc1268384a743059c09748118d4a18121fdc60f03e20fec4308810a0c30fa41f286a320c14e7e40381ef051e033a9cec03101ce1f0237dc66f0d021252378c6fb0de21a0a9cdc7510c154e6643087f69757148c1e083d889b3047c1838523065a2eaa269c4d309b1208e36687ae85a71f3c41182d2a70b011c01a81b5270a07c440387ff0f8218bc0e7539794ea16c453c53958202142a9c9c4830a154e4607d8508a71f01fc03d8572a71b4db428552d980f64b629c5c139001607ba5bbcb770abe2dd28efc6d323bd4e26333867509294e1e35592a0a70b00d4316862722f94e0e03f80770a114e0631383da8fbb02243ee537f821604ba93cc0fd24f20ba28bbc68922ed4df620e87d0a6f70404284807f05d14de6344928aa6ef0bc41a253758da2080c30f5373916a21129b8c66d0d020a129b7c6a90e9e1e5a9b6c475090a1a0a9b5c213006a01140a79128a6d3055c08393678a6604ea9b2c4bb01a54d8e53e8b09058e298a9b0c119011e0ddc0c3535f82321cda9aec6cf0c3d4d6e1788736a6b306ec0f243258456009c83f832526af17fc0f253558d464d4e3a48604a6a314b42b9534f821a04ba9a6c3370e6d4d2e3ca8f04a69318041f4534788f60f92451c7e311454d1620686390a114d0e04780b4a683026c0c0533f83e64cf640387fea6771fb409d509b8786426c31d83e88fbf1f643ef53398d4a1a0c1358604a66f0bf401653358e061422062c08501894cce42d87e0a66329f453a85b5150d4cbe40781f4a65b023407780d08f433fac81a87a0a657210c42090031fd61e82994c73306914c9e3ba93250cca20e448487a0a64b1c5438e931fa1524c768028368a61f0244982c0fb0169466611381e4a2ef42d43c14fb18452078a7bbc0fd20793b5e0a6888f02121f843f8813a801b44a403187f310c204ec00683f49a4f10942ec80eb09e5015636484f70d3a015498b4d258a2a155261bcfb91f62175c78448c1a32a17d2200c71906d1015636484f7089a100426b869d00aa285a200c0550d3a13dc36487670e16285c27b86c90d3a1d9c38587ad00aa113498184d500a21d745d888c10efa3b5c1d7840105ba475a460c051045a113434182a111820ccc8298e8297630ce48d148c180f210ac17182670925223e04480c290ef03ac0708e1090e7109420f8f7690b71fc409c40558ece21cc27b869d0d921b6c38585e90bda11344478055176113c62128d9080ab126c2268339111e230461b822d0bd217bc22f80f9261221dc023903d00aa324467f8d911a3203840ad8425006a45da02ac0470852083c31a885b109a21d402a8cf51a1e32240ad803501ba1f3a02ac4f100ae015469348779a0234946978c7d042a1094070863509e2213443b5177841245da693d17701c203ac63c4c37845a17a42f7845f1b12349c6cc820f084e322c07084f110ea202c61b93091a22456e0da81f2986f17a42f68bb1892610ac1f448c18e5617ac22684cb01e630da447c339045a19ec399844d2606117c24d84d509a2012c07982a9260a1eb406783af2452094c0108083011a0e141c4826f207a0d7c8eb8131082a223c6348cf703223292447d199261e083c31a88c110ae201c0f9800f036a0fdc686487389ee1a74226930308be1b2436d888f09aa012c5d887670e1608b419c80f305524c1406782530106023481e91d7082a456c8cc930f0c1e33cc6bf887318c94c3e6928c5b10e6339a8ccccff1b2231c4439c5d910e5456e6c08d270c1e36625d8c4f7089a1b2444784d50d3a4c5c50bc0f30552466404c488f8c1a13dc34e844d0d921b6c5d8852d2136123c98787b70f6a1d9c301870b111e285c3414ed78ef646642e684d6911f1134306852d2136124c07c8339045a117c24d839d0bda17bc207930900fa105498e84cb03620cec98f93251dae450444785d90e7a2c148ad8b0ca64b35d46878d910be62c142af8ae09daf339c6788cff1dae33946578c79008e00dc2f9815101c24c8e3e79321909a18da98fcc8b1b1235dc6938d99197e33dc02180e1006e083c0a69176a63b1834296844d2136124c07c84d7011a4c6298dccbd0a62) (ReplayFast.packedGroup 6 0x32740938d07296217cc6104ba98e4a1ccc19785e9175232b4a428c97193e17cc5db4d1f822619ec39985eb0bde1c9419594cd0912120ca388285296a3ca468f8765193a2ea66ad8d6129622ea268fc2531a3d3ca679488e1068d51c63998725065651c2a6cc6a90e4a15b43cb91d3003607b43db867b298a19e439985e90bda536ca6e876917724c040b5832903b2536424184390512504404054d98e661c9498083290cf25362a6ec7250eda35b61ad94489ad735b42ec8d6aa9b719e439985e90bd61c943b39433026a0ca40ec864f087610dca6cc49329a309c4a6151d383da1aa4392856d0f6e1e5ca68859d29b2474c097943329ad474e354856d0e4a1e5c0f694d10b3a536495d867b298a17a4a6691d3015e42faa6cc67b298a0a2c05790bf00ce04bc0c094a4a9ab52ac3b654d183da1aa42b687b70e4a534433d94c50e661c943b39433025e0caca66943529495346a6894d529af04cc097831d02d61db2a6ad4a50cf65314a1a948ea9a7025485f54d18cf60a1414580f9268653441ad9449294953463998725065204cca524ed781ba3b5aa1ad48b2869533633d94cca7fb14449fe54b78096019416082e8a96b52dc6a454a781ba32220f6c6a90e4a15b43db867b0e66529c0f6949fa93e52d419554cf9fd61e8a0f6c67b298a07b2a66c28b23320a22a65c6e319e952ae1ad9474a94f15b46765497a6fe32ba8d4c14b020e04e26c8d4a71afa107c6c8517da95646a468c4d1fa92e359c6838c9d1ab6347c6af94ab294e054c2f98047036a03ac8be54c982b6054c652530781de4c1aa63ccd3031a3182a62c03d00720a2aa5fc67b0e6617a42f7872505120a14a1b94bea98735241db8d34a33317a42f79198a98304bc19554bda97a0caaa5fc32b03c952f61a3937f82be4dfaa5ad4b502ce420c14454bb82ce06caa5cc161265152de64e83071a0d52d60b39040a96701ec0ec8134a963357c2ec8d60a95f120c05a54ad8bd217b4a4d54ab842a083c68054a9806e00d468554a7884e108c6ba517b836a45eaa52cc9d0316334aa51c169269d528607180eb18cd527e0b681b301fa03dc144549d804204baa4dc48907d5526606e87d10fc2030aa4bc033006e327aa4ad48f19d9524e079949185520ba2a47cc6103223272a46c3392549522e00c806501692ffe39885530ce219e42688c9519ea33cc67b945f17fe33f2a44c31d28e9521ea438d47041634baa43c219041e346aa29c42f28a5365e6cb8cf719fa174c67a4d979b2e36242ea8d8e9b2f17642eb8d96a90b32942ec8ca2a9071fcc09d4ce183163382a40ccf103163352a3fccf503163362a3ecd8b28f71b8c6a14bff894614bc5ff5479821a04caa3bc43328ad51d62f485ef2879326e62f8191193551ce2f98cf0a8e317a41989328a8df053409d546d90a21fcaa35c049008a32eaa34c3b71a75519e39885eb0bda155c2aa84b70819519639985eb0bde08141d68346a8c7362c2ec8d92a8c317a42f7822b03c9458e8b18526a8bf33c42918cf6a8bb12fc996545b8b5651662898578a8af17a42f683e8a8ab01b403b80fb02024072a28d45119cd213642687cea8a717ac2f68545081d51463078cf28adb1e542b6544f88f610cc1f3456d8f6e15b28c0c733230150de01d9436a89b346465683071aad15b62b6944d00da01bc0d9944aa89b1aa42b6838f03da512e0d18cf8a89305a409a542d886603ec23f850a944b2414801836a8c5f17a42f5806b00d2193a2b6c38d071e1aa4a1687950f6e18bc2b641ed83da2892317c5e90bd601cc038864f0c5d15b62b69449144a33e439285e30eda50cc09a942f98d606446534a258e4a50bc51254498ada09d49154a25944a06cca23d4330ed948ae0d68a2a9893355c1db8d4697bf17a42f68bb9886a0fa2517cd050be63532515ccf91aa20edc6a14a25a85e47922f1ccf918d606440c68ca7282633722b6c7670ed207b46cf85e3074215b2317c5e90bd6289c50f8a2d0c4e367a0f6c1ed02da01b40d945e38bd217ac5ef8bdd0c4e2f822b6ccf9144a28bc2f185eb0c5e28ac5f08bbb18920bbc3a1819d033e1ae4314862b0ad9289633c87310bd217ac5ee8bb7188243bc482900325b605cc0bb8599187518be35985e30bd6189c317863117be28945dc82ef0e8606740cf856da25222446c987710ad615b43aa850f245642a2517c5e90bd628845148627145d4e4e07d9392a88b03ec28254438e6617ac2f7807b02e251061028348a87f2bb42de8acea87b08a40f24ba98a462ea2a1dc7430be60c22a1ccceb19ca0c1c64a421d9b0e365c2998cc483db50bc81e41c98c5607b40e482c9043950de0869435811e42faa19c5e90bd650c603e807b0c9d50be03b80fd01ee4072a16c7b1161950ae223857aa853040428454278e9a1e5a944c75125114b3e2dc85af17ad2f565ea85b317b11f4e967813a8acf1f4c2b34849909213baa12c6670cde0af2a11c6a5204150861e183e8a83f115c26b454f8a9e1cdaa0ec1b703c1506e07c903ea8330bfc126837ea82f182c115902096df13a42728b6ea82b1aac145541382d604b2957d2af0e6d504607c81010925503e3ae8736a4ff03fc93f47018e021bdc34150d58e6a4352a06c681049a093c7f1540b81fa4792a04c6c721f5501e2288592a80b08a40f44ff58eaa144c7fa48f78bce)))) (q (q (ReplayFast.packedGroup 6 0x7d474884150fce3d7c3b08f5d08423d8c0b285490ae507d672f805d004200a40a583251ebe10c43b08f5d0bf6108420f8f631ec2212c77593690bfe1fd440784b11c3a12ec20680d30c1a186c14781f51e8912c60a584211ec6107c7b0843110963bac9b485ff0fe61f8c02d8021004e34d469b81911bb2417c9a2849b096212e444786831d7609ac08d811903c24a8c0f153458862009c014840d0c2e4d1428281e304d64db29b4c41f1ec203ec9b2c1911bb1212e0b780ff2a1d17ee1928f5f1cbe052c022803300ba17ecaa0884aa09b1f043f685fe9097052c022803300ba0054826816f1dd617fc3f9819f225117fe08281388bf70c947af87611eba397c0138f6326d217fc0f095490bf617c4291843102960114019805d020a00840148d351a6e552c1ef884b10261fb43e6936504d602d49da852d02754d966ec828901ce036c11f8f6126ca3872aa5c02108be02d46ec8465209e3d82aa4c14b008a00cc02e9541820a0364a70d53f0f8117fe9b485ff0be2397c1928f5f0ec23d74291814b008a00cc02e8021002a0c0c17b81df274e0cac3f4885122520f7c06c845f209a02dc0b68dd901c63baa9b4c7611eba397c0a58105004e079418195408fcb052c08280270782148c3f293a7060607942f883dd26d2212a3f2c1050fca4da63f69366864b0c943f3c4170ec23d72192ce5f064a1d947b1476180524d22192c0270052552c9b487ef0fce052ca3693a70be20c0c0f240618296011402e8021087610dc7b08f5d273a2eac6ec405d8ec23d3c10d8f6904263cdc69a8d37064a1d847a7821b1ed2084c79b820d1e8a081c01380291a6a34dc72f93491eba55240f293570be2556410282fd00c21d7c14787611e9e08347a294e11d22017402c81051a6a34dc08d90871d760acc70e9333175101863b08f4f004e0bf410d8f6929c23a440308021003600540148d351a6e3d8ca368f5f2a8e48048298554a8db148c1e0936928da0f72aacc7611e9e084c79b821b1ed2009c10395490c760792aabc18b1d7555561fc88610fee04eaaa9c16f29d955263b082f720dd54de010903e8fa716142d147618042006c00a8027005234d469b82fd2a6e3cdc10482151e8a3da43e9861b2a8e48043b087368fa754dc79b82151ed20bf4a708e9100c201740828d351a6e3d7c3b0876b20fe3d8c72f85330fa6148c7ae80291a6a34dc21b83e90bfa41fc39b8e5f0236552475d5551831e3762aa7c43707d1552e9a48f5caa8f10c4207553785fa081c0138d351a6e54dcaa383110e6e1d240f255478e4e044408d8e5f1d76551c3b48f62a8470784a1181e4aa8f0174a708e91020a04e43f787e70042552c18193a72a8e3d72aa6d5451ec9552e103802703c207943529549204155160c795451bb1552601095478316063c7758dd91eca551607b9543891202d2a9bc35b2a6d55069d387e52a7f1fb409c55379a6a34dc1928e5f05fa081c01381e50bfe180439b8f5d0a3254daa9ec18b1dd554dea708e9100c2017408280290c761dac3238f63081e148c7af85330fa553861038d351a6e53847a7833d1e8a083c1048f692a623cdaa70d5371a6a34dc106821304363d1479b94e11ed154ee22f953981ee02d2a70d4e1276554de69a8d370e964ecaa9ac0d11c3954ce22f8465016a3762a98c117004e4ecc1889356aa5f148c1f28f5caa5b0f0c21583e4aa5710d42b955298b8e4fc2a93c41907e954962f98b04aa47036c0615521a766051a1a0c3410e6d547e217840aaa3b4ec470e551b811a03bc05a55198216051aa8bc3330e6d25c64ba8971010154560478fe6aa270434a5a537d80924df2a88c74b05e641daa87c01500360202a86c0130032020283cd079025d542e83f812e86230c7c1888736aa134ecca6f5507826241e683c907e907f01241e0883ea09f10ec82755059fba08fc96c550386364892a80c09101261a0aa7fc54729e153f621c81650a8e15caa7dc4a701854d2621b9348a83b087ca0e54f9894a030aa7bc3c10c1e0fdaa7ac27705c953ce24086fd29d553c60b292bea9df03bc81f54ed807203dc04054eb8872142aa74c41707820fd41ec881310b1539e1cf88e8a9cb171c88b54e3874208dc3d0536f871e4dba266c3c707d5131626284cd0d050ab615182ad0d052eae20a807910962eac22f80b484c3095c054425984b2195c13054e18bfe0cc2a6fc1650a8e051aa6ec1b5008e1f343e78801101e073416281eea9b7011c20e860f0f9e07ce40781f2a9b300ac0f254d58a9a045c0a354d1898e47e2a5ac16b025d51c6265840aa07701e481d41d1841206d40e8400590ba44a400283f4a68f142428291d38d3a125a3c4c1010f11356601b842122512ede2199346975302240604321864251222b6c74f0e9a07920f6c6a90bde17ac399867b0ada474c0108ba918422edc0858c9d063a07b41448f290691347e1d98d5883db2edc354856d23a600845d48c210cf6327418e94d103d93276142828b01f202d25dbc6a90ada474c0108ba918421c943998bb70ed20caa610c67b0bd217bca6680b500ee03e40f28284976f1aa42b68bb723a62ea401086a90e4a15b43db867b0bd217ac05a807900ee03e432794d505092ede95d94cc9753474c0f686a90e4a15b43cb94d9294a347c3b38769295619ec1458489090617a45d48d671ab6) (ReplayFast.packedGroup 6 0x4d9c3f98d590bfe3d723b1c1151dd61d8470e80dd063e3d84007810b1d220534022805d020a10b421c84331ebe3d8c7ae93671ab21fca3b0c31f1ec21d846ec88052a351d8600781151dd604343afc18d1d75186e00d801502d610e404045ff863e3d840148bb71ec90c7e08a8eeb001e042c7488111021e01740828021005204a41468dd90bfe00dc7ae831f01de17ea18fc00f022a3bac075810b1d2205340868ebb020a387430d8f5f26660c7a30dc5ff006e3d74014842b07ca17fc01b8f5d020a0174007810b1d2204547758029021e0444094828d0ebe37622ffc029001e043c0888129022a3bac075810b1d2205343f345fd885e020218fc08929f104a620a842702523da2146c03101d605343b041299a6a34dc20f85fc822b003c088810f003600a469a8d3702ce04a47b0828d2a1e53b46ec8115084e107c2fe8f68822b043475d810b1d2203c470e8087006203640228111021e017469a8d37022a3d7c18f94f8822b043475d810b1d2200c4022805d020a00a408a8f6302a21f048c287ed07bf223c09d849b0a5a102a08ac03102163a44022810d1d760444087805d1a6a34dc08a8f67094e223c18fc7e10fa2053c7a783210e6d0a3603c94bb001d07d63b1907e8253003c02fc16723b5003e0108e5f03ea044c75d85ff063e3d8c00785232a9a3d72007c5ff051a07d40898ebb001e3da418f8f630852017c72f803300ba041401080271a6a34dc30d818f00f237647b295392762550c22f8e1d1eba010c89487cd0fd2204c1ef81288bff07d408985699d7654f472f428d83ea397c30d828d00fa15a47af80d903ea044c75d800f1ed20c7c7b184291cbe00842198f5d0782063c6ec8bab10ae1f941fa849b01a217fa3f2ce5f063e3d8c0fa81131d7615a47af818f1bb203642978f6728ba17fe70e80dd03563baa146cd351a6e0a347b0456983ea044c75d8e5f1a6a34dc0c7861b1bb24ec421685fe8acf1fac2168f6101ce03846ec8e1d09964cb20face91008a003c7b4831f1ec610a402f8e5f0066017408281f51ebe14cc2b48f5d0ace036490b4569863e3d8c0078f690852397c3f28f370be651b22b3c00f1ed20c7c7b1842900be397c02e80290ace3d842198f6508f654bc28583e70ad21b6c2f893211125159e01085671bb217eeaa18f648acf003c7b4831f1ec60114214805f00ba041499d939c83eb3a4401081f500f210b42158f611eba54cc2b3831f1ec6397c2918045001e3da4214805f0066017401391290f9a1fa440993a707bf0f7c18185f10be6079479b45679a6a34dc146c0e7051907d67488045001e3da418f8f630852017c72f85fb0a5a07d4141c1ad1dd507d6019805d004200a40c5819109623aec6ec8f651ec20a0c0fa85d90acd17ee74885fb0052102c022800f1ed20c7c7b1842900be397c019805d00421fcc3fb9129112a03643f58f670a621fd47b084bb1c3a036c6ec80b5100b120c7b247f58852174c2b547eb881612dca3885ff9ec2038470e45fb9d22017c2ff431f80be003c7b48e5f0066017408281ad1dd60c7c7af842f0bf63d8407584270c361d8474847e780ba04143b0c04529c117ee0108e5f035a12c4775431f8042397c0d68eeb063e3d84258c1911bb23d941ecc0fb295d0c9625f80f501a10c7e72f81ad1dd612c4024805d001e3da420e805f1cbe00cc075904c851b0384a8e8dd8822b10bc0b785450ae501860b7904080bf397c0a58e9102263aecaa88e5f02963a4408a81551e9e055c7b181531dd6017c0a4800f1ed2008400d802701ee53b4217843508723d7c7ae8f61078217eca9d806110b2204c1ed85f10be63cdc7b281e503c654e4246831f04d6527a030d4f7067a3d12007ce5f1a6a34dc007828d064a37640c78ebb0226046c08c8e9107b201840148d351a6e148c2fecf5d07d217f439b43258042006c07b80b5064a3d8c2918f5d0ebf12247b24325887a554a146c0291a6a34dc775818b03223aec6ec8f650226046c08c8e9100c20f640fac5232a5e12247ae400f9cbe0084192861b1d22003c775818b03223aec6ec8f65023604640fa8f6305060a3421284211ec23d7423d9304851b052c022803300ba4132141c0d901d64d0c2418f6083eb34d469b875e801f397c192861b1d2207d479b8d351a6e003c75d811b02320a0ca87828d07b31d7c7b1428d81fe3d8406c814b008a00cc02e8105084a44a43f48129060e1d9c7a742839cbe07d4192861b1d22052c79b805d020a05b47a7830702521fac4188354839b0a0c337828c801f186c748814b00ba008400d818f1bb23d94a7680f7207e02d4241954502de05b4129845f1ec23d747b18f4f10e60c1c9d387e9100a21440e6800f07b1186e00d81131d76062c0c78eeb1bb20584a76432580f21054218843b087a10dc7af8f611ec63d740ab8061064a3a42030c43d1ec610dc7ae84311ebe0f0421d8f61082a01e4010853300c2215ca9385fb89361294a9a4325806601740108d351a6e044c75d818f1bb24ec405a8e1d08be1f9a0face5f00660174010801b1a6a34dc0fa8e9102263aec19285fb1dd6058430d8761031e37647b294ed01ee4ec405a84832a8a10c470e845f1ec23d747af87e781c220fa3b0c0291a6a34dc9a48f5d0a464edc7b1461b9a6a34dc0aa95311e9d17ee72f81f509633a440899556864b)) (q (ReplayFast.packedGroup 6 0x1cdc2b3817d223d565615c913b0581564e01280d0ab230bfcaa68386ab1f07f415d558ba82e01fc21b958aab1b439c102558b83c21812ac4d0090cee1ebaac3c68d04b956162488495007e434a471c7730a22238aac1c2c101e60baaac0d40d21aa0e1a808c1d72021505e305941703c155fe17c92d70a2a05f428d8fef03fa00b2abec69d0d9211348f084d129de5084249557b889a1a748f094ef092955e675485130b7248b44825577aa9a409aabac08f017155ce86394c19196234a813c2f3298204348138fb10655530617993cb03c601ec11494c0a4a3090492855718406102c1a68345005255be0b18146a79b1b4415c93cd0c3d55b6124907caad7091c0fe81beaad31a3c39d85f6aacf11442cb50d9831a0ef217bc73505ee43642cd4f698d6e3da2ab2c45d0059558e28d845b0b2555863558496aabf114485753a3aa9a4e8aaaec2c52ab708d48f9514b8da24dd4101862522954f9e479865d27cd55661219008aaaf08fc34f8682881706bc9ba8431081544de1669136aaa71af43138f68a1d31a7c22b90e8aaa30be41c2554d8046009c0c0554b8d820b34423910a9ba7029c6e95549846a0b1c80591f32a8b207447f5235a46a42a2a88d28b229a23a29e7c2ef279d4e3607d938ca5231df494852c78efa4b1aa6dc67d2a89001620d8004907f105c41f405d829e0172a5fc20f29b552de03494b6a7d319a4a5f53398bd24ce2693c15b1a4d49762d9925ca4071df49014e8380a23a0a821c44520853da63448f68a59f1df4a88428d82120a325ead2cf17a907261a881c8984319a4610414180de0502992c58127d1196632c9324a44f16ac913501d8cd24072a97c1512a5d003620d800ca6bf10cc9af4bb789062eda130c0e504c153ee07094faa9ef108ca7b536782a24d9a418c45b106150d601c9434a13710dc84d553581f254d2a36c22b28d9185e2188616a6af08ac9ab47f588a61fd2a8cc15f2a314c2e104930aa8ab19a4a2a54cd8cd25332a21c16528854dde1ad937691ef1aec47b40c581b60312984c227261121de076887691d71d4c47548e78296239a470c22111c122ee11688baaa5b03bca9654ef811a53baa10c42b284149ae3a8926aa45f10ac917508588564212838c03d20e155162b3809d0311550616693d2aa7f0ea4804533b85ee4cea9e9c39f27a6539aa9ec1eb06894a9e16c92a6aa77455447f8784a7cf40d41b452af82ee15ea320c3a102ee4f9c1b641438ca2195c98f40c98d9e102431181fb25de4adc17c877d0bd61d9c9578641068e14642a69201028643d426d80c92a1954e636688230aa2188a898c1af040644c28b6c22d22d954d6113827105d554ce11381e0864305a419045ff87ca17fc1f4553181f602ea25bc42d096e1042190c3212a1554be2998109027554b6046932d0dae033aa41c6d72451003629784a307e900160248533001a00140019482aa4f01fc03c82e8aa3b01140a887d0a51f078494781e2a9f3083c2f981cf836a073aa70c6c905d152be07a84bf241d527e36b84d4a8db18040f2545d8d3e1c2aa13c12f026a0084a8781d9207d4ede07c87f6a76b03ec24193428c3705ac30d812ea74f199c33b8284a6d30f141f2535f807e03ec23f8081003e0f9a3c4c22f0f114d1604e809b0d05185e30b84b908194cee17a802ca66703d4282532f8d921134990c69d0d054c167f192a382f600b293dc695088a119a92cc77d24b1499e17a82f721e942ce34e844d23c2417e156904d81e602627f8c44308cd3f5685986e89ed30b343734f5f8bda17ac39885531e8b10b42064ebb911e042499942bfa30a1fb4061800702710ade15f8677056d3a4635b829e9c5b18ec9ba4e1d8d42509a6acc66f0f2d34de486910a9a6b165c2cc85150ba12ede3bd8485011e44e4a8047e98fd2123a5d5c1d5037d224e933849490e742fc7f883c30e6e0bfc016485191f6466c2fc484b8a2a170c2c94831804a00a428d817f0b312016394834681ef03dc3fbc08f207d1fd60578245013d1fae7168fd5094a3f3a3f4c6ab207e12423f3c1cb1e6d1d8689488910ad50fee1f2952d078a13420fad32f10bd003e0078e910216397c0898ebb03161d8208ac0d1019e126c14783fa801f34d469b800f0296053c0a88e5f1e9e07d47b1405d86aa54fc416400f822a14b4007807f00f601742b98f628fcb0bf408e476388164d74207456782364d7a02ec1150a5a0114007807f00ba041401485330a623d7c7b3840b0ace12dc7b084250ec63aec0868e5f006653823b1c1150a623d9c2998f5f0052003c03f852d081651c470e849b0ace0414999888e822b04543b0ceeb24f6003a2ffc6a30c0912c6135868282530f04a934115808a01740828029029a045475d811b0232043472f803309623d840758129242d12c608a8ebb021a397c01084b0822b0534022810528de04543f945fb836a07ba1efd36d01690c7e01b841f22510456007807700ba0084014818b031a397c6ec8f65021e04442fd80b51eba120c01b8f6101d604a4894400f801e043475d81151dd60c7c7b083df1ec6186c07d818d1bb10f7e3b181151dd61d8470e80dd063e3d84007810b1d2205340868ebb008a017408280290bfe3d7c7b28bb71eba00dc2108d590f821fcc8c283de8bff045477587611c3a0374007810b1d220534022805d020a) (q (ReplayFast.packedGroup 6 0x23427c9cf531f2510deadd8436adbb0c4c39b56db8a2a170c2cd558985f2442496f83a927ea5622b6cc03d00760cbab6bc6bf08864c9ab6ac74f26b55b4e36a93f6ada317149f856cfa06a4f3ab66c3a32d895b2e36090d1a1a24242b64c59d0f2d5b1e36484f70e1519663b88658ad8b1b0485456a1a2725a842cc567789ee59dcb4f56c384660db2b60c77b0d96415ab5dd6bb1551396e3ca8e5aad7f1e54729472185da0da2330c8370cc1196632c872111ca4554330c90727c519663308658ad7b1e54752553baa7623a2b5dc3a116194bd636083a325ea42a2b5ccb0d15f216ec56756b7894e2b3ab5ac6cb22355ace04280db0151555e3659556ac5f15542ac872d0e62146428b80512c5d5ac63bc86d522355abe0be817b217d5ab69a2962aad571de436a9056ad5343f41dd55e5abca0e1ab53c3790d0555ee27b957aad4b443c2bc56a38c721c2ab50c51b0a3a58beb178682a68f01cc01f803900da4d1c981569f8d3a13dcaf5569d959e171c576569b89ee11342494bdd87ae2f72911c7790daa4a841c69222965b0b3c1668b2caab30e34aac5223a2b2488ab19c7fd2c655a661948321065d579e9a295e6ad2f5504539569585f20ea41c6925aaaef0e2c70e936f0e9e0e2c17987970cde55da911c3ab24455a4e366861ca5431aa40f692a0ab7f0b34adf5691886a0fb2b47c8b511555a3616686b70dd156ee01f803d0c1510deadd8436ad1716b48e556898c4a4adab43c5a92be55a16032802cacff08fc9529595265a59fab41d59503fa435ab40c2490d960b648fa91b10ef60e9c96b82b902fa05ec0fe90bf21ae555ab3fc1b7050d59f62288494ac0f1a5c90d82c5046a581c47d567b828a146408e482b905623fab3cc72d0e624cbab3bd4ef09a959d612b8ee0ace708d416295e2ac03540405c52d391e6443cae6851111f221fc47d88672c024b4ab38c6790e6d59be2148760abcb090c1cd42f7abca0dba17ac2f505ed59b699d8736acd71cf43b7850f2bf959a6330871d06d1599e3129660accb115c2cb529d83824a729e6d37f277907fe0ff93ccacc741c419656618e960d6c3b64383870e0e0cb2fc2f307353d56b138f549fef044c7fb835d068d0f6e2f983daab2f09241c3838305fe0c04acb867508ba116caca804f00595976393876cacb7063c6e653f582f616349fa565987ae3fc2b2bc127138159563a59016aca71b5c26b56518a4e14ac210876090e32d543138b588fbb038427787dd10e1593e394876cac9b18949aa5635911e0564b1a564b846e0b3c46890d92b0d592681a910f0a2205dcb0b56478c4a4dd2b22c17325b5590e02780510c452e363408286901b07bc40687f296cf29a41628a8296672d9c1628b32969b2d341628b8cac830f5c29552598ea24962b13d6271edd58fe0db8348ac7b06dc102487587620edc78b484f90ea213c1ed46078d46181ab1dc1732b9d58e61678f64a7f3090c17c93f8ab9f0be4ae7563787525622a9fc2432a7d58d62139282a6930f1c9a455fd8bce57f2b19c3b3032558c683f8132aad70becab5562f8496091c016562d89c23fc2b15c56702fd22ce3a0868b1166454236ec3d70e821794222868b2336219c33291510dba119a954c74b255158a60bb9624ac4f0ecc7795625873e08e41b656238a463cbab10c0a71bcd1f5e29288830fad587e2f386bb0cc9587628a8736ac37443cae65619a1b6400cb0bc57d0cc60db2b0ac6d708ae1a0ab09c3e9092158461cf8a86ac1f05dcae6560d84060d22b05c3b71e1d582636b84d0a7874f0c374560790360972b02cf652b86379ab01c177160558060c7852aabff0e7c7ad55fd8eae2392943c821116a0a6c37381eb250d0c2e366861e824b049418555fb886a0f92afcc3c72bd957de16783bcabeb00f401c81ccabe71b541d687aeabe3135c2208664a73711843744437a73610dc30255ef804a00a40bf55eda4d64a2421bc43707c957ae2268494abd31adc863418980520622af3c56703114a6e3a8929aabcb1c7433250558d3a4152af1c0a70d32097214fc6c31ed60a7c2538f70abc303e405b55df9cd6379c0c88f0aabbb08b417155db83a60a2aaeccb1d059a2a12aebd47923cd575612182f307120e1292ac38924a9447635a911caba70eac1248382a1ab503486a8384a0231d4480855d18da643eaae7c3a9070e19dc87d448b88ee122c34152d587564b52ae2c74107ae5714ae6c5112b91572e75f8eff031a377a902d19b10ce4812ae4c4450af9571ea8080b4993b3274047828a916722cc37355c5a7be17e2ae1c0f9017557063338675091d55deabb83849ab335641c255bf8d6e1b9aadec63b0c3d4046351902120221812addc1d700593fee1d38ffa8ebf1d7c775558ba82e562c1f250cf804a433a3afc75f1bb12e7e031887909dd2d767798e6103163af2598cb9f16622d72adcc16b026156de0288407005956d61118204ab6719d42cd55b181f61fda7e7c3f31f9d56be9bf832cab5b1a1c31393e511664ad2457c8af11a556ae0f582b9056e1b5c90755a982ca051a9d6c2032759569e11782ea973f0b3c1628b9e9ea73d4c1d883b31de1569604e808f0929568e2b38180ab43566439b4f539ea60ed477e559f8a2215f2aced37f20f5566e08082eaab330f3428f4b31859a2cc2acbc73506ee166288fc77d070e) (ReplayFast.packedGroup 6 0xdcc1a357db83223782becc6d309b54f0e34586b7058e4f0caf157d7885a103ab86c2ef0e7e5c32beac2c3056d59c63898782a1331d5c84c566d8e961dec33c845d2cd949863bd96710b35444e28787550cb11e9e3a987a6a1c75464b7c44378a36147433684368e3b05dc930471b8bca1a3c87191ce8e2b444c1b746538e361c3c38a871d0ca55f4e8aa88ff0f0d11be07d904e88d311bc32a8468a5bb5d548ca92dca63b08dc1d0883390665f4c389931cafa742a43868832afa3438448588a122aa5e9abe7c22b03c55f3617f824d070d4f16a8080b2a1fb1b0489690fd10821c349e257239fd6443c28985b92e463aa2be5c25718ad426635d9098af931d14093830ca5ef04cca3c92f6af8f1a54945529b87125754179929b29464872b0ec08f00594f9e3bd961ca46b1c7c38b87110742050e0a1923527ce1e0abe2c74b007a00ec19656998e965a6221bc45d08a210dabe1c2cf14a95f06345968caf7f114428f574d889a5d32b61c1732d854cfe0da933f26155ef638f857eaf770df4a0656a983465aa287ed21b21fa44b2bdccf170f5a3cc2bdbc43108191af635e8610a54f1a7c95357018eea5c02bdac68f27fd5ebebd79150af671a0424757b183463132bd7d1952ea95eb607680e704b948f6887923caf574dd45c557a987464acabd3c3a108015e96850910a8f171a3c3c552f18abe4bc212ac66304a94b4e1eb868f25a61e0a977c4092e36493c977814521e9100688587a30cba1002bd1c3a92a5149ee8e788f910fe23ec433851107ae499493d85d30a495e860d19226af3b143cbce4fa19f423cfabcfc5bb22055e762af8524a1771a1c1eb90bb2ea95e6e359910aa7ff14449ff562d8c4e23da811c4e50f1623d481150bba17658b2b74d6e90f155e668a891950f055cfe313973eaf2f14442d693feaf2b1b2c82a579388ae166abc8c6890f155e3e228859aaf1b068c92b578bab9a4234baa56dfadbe4b82bc4c6c104720e947d492aca29f068c8a756b58d3a5ad2bc3c6bf0b761e7abbac4472ee92dfe35a86b716fd11b647d88b51ed1095612a846c909b213431a53dfa1224f7c96e57858da61342bc1c4d12f0310bc207577f859a4472bbec4570b8a164abbdc4bd0d055de634a87170e1a47f48c557778e761e0c47a85deaeeb1afcabc57738d6655e2821c699014e410abb8c2cf22395dbe26f85b120455db62d9976b8eaa233abb4c6252569458eb4581270a22458abb3c2472c291e062d78780a7170b341de517b88a25b6a405c20922f51fc63f8880b27155d9604280c0aec709d49db54e184de5072826c0f3209a538406a5761886a00fc02580f322d95d7e07c82eaad535aa48e7575d85e61df41248385268a0602badc02100ea04c292fc24924bd5d6628985b722d155a6ab49195239d50ae0bb85ad28555d5e22286648c3f4294a0e861ead6b1df4b5a56d58eee5b521edc42307b5415e3bd9056ab230934ac856158ef6585282ac77b20a93fd62d78ff48283019c0a056a38d365a8a92cc5e924b14b763a092dc8c2b1d4c30a57558e7a482ab4dc69d2d354a863bb92a0a2a31d048a852b58d264ad29d4c047275113661a784d8a933010ca4c487380a221ca08ac20f0229537601a94dcaea7111423557518d225d1a8ead1d51e615d3e575966b15f95d3627b84d0ae97436c46455bb8d4256eaba4c17321015d1e1eb9742ae8b1f2c1b4574389be3fc2ba0c6b509ca1b92b9fc6b10dc95cf61e8862524255cee11c8368a23b1a2c88e573985b21c2ab9bc6c909a95cd638d918aae671394374573189d21a2c374572f8d661b9259cc68b16715cb63bd85eb0da2415a815c5b520555a8e36296a2a52b1b2494a43f790c20fda5f4c4e509d22fa25d0c4e917415cae2da9102ae231ddcb88572988b2135ab93c6d725495c968aa890d1076438428985b90f4e5c8e32d857eae4316bc8c5571f82ee5722b8ec36507215c6e204855aae3316d427285daae2b1b04b8a5717847e0aea139c26304e61a0ab8ac6bf16f91f5e2f283d70fad5c4e55092b715591d462d38592886f1d4421b5235828648d2b3bc44d2ced5c4636b92a0988317acb0e4bf598820f5c5fa570f82ee2be231cc6c50c721872b86d11306d15c2e120946ca68f1a7401f80392d364d1aadbd5b70c454f2e33393caae131a243c153cba712125c2198508865f0bcc197810d27955c1e0938e7e879f100c1e7570588a21674b6487270b255c0e013817e8cbf23e447988e5221e197a840c5150b365c0c84041ff848e07fab81c4510b4d5c0611c86c2adff170c9f656fd846e4b848a68368a53351e409983010701236646c85071d511d3e3a7838b25315bee9a28186aafb13dcabe42f7846e1a3417b56f9a0e20d2245bc1cb256a22dc18656778d9213dcb3b9421091d5b2635396c8a63f0e943608239263d5bde28a9016adeb4d140bf484ba7ee19d442546c38d86110c4655149a292241ab79c67705115bc634f8286addf07f41a25565aac655942c953e39fd640d49f156ed83fa565230ac6b90c295bae2dc8aeca3f747ec3c256e9a11a4a7a5d2cba517455b9e2e195f2a66f0bec99b4835874220d25ddc68108b61174a62802c8f1f14543bd87950f1e4a5c8404ba5977613845d256e5817255d40498598adc71dec2e1884b210219e422e962aadc3538c40a56dfa29a))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c59091d709fa515407a81cf22e209645c98bbd2aba2d4a0e7c259039d15466ab8b21239e21c433886690c4a00bc38584ff09f62c846ab8b0d04b32b1c56c88fb10ce1a3cba38ae8839f23e441388fb10ce1a3c5de8be5182a2fec177943b1fe100be161834f164221c436d86790bd219a42f58259039e00fc01789111486292c3b487090c56473c51a930311f623fc4ff89e110ce1f241eb9751077e35dc6938d7484b31ccc2f48a45230e0e748dd91ce839f0d6ca5588710c4a08b459086db0bd21da438488db00f2105412c825305b243948be85510c6e230c4008d71207a33940e78ce68aa308b44388b2106b61da438488db00f2096416c90e5069e17ac347873b16aa2c340d1855116352d5643882d905862d545de8be527a62e4a5aac2c30f0623fc3e483bf072a52c22a8c76906be52ac33d8733207a365cc0e8ce7069a0e1c3078113028e1544679425985860d3c5aa91cf11fe1f2412c8bbd16b20efa12cc8ff0f921cec1df825916a62d661cd94b084b323e441388fb1036072c12c8191061d2d562f48b5491b721c4384835b045a0b0c1a78b210bd2475c46d82dd05c203e48728b5916ab2efc5aa873f243623fc3e48d71077d2d661ad8b210bd61cecc108bc116b22e6cc12d21b2a8a5572c10c76910e20d7c1ad94ab164219ec399919d30420e14804981d025a523ac10c73b0d1e35843c18d5f19da23cc2ec9035177a2f94a738b92a6531ccc2f585ef068e23849945473a8e63392c05d66106b61c9439985e90bde0cac194816b3042089c0f1980b05c202042b79518b04752c467658218ce219a438593c730294c3633d8669261a0a1ac0fc67b0cd20a1c16c82df21c960762f485eb0bda339467385f30c1e33c4679842b210a01541f346138eae184ac0dc3a707210c26177830890e321c41ad87b903da2c7c2f485eb3036311c6268bbd2b5a2d4ac0dc7b9035a068c676879519f1606664c85231a7551eea3d8d9ea987072c68c4c49844a4392438c7b930321e5462494c310e2605ca1981b119d960664388c491456605ca1981b2b02f17a42f5807900ee193ac06c6b127f55ede2f485ed2a9d41062f585ed2f6d31262f585e910e208bc8c18079301a0baa438cb1f189221c42f485eb1ae2189cbd84d718346311a438d80d0e4a1db48208c4917be21c47ee908319ca33c42f98d578bd22c52697c7950b2521c658f980d189221c41678d2e90e317a42f588709a5f06b46744c49989206b467f4c499aae410468c8213301a1ccc2f585ef02b231241d982e51ae20a3c47083491a5e06d40f78807105a0d5418188652899603e6248cfea08317bc2f49041301a079a820c5e90bde410411381e3301b07b43dc580b8cf61ccc33485eb0bde602aa6bc73305520a9c1a250418e661c94c06832b29ae19ec2f48669302e059cc07907120820a22c0bd80d302b530c67658138bd217bc1379811844e078ac07c733068a0d240b086710cf60ebc9d582bab01b17a42f787250eda1ee40f6879503c6089cc06547da8fa367aa65ccff299633a2c06c07723ca28aaa6bd4d707161ee2a6bc72524e21ccc33d8385021a535ac05cf2926515d1611b82ef076e0eccba291f290530bbc3a18237039647cc4148308b013344c2f98d78b00f12541f554d399e2318c0c68cd49a97044ca694d399a9634e41db8ceeb00b32446b882991a5d600e21c850897872f0c0938c2ca2e31b2c8fb40fd81fa5772861c43922e1185689f90c30c2930ae7708ef304ae3732614cbad18522d0461595ad184d5796af28380b0030e6c7fd57ff859e3bca80cc06f00da00ec01e8073138245cc80c89fe934f0b1416789a6a6974d2c78b57fda66e1cda7e8c64b0c9a0202717cfd71c5e12947e854078a2a501abfdc5150ab55fe628a9258afb3115cbec57f78da6113426d57f5a27e2ab28c5d0db0f86462c388920aafe701ac0338572a25f1b24028804b089a44babf8c6cd2c855fbe217843909a1552e0d1954a8c3b18f430e482ba50a20ac1864c2f985e16cc2dc8c3c985f30cc2d78c2ea7d71a5c1d192fb2d8912a63e18786852f0a5c55784a91e262c7c9f58b1d201a05ec4b1817d12ca42fc28a97e78e8e405a9f5cb090b6a2b5292cc04d00a2156a87cc9fb0e7a277487c8a4689530a5c557925912ca2c7c58485b515aa40340be896302f642fc0b985152dee1d2c2548a9911fa1ff457292f5824e068c0c9524da49a5bda92cc2971e272c7c57985b316113b9639e92f49c2b14549304b118e7e4b8c4158784852f2abc1d482968e3742fc3bd874b0e6e146c9f5802c852f2abc58497ef27ee19c4357884b2fce5b4c28a82968953473c9428b1124b22a6214bca832a5248845728e15052e068c0d690170e962a64a3c81271bf50a5ea948ad509520a5c80b878d163a1dbc3a4871b162138565418ad5244216a44118e150956129c0d181ad1e223c4c216938326f61034776802b052608147724e15834606b470a57efafde2c242d88af2afdf2b542d493f0afdb02d405d869f2a0117f602885fcafd703e408086faafd31aa43cb57e7adb619d49fb57e58b8a57ca8c7c4471192463c84c513185f2080c96b92c322620d140b192beafc7241480197e187424f3a3e5d4e70f9655721fbc3f700c55f7e11b83a510671b0441957258eaa5c9297ec6a9071a090c97e8796afbb) (ReplayFast.packedGroup 6 0x33ca278c4f10852109c6c444f189e236625aac5e90bda513a526cce70c1e33fa428c68f0e7621448e74a4b884610a46bb4a458bd617b420785c1081928be2068d72940335cc2f98d0c935708b4acd48db86365122438d47319fd17e6c0c8d40805f00bc3db8870863b543481f425991b6073e0c8818d192503f62f485ef302100be0e78767063a073c1ad835f06ba03f401788710ce217a433489ab195a359c2fc870b26be1da46be82591b3126ae0e7835b06be0d7407e802f10e219c43348d672a0617e4010870b135603eca8749ab80f213fc05a431d839e35b44d580fd039e21c42f485ed06ba0d6c1af935f140217e4aa7831c940319c43349316935703f40508039039e00bc43886710bd219a44d58cad1afa0c741ad85f90e161da407d8d990a46309c5008c250d1e473c8eb88fb09fe13ec4338bed205e30022fcc0f904ea5d8c2fc839293571d9c0e745f9a5ae577218ec02f1acd09662918c2c81fb03f40e7835b0cd219eca5591ad039e0d6c01783930ece359a07ec1cf01fa0d6c51781cf10e20964a5585f905c229b212cc259063a073c12995dd005e21c42f494ab06b60d7c52289a913562e5c5b58fd1298529160e7802f058a1d9c6a34a2f84a619ec399839b070a4164a47431d81fa0c740d18a34863b29b407e81cf0cf619a4517838905160c74a474a2f839e03f412c8a2f005e21c433d866928ea53341438373045a2914325835f12e12916638818d19c528be0e7802f10e219ec3998669230e0e1c92a922928ea0a1cc0f822d069a058c040864b300a2a1a12cc1cf10e219ec3348ffb04b229b416c838928ea0a1a2a8d1b11325096612982591ff503f60e7802f10e203f4517903d039e00bc2a84a2f85ba45c407885518ece33fa07ec1cf005e21c42a88253145e1d9c338866919fe03f407f870a945f094caee8a2f07360c6481e8a3798ae33a412b8ce4945f40f467649118bde17b403696848aa3073c33d85e90cd217bc2a88f770bf251d4114884d83c60c6414445f98cf619a41438a6c8aa3073c017867b0bd219a42f78cff19da08c412c83890aa207941434551805e33fc382887084b346740e7c67b0cd209640d681cf0aa20a1c2fc8ceb19d2213453645f984b206b40e798150cf619a42a88287072e29b42fc884d0766317469c8373031a24422a8c55104b206b40e79815145e00bcc07873306060e5496b8c49069221944179438945f00e48c087330bde17b43929437011e0cb4016839502265f722a8c1ad039e21c412c8a2b005e17a42f6949b0aa220be0d18b0c8aa333fc6728ceb19d233c438187650aa20ec467a8cf71a7203b420f815d29ba0d54673882f06864dac6574911999e33441db8cc8909b0edcbe58ce48c6b089410246299996333c12b8c54839f00bc43886292652096401788710c6a09d40e7838910ca213454e48dba3923252426d44d0e0e19e42f4866916422c5439f868f0f0623ec8cd85f507a2124c563979915d1073e438863504b2073a31bc22121c918d699482590e661c94ad7839a8c531c146b345f99a62341412b8c5e8aa3084c10b8d0284b3070401785e9164255a458a41a78e4a066e381876c805f17ac3928625164200bc3b6855d1aae096426e85510336069c62691cf11fa1f1c2f041a790e21c94312876d0e12066c0e0803d0872137439d868f0aba46043158629034e18d4181980b064609ec8e788fb11fa466c3e385f9006e4f1c6758ce9192a315c0aa80e506aa20bc89485e1146d069e39985e90bde078c8388077034d18d621c87330bd217bc0f2833128aa069e03d83490c6e06c4a28419b8c4a1c943b6843910e21c2439985e903360cc41a486370bd62134bd8419b83821894392876d087221c4384873b0d1e1ccc2f5830303360cac8e788fb233617e401b8423034e09ecbd8862b034628dc0cf819d225220bc1aa8c9a834f21c436d87330bd217ac2f781e320e2081c1a48637109a293431a8c4d114a069c0d28062909b21341db8d3d0c1e346a426cd1d0c1e353a0cdc19b064660522a8c5510c4a00bc392876d278e09622a8c8710e4a189401782590e12355c3b68bdf145e51cc1db8d030be634ea23fc47f07cd09666ab88710e4a1894017876d230219c4334870b2652059412c8637109a2f7c2a8484d8bd217bc01e822722ea078a2a8c6710cd21894438870b23021b6c33c87330bd617bc2a88221040a0b6416e94d70102527cbe289c1260628d44c989ed0396278426f8d0e8aa328bc3128d912106154231bc5eb0bda152420742598c4a00bc392876d0ce219a4438870b265205946ab86db0bd617bc03c807f082a15bc21a842f04b223840d886370aa228ba31bd3290e661c948cc98132a320caa2a8c21b295251cc0ac830f008e15446878d0d01d6183c42645518be606d46ba8d7301d652fa187cd010be6348212cc6710cd21894438870b0e6617a42f585ef068a081416c81e3145e0c3c2f982591ad10c3e6848259a1060ecca3941cf8e660b6416f827521ca4c341a2402f8cd200bc3b4835b29562c846ab873b0d1e0d3c33d91cf11f623e48cd8827039e00e44e08287132627fc0e58d110bf2148c18741cf8aa2189433488710ce200bc6ab870b069e2c8412c91d70a02073a12cc733230e28e41ce96a8839f23ec40d85510c4a19a44388671005e0d6c6ab870b09ba)) (q (ReplayFast.packedGroup 6 0x109c64a8d1b18ae039c405898f02aa055c675976119ed263e18c8ce50ed6339c0da8cff042a00d48e4876b19ce03cc04a93a8901733d468d8c5701ce325467f84270632339410a8035009600fc338867b0cd217ac2f7872519d2532c3858a37050e263c6908d4b195e052c169828f19f233b45ef87950eda0e6c1818361101608146734d2788be0faa690c25918ad34763b587330699346ea8d848919f13446392855d0ed90c6618c872517be1db218cd475063233b2686c32328c1342e03281b299e3126c2da96b88e0f17a42f58707230532ee6c98533198130163d685ce8c57017c3158c05197652b467c4cd18d1e1cec8794cbb8bd217b43928c5704b22f7c67688db2a9e1db265cc5e92841318e8839456981301f4a2b447f8bd217b4219847e8c5730143154c079b36360c29a8cc08447088c6c784a51b0d30162f4805f0bda441c1f4421d843a30142978531197530166c08535197d18ae65c8c63008602f402f86710cf21cc42f485eb19fa32540198cd109ae33d484280e1094e33cc7908cf917be33dc6cb855302ae14bc6028c0719da1e54604868f0e76473c47d919b0bea189c31584f299ab01340898ba899a32d5467c4cb9835a33b467c8c9f8b0a343a64dc7950b49318e02f8415821a515c03e812e8447129c2558d7e81fb1cc402680510aad0216025928c80bf35e464d80fd010a088c64f87250b0a335420a94b500be33c40c68d5b18c6120c07d9503209e1db220ac08501fa161466a8c9b0446327c01083d918c6063420a4c9b9a1a35e404280fd0b0a33546ad81a3031a318c6ba8223193e326c6bb8425197234440ad810919a215ac8c8946e99a317ac2f6852d0a66551c6b94cb98446327c39288db0ed9326e1118c9f0ed252d46a68021016651a25b5c4830b4d03f607e87b10b4635e2525c10b217d28be81f849281fb35e407e87b70b4503f63dc81ed16d635f46688d0d197207b40cf8c9b1a764ca407e8d0b042a52a4172828f0ed208b46bb8a4b05d654743f08a2e9937088c64f83b71ab6236c6a64b6bb02e50cc5b58767036634ec64d8d4c97270c0c432488d890654c22dfd49d207d02166bc8d7b0446327c44680851726544c2df4c8581f6120c05d81ed0b492e4e39987250e6234722dfcd770baa105602f8cf0810b35ec4468d211aee16fc1118c9f0e621ccc39284150aea49849da8c631146021464248a380962e4a2dfc52d0a5e280c6b940859af617ac2f680851ebe300c20984ab1ae502166bd849b010a228c2df4a038bd617b4beb4891968a029c5f744159a4235dc4468d7b0446327c39885e90bde4dfc2d18d27197210542aa81ed18c6011468d81510ad6280c6188b451122028c8948207038e078c6854d21911a088c64f87310e661c940b5951324c234848ed8cf09a43088c64f95131a423352693c4830b4134860c685a10906318a446c7310e661c944468d1da4c2356c687c7950b453346111937f193d22360d68cf11a3a35d46bd8223193e00ec08695131aee056c6688d0f111a46143f68d21009a352c85f8c85010653ea690cd7702b604f465c4d1d9aea35ec1118c9f0e621ccc39285d70ba633c46bb951324c219e433493a10b46168401081ed092649fc81f4d11a6fe32e2687cd75084a15ac668cd7b0446327c2968d1b2a3232e2111c2231a9a334469d81ad193533466688c63032234360d68cf099a3088c6a6803901f233446868d21009e08849948161220e0202668d4812ec6356a5d4c5ef0bda00e4b0e476b84420a9c8724223835a33c43b582230322318c9da8d788fa30aa4914476b99aa1dac0c78c628ed7520411180fb2079088e01982231a42011c6878cd11a76082c0d68cf102a60ed46b4876b051e0a4c64293070fa206b4a6947d199a234ec1118d210066011c687820b035a33c40a98d75076a35a43b58293190a0a3c68e92210936349c3b48d768ed735d468e876b0fa21f8433c866905a6094c6888d5b18c653bc6428ba919aa55d41b9848f1a731e541cb4d118bd217bc12982571f62342a668ccd11eee33c2668cd1119a2321411682231a42343c023876b006617a42f7930901f2342c1048d5b04ea5d8c1718cd5051e022481e8cf102a6347e3e887e1018133466688f7719e234460c88c629a1f35d407680e101ce34ec6428c6319a334046ad42238ed635d411190e519a203b40708d3b054e3212668ccd1067a32e40a58d0f006644a43f991a899a3088c872828f0bd217bc68887f30fc6334469d82a7190a5d940638c63093612949848d731a16410410a8d7c99a317a41088d0b1a3e0cc220ac4150e661cac2f587251aee106ca338cd08ed71dac6ba4a2f8bd617b403c80f3020203e46428d7518c6031424d84a5145d1dae2128d910ed635da68ec6e31a39347e18c8d5a9a3b1d9c6be4d1b8a5a17ac2f685310a6a35dcbc08d729a230cf48d48cb89a1f011c0228d21067a32e2686c1eb21060d3ca5c432b8e661c94c09832b2331342613a82e49a0b09eca774d01811a02ca677c22f0e0a193a042c0850bd617b4a7d95231aea126c2558f451ae533467418d7299370edc6784847908e43ba626c0dd01d231fa5e0cd1f1a912d5e35986b916ad2efe025804f05812dae3828b6a973735ac6774b9781e252ea5c9c03b0bde17b404a810d00592daec0b95a696b3064462c4a4d949a) (q (ReplayFast.packedGroup 6 0x5ac86143dd885a519a1edc0d3035a315a10ad39928dd034e06980e318c2034c071821501ba31443b58c5b294213c4638826118ca183c02f85e90bd6604c62c85f3161d068662a818b18a5034e10a80eb01a618ac6808d5e82bf4e7c3ff40d38bde08542f4930901ba017c39284f101a6324463d85f309ea057c0d083db067a1db21edcc8b190e1cc42f48c750aae14cc57741a181ba034c0af84f5190e017c10a84f1192217bc2f4930918f617cc02d805918fa183c215863311861c2440089ab04a653e20afc0dd01a613d4643805f042a13c464885ef0bd24c2463d85f3007203642f5843902be1c1c63e860f147a0c3a0afc43902be017c06e80d309ea321c1e0821509e232442f785e9261231ec01c80d9009a0594040822118fa183c0d0885307b6117ca2241a1836a01640f9415f81ba034c27a82150bde17a49848c7b007219c433c84db034253f401c80d30bde08542f4930901ba31ec27a81a1009a126c643805f09e232442f9805b01b21ccc3928c8b10160f7463e8221067a0204640815f09b231ca1eec05f078217cca7b88591002204c0e883dd0606148c4328c729017034c10a80dd09f6202c45d8c8290170854278842a8343126c06e8c8700be08542788c910be61cc42f48c75101610e464585570a660684618480b81ba31d402f83c1042a13c464885f300b603642f485eb1016322ca33853307ea30d450588590c1e204c63e83dd0442148c994808102d231ca405c0dd00be085402c80d90e0e31f4a7b860f10be203c8ad4707809e0c3a27ac21501ba034c2168c8d0e124e4a187d16d2651098625d81f481a7034c9da804b19aa00e404690bf020a0c3c1308cc0861f0854046913a81a7023410a80d3227507d62f585ed1e89034e0698039011a085427881f5198e338c525818b195907d62f782150bd24c24278808d093612fc25d84f50e661c9439892610ed6016406c805f07a219c498c87af005e033c1478707061e2804a7b860f03e91c1e2f48afb0b5e2c1227ac2150ed6017c2f485eb1a5a345c6c38da10be6183c58744f188761c1a069c215011a012c01c90bf0bde17a4984810507b2034a23fc3c107e9034e10a876b00ae016406c8d131a5206d413080d3051e1056406813884c304dc02b805b00be126c25f84bb180e360c09d83c10fe621741fa421581d203ac626898f1a7e02341ec8d42840f081c10c821b042a11fc698410b883a44a202fc05f17be017c2f485ed2a9e017c13085e90bda526c085428d8bd217bca43930922f9042e0858415051a32ec10a842b040e086423f948f30262d6464b447f8cf617a433485ef1a062134a3a4415851a10ac02f8261021617a42f6949b02d24d3c20a9489042a31640c68cca851b10ac02f826116aa13c408585e90bda11fc6c484f5293605a4634934f19b60a349bf8cbe89eb11fc02f82610bd217b465283eb0912318c634447f88fe017c2f485ed09ea0fac02f826116aa042c2ec84890322319a27ac10b08fe1764215805f04c22d542f485ed290a526c0b48cb9031a319a23fc05f0bd217b4693805f04c22d540858cd904c2017c5aa84f1085632ec62f8cef1016042c0ad834f18ba344423f885100c621e40c684f51942528c66b44f596aa2254a44816928ae32e49a7807900fe13d42528ccb18ee1b6c3718ccf05d61dac1748253199a0a3c9c248958936328c64984f5094a1b8c639921119312146405810b02b60d3c23f806310f2225445288509a2352b402f4c5d84c2017c5aa84f1085632ec62f8cef1016042c0ad85e90bda00cc0318879112a2294631949b10a3042c0ad805f16aa17ac6338c6509ea129436d86e318a23174079822d05d61dac174856b04a607b462d828f07e64e143198851189533be405810b02b60d3c02f8b550bd217b4a2b83eb00fa1224a50847f00c621e42778c67031a064465c447f806600d4018847f18a5202e405833d28d5336606c862b29420234aa14cbb9976105620a8c709977017ca568260882b042c02f8191031a32b420a8ce29973328c9a78cd898c706440854c5f9972017a130c05f28ee0982401c5e90bd6200a5c9c501302d200e0d3864e88ff3164a448c5e84c3017c2f485ed0cd2098433c980684c3042c02f847f04c203ac6c5426180be2e4ca2b80790bd25084130847f0216367c4018c0999ba062c653480399aa1fdca35880328c6364ca6484f1194e00cc6b1827b1a2608543b04b93972604d4604831b1ac5292e0268a4a981309842154b939812017a4c7c0e901c63172405c049008e348a401ccbb1b051f6e10390e522f918ae07594a688571c943b643198e660d1a085c05f18c6042a130d7b700bd042e315805f0bd217b463c954f021504562f485eb19dd042ea3b8cff0632339410a8035009600fc67a842710162f7c67b811519d23444076826110065474657810b217e023451b833d19ce2e4c9854261914633243ed8cf90bd217b4a4d83eb18ae117c0438260822b202c67a804b007e17bc2f6898f01ce315c046802d02164ca4405804b0bda17bc01f8cf5131e039c62b808d005a042c6578bdf19ee0c64672876b19ce06d40798cff084e08b4839842b19e614cc08a498f86321dac4058ce7008e33fc67a842719ca085401a898f0f9e203c6738cff042a17a4a108a4d22b5263e5ef8cf702a2525a405ccff19ea) (ReplayFast.packedGroup 6 0x1cc0af855111f623cc45a8feb227e1dac00b86b32ed65e6c4c1839d047e452a00bc01708164704038806f00da01cc0af8551141e1d543d1839d074228444e7476b8aa2262c50691b12ed6291a00ac015235601c4037806d00e6057c2a889b113fa1dac4c0900b11f623cc8cd8feb227e27e471693752ed227da3b5c01513fa46ac4d8873f00e201bc036807302be154411f91b113f61acc3448783247623ec4798753116a3fac4fc8b5522150056038806f00da01cc0af8551007200f461a801513aa1a443b58981047e46c435487bd050e27ec4e382c30d660e848858909116a1b9c31286270fa11dae61a91ab136215443b589f923824dd44fd86250d664ad442a88d7218d1dae61a91ab136201c4037806d00e6057c2a8913f1212466c95a86270f6e27ea00ac551002a27c43b5898111ca1acc35f86b913f6278c8a989f88ed729343b589c713ea27cc3bb807100de01b4039815f0aa207b49d789e32fa250aa472ca4d0ed6271c4fa89f3235626c42a897e30f49005661a89f5149a27cc8d589b10e8617943a387770aa21dc400a80170a5a1d54289851f0f6e27ecbb68909120e22d447282ed0e6e17ac0f689f927ca260261ac63313ed301e01f8a410c06293a5acc15f26ea44fc5234b55873a452a526c6a7007200fc228859d092d290e11f86a9050d28f64e787bd131913d63ca84f49477011490b4a11a5ae0be488282031fdd27ae4f591b112fd282e38b88ce93cb057c4f24a01a27e28ea4f2d13f26ea28ea4dad3751491217642e8496919740c490648c3834640c4bac478b9ca2372c0c78eac8aa3154449e806f00da0054009878b0366060446187b10b45230e4a881a3007600e440548098d12202242fc03b007e2162405ce532cb63aba3c5c06f00e61ec440585730f15202e00a80130b86420488b817e8f171ed43d8806f00da1b540d5807110be092488b83ab0f160af41758951007600fc0d1880b0b0a216678f96231ca5202e36a803b00724b546e387331016557c42c85a71ca5217e037806d035600ec01c8015002605fc4a881a31b8e202c42c8e511ca6157c2d3917b128521660c785231b951546037806d007627fc8d5885f2cae230c4c9855109ea0e344658a1b10b228d44c7c1b30346394a42cc633148601bc036859d146a06cc0d188589197274c01d8015002615d40bb81870f2a38fa461c9ff2cae18cc52189c100de01b401d803d039628d40d981a31c8522963a49268912b1aac143485fa35600fc03887b923621544301839b20312176226850890b3294451a806d007e01cc4f0850b07ae13a478e48538716471a428cdad1c92063471d484d82b2398a406c5b11f9d202e75685231c6d20262d8902290030fcc84947ff939a18cc4e847d1a6ea27e23dec38d09e91e2e03680130b8a03423b5d2d7002a004c0c047078bca232c40a91f28c6f10342ad462b938226dc2d789b483e3284401c803f2d3627942da8a0482bf07c404085a92be65434a87815f12e2136431589430b662542315c93d0c6e18ac4b44637a01e403422b859d0c665c444978957122a05fc3e28ffb07162482315d00d12a205cc49e92ad11fa1ff48d592f51241136649a85b512a10f6e3a582f127cd057e2d495f303e202044a4815f12e216ec49a81f10102543ca86862b129216a488295f312e224f44ae89290a220f6c26c46338e9a56ea26cc3a109b118ae0c092d68bf31d2c17896d889eb08fc35494c489b31d4c32c82ef23890fd685490a125590f6e3a291c483e316a4af981f112e10986027804b0d0219d416041f183e20984187c9450b7a24e2130c051009a16a42ad851503e724e42dd894c83e3014402585a9206e115c4a685af12a9057e4b889490b72250a05fc3c100c621849a883f4814b4c043a5950a81131ddc3be8394810b099c929405ba27e42843c54059860e39ba029c5bb2f6900462d3978f0b45002e00580d3035a32ba005c1ad0016034c39887330bd217bc052805b01a602946648109010a034c664800b007203642f485ef00ae31e406f808919d24c242788ce500a600440288a03085a0c3c1ee40538bde17a4984805f07a213c44388cc9007219c42f6804f0c6e00b496b8aab02ee33b457d8275176e54c2008c05f01a633cc1e08cff00a6016401b8ce7149a06d400887bd10c22024a7b80bf03e10296069800b02be029467a415f81a6036407080ed18f233a43e88d1c814b4ed467c408581a6002c01083d919f1016e67a80e101da31e4674808d00ae53bc984811d04a6016c0698ce50ed6339c0da805901b20c0c0af930a80b751249944057807217bc2f6808480170f6c072826109b20f74501800b1a7a32cc0728d410a66034c67480d92976039406d8c7f01b2017c1e88c990bf2063c0528ccf29d2126c907400ba6520f6c06d80d301b2002c3b5903d18f1002e99484d909e209841ee8a0301a6015c02d805901b2017c27a903d19ee339c5268cf3078214cc1fc955510be002c0f944f5a652034c06c903d195d0f7639883dd0aad13661ed80e501ce034c06c8cf51a7e40f4994426187b6098407380d319ea0394a058d3e84c303648f2843907b6039406d80d301b231e46748261097e1c24284426184c2034c278876b149a33fc679804b195e10e406c805f07a21cc42f485eb19fa156c29a8c35141a51cc8b682270656)))) (q (q (ReplayFast.packedGroup 6 0x2ab43aa89c9059a3da488e8625256e27122fac1f10d12270c290c3a50a4113663aa84d88aa31b1430e4521847220ca0f8c1f1127913662d9879e83e3258c95688f31fd607c4259c013123507c68d581f12d9a12cc3aa89b283e31b0401f86030f3212cc1d196cd22161c5c3aa81f11412275c34783d7246112ce25987532d9912ce360895d0746454c26c910a88174284b84405387ae260200bc9910c662622009d1ab0025005601e803f0d46182a009c4b300a625e400a840b0e821544037806d002601c4039815f0c120bac4c6801712f60e84177979b222624144c1900306d208cc290898b0da2080c88280d105751486038806f00da01cc0af84b300a618244c68551002e25ec1d0979b1212466c4bc82ef08161a1c00a87410be200ec30687530c4e193cb8e86590bea1484737401780a601c4036860905d612cc00b89910d0a1ab44c546098966005c3048053802e18ac20591b100a6258a27ad16f2215014e2a8807100de01b4039815f00a6234c7f5979b074225a43de892880a71a1c2a886b3047e13d43e8876b1461005e259840b239e23cc7f5885f11c608fc4798feb11f622d434780150aa201bc036807100e6057c00b913f12fa291c9ba91050c4a014cbd7972d13b925f62a8807100de01b4039815f227e1accbcd839d22962572471c40b0966473c4798feb10be1544037806d00e201cc175898d02be44fcbcd898b07421a144bd485fa3621544037806d00e201cc4be462b8966005420587410aa201bc036807100e618ac34788e32362217cbaa88f31fd625f60af91c1227e262a029c0150e82154450c805313d5238e315877f0aa21e643dc48b3824e26f242fc015007200fc8d8897d2d364d1c4bf898708a25e5c4c246618d661b9a315c40b002a01bc036803d007e18ac4db81b3034647a4799876510bd18ae4b486610da212cc315840b00de01b401c803d11c618944c7823f0d524a843de8287058606cc2a8806f00da00ec01c807100e6057c0d788b3137e273435986bf13d6130c8ea49cda21624343e48fe8937f15441d08928916700542a8806d007600e401f8a2d0d6622cc8ea89d920a212424c7c8e30c4a1984259862b002a102c3a0806d00e20bac4c68687130e00542a8806f00da01c4039815f0d0a25ec1d082ef2f36444c4848983116a4414ba0897e91c74dd4330c4b30c56102c2f8801500de01b401d807100e6193c33089bb024e263c51346618966154401c803d0cc225e44df823f0d521ef414389ad05860e844db81a3108d19864e685510ea612cc315801508161d0401d88e3149e2744343862707420bbc32c866110aa17d42908e8091c7154435c87530966102c00a806f00da00e401e803f00e201cc0af913f121224148cd88b511c61a1c31391510dca1b9c26e82c30922290c4be48e3a00600543a085e50aa200ec01c803f147a0e8417792db11c605cc50c91b3149a27724e6c4b30c5609242a886b90ea6102c00a806f00da00e401f807100e6057c1d3913f1212466c45f88b50d5a293c3438627218a1b9c372915103d60b0c26e89df09320ae2356c55100e201bc036807302be44fc48488bf074e4b5c12483650ea612cc20587bd147a0bacad590c48c5746c4304c7b7132112ce20584b30c12072c12980150f6e3962304c4b30816072c304825300de01b4038807305d6057c00a862b25c2293c0e58551007600f43568a47227e5f8c4e78ffb024e396a356c55126ea189495a88b1206a5f844e7868584920e9c9d6462b8aa201bc036807100e623ec479919b1fd64ad43128b588c13094c2a8879900da00f403886db059e0bac79b90071e7512ce129840b0aa21e6403680710c1226fc34282eb137a0b3c35689af149a1a9c31589b900da00e401f80730922125c2598f86937326dc037806d0f2a06cc4dac1a31dd51ab64de801500da00fc039845f07ae26dc28584e91ee91a1630487b7137d182620580150e82486c4798feb0c1226f42a8806f00da01c4039815f238244fc4dd4609802a1d0490d88fb116a154435993e527f6591c4dd440b802a154401e803f081626e431986030e92182445289bf137a18944bc873d0d664fea205c40b12ae00543a2855100de01b401e803f00e201cc31986030e921824305863b114a1a144c5899116ae1d4c4da440b8aa200f401f86ad13c6234c7f589cd0c661d24304863b14921d4c20549cd943e1ab4520855113c6235480197e1139a436c4f489db002a01bc036803b007206cc09380a7034636a24f4c6a713d1278e35689e312ad27a6037807300e201b45268a15002a287c2a885af0a2200e401f968b253e15dc4f48173088245143ca849693cb16bcbe8972093c7154401e803f0c661d243048c070c4a2752356c03d007e402c47d88bf116a278c4f287490c161a8c35649e593c6402c4798feb11f622d42a8806f00da01c40398a3f13aa18944f249e3a01623cc7f5855100de01b401f807100e6180c0af91c114011ab633786670efe094c2a8806d007a00fc03882eb0d5a1d24304863b0c4a275487c8a47073a46d447549d58d66431a4dac15f247512ce2598508914b00f401f88a49303402c8ca8ff891cb1a6489947d18c4a189c4da476b807200f437286e709d20b0c44a89de881701c4037806d00e6057c2a8913f0f3e292435991c1149d005e038806f00da) (q (ReplayFast.packedGroup 6 0x1744187812f23a9246e4aa81f3127216d44b6891b0ba222e248dc051009a14542ab876512352486028804d0a2a155a48dce1d0d421d3400e801f00d201ac90985ff07ca078413d967c91bb0e2c70e47eb8a661faa0f9c5cf03e6237248ace9b094a3a7a471c0671a1507ce0f988b912712386028804b1e5a38642528f2691bb173c51c8a1d13de16b445cc051009638ba45bd3b109a922cebc890a12ed922c6009824d25452296156904c898f133c2638682865b1d2c196485f81e240f2429c16329aa4d3241bc013210e4462419c497092a10cc07a8508812f12d406a80d10a12141404b86cb26411ffe24d8cf12d7216b458147df8fbe5aca3e7c03101ce1f3a3e8c03101b61f023e5c61110da12b23dec34b25560d1a3d2c75d0acd02960b580a48ed70d6c3a582f9277a4ddc92a95192cc51c1e00996af27cd1ab622186b509591a4e04a8ffc8cb30a541498f488c9f388470d82911c4918ce3468235058e096a12fcc2703961d0c34982ef046e18cc95a88b7116222e481a881d06de063c12f4633984e094c31286330f962e1c18193750f6e30a2319cc270d2630b4186d28b046e0bbc0e587430d2623ec47c88f31036209c81a825f061a063c1b7462b80261cbc8ac911a831300940c4460b8e960e24194460981be03946d346078d56091405782868bf3054409d45f58496033404f446d89d213845e644619076455487088ff0afa01ce32a878680e30dcc089834c80df092415c406d8d3619149a94053868e23841a4403d8e7a47f4acf4013a356004a01dc46d26f10056163955a8027014c315846112d22484029937911fe1f24009806d00e20054174806f007600f40d889510346391476c8307077d014e00a8962807f0c1c76c4015802a248201cc3a9233d0056230801500721ed45294039807e180c00a801300de01b401c807100e61cfc3da802f135245cc4ff868f00a6278434e969b13da4ab451a85f511e65e5c4c990351436539c22889d320ca1bcc2494053802a01c4037806d00e600fc30191730d1e004c4d4802f0e7e014c4c9878311f623cc433903529ce28d44e9975124f627b48748a1a8beb1cfcc1244b38322062c6dc44618f62118202cc0591f1d118600a8a3500de01b401e81b3034612cc23085298a523b72259c015146a068c037806d0366004c4d48993234a0b1477584638f2a3bca230c01508c227041c785f888c3005451a81a300de01b40d98013135200ec01e80710f6e294417482cd219639144e983072a8107c63a588dc802f1a4c383401580da01c4303863309661b040378073074607c4166846304724cac1de8015034645fa00ac4b308c608e41d186c1002601b4038860905d2005401c803d0c0e1aa414386770bea07c4166864f0d0e005c4848905250e400ca7389ba802f12cc0f882cd08c608e41d186c10f42234c34395bf0c4a5a349ed864f26560ef4b66979b0eaa127c2eb89e7144e4adc50240158966118c11c81f1059a0e8c36080152356118400b89790d0e539c41c915526560ef445a890d130e5a342eb979a88c312cc231823906ca07c416686070c661b0434694e327b6205446984412b0e5a3423084dd0cb2182c4ed4659807200fc353849288c746ac25981f1059a0e8c009806d00e2182417486070d82005401c803d08c61aa486582870ffe08cc33b864f0d0e2ab49438845077a068c4e54463922a07c434684b3046a0b34009806d00e2182417486070d821dc401c803d007e196479b8dd91eba34cc35681cb0be655cc2208463135e1a9c4dc84968d5b181c31989568cb312cc0f882cd0746004c03680710c120ba430380150ed6196435687fe8ed712cc0f882cd0746004c03680710c120ba430389ad0d5b01bc036803b00721e540d991e706e62d7232cc1f109660b34009806d00e218241748607007a072c3ca8f3a83e3004c03680710c120ba4303863309661b043b88039007a00fc51f81f1139e214c86589bd131a08d434981cb134e374479c8f370e0e1e543c984630882125c4ee41f18c0e18cc3048a3f0e8e12cc36091ab137a1d0ca7382ef107220dc8aa861d233621fc413890d0e2e27ec45992e3061a0d3c0f8915113ba293450c87a51459193e34383a30d8244dc85890ee8c570b34259461d85de4c7a305c4b3046a1b044d789c323e60e943d088148c131edc303c01512d117d6009806d00e20e3c17495f48a531e5477041f18c4a17cc3b6855d0a51005600981f10db61acc2fa80150c16182430e899d2356265400989770efe4fec31286071346072c72c461d8c160be40f885f5002a1874be2834f2e1223fc1d182cd237118762fa801503e21acc30e82c722ee1894490954912ae181e01e803f0c0d18760f886db0bea182c30489148c1b3f54b84460b83e21a2425985211251005639c873d0e7600544fb4609802601b401c803d00e21aac12182e9050d17d625983a3125e46ac2fa89050f865d54be389b08beb07c4bcd90ab21de1d544a185a90bea0be40f8893d12ba18244a490df126a4adc312863b2f5e255a304c5eb0efa493462089350e9242ec4ab45f5802617d44cc8997235626548de82ef03e2004c4ce975511e640d439e8689279e43cc8898977134a267c45289a321765ebcb44899a8beb07c434485210bea0e8c0f889c72eaa23cc7f588fb116a1cf434490f32156) (ReplayFast.packedGroup 6 0x68c3b0479d8ea61c5c2bc90e10f4e2c1a3cdc7550ea60be43cc839d0f3a461c3cd874715e227c44f683870e0e0e8caa68a810f2a1e4c0d68b07034633e479890170b9e279c4d7479b85f20e748c3879b0f3a1d4c38c870d16320e8c54092d71ff605cc62e8a6724aa2a5c4e48afd2d022c5c57197091622049cb1988fc93931c3438b89c898bb05cc3aa875315e22c64129869707361d2c383911515f9316e3c387850ca21c3484a4c598b5e1e9c3d1910b21c24af23f8cfed2051105644e88a122aa0bda105c6a526a500261788328800f082c3f887e10182001c004841498a305aca954c39874a4b923d3c5af12161e8c2d7890b221616bc48587a72f36316461c8b170d7e314262cc90b11fa16bc8004c4d885a12ec9994c398b5e242c8818c390f6e16bc48587a7182e47046264c3998b2316c3db890b0b5e30e431e92c52f5530e662d87b70b5e242c61c87a298b71edc2d7890b0f4e454c58c4c598b5e242c9594c5582ee2342629c71f06d531463aa86c115062bcc8828ad4989b5c5488547a78d721e9a520c2370d660b3cb709586905308e435b82cd0d124a1c41c88fb2e761c4cb844825ad7a3aba10fc21f2c7918fe2d58af683f707ec31f91a288130ef48d088e8844b1b3cb2190ed08124adc10082250e8627bc22c924f09b610ec07a91dd01011d0e95b90ed044a080420486cf2c8629042a9971b028a05944ec8a5109b50c263a181cb2e8a20a418483b52d9e2092250c65304721dbc34486b7059a1e1c47d88f311fe208445a8665206a1f24748829b2d1a56fcb1283bd07720384250820f2c69310634c881b10ce029c7ff4c358ee65d5a616c0b90176008495c4c078d124becbb64bbb888a55e25bfc64525112d66047817e96af0e84854890520061f0c3c2871320252d5683f95b894a70e749df4a4b8e3e0dba009c0131495294600990c2949f004c7e8471b80261c6a526c0132cd917f600985fc9493004cbfe4a4780265602521c0132f75290600992ee947f004c94a4a3d802656da51ac01321a928c60099336945b004cab2474f80261d3a513c0132d41287e0099588943b004cb174a1b8026565a50cc01327e9285600992229423004c8084a0f802655fa506c013223d0bd600982f48193004c0644a098026499a502c01326752806009930493ff004c8b64873802621ca4fec01328191e26009878893f7004ca0049f980264f024fbc013264927d6009929093e7004c98949f180264b1a4f7c013240127b6009920293d7004c80e49e9802647fa4f3c0132199278e00991d693c3004c8ec49df80263f924eec0132095276e009912a93b3004c87a49d78026435a4e9c01321a5274600990be939f004c7f1402d802600b2040c013010127361448245048605fa4e5c37307290c06009872f06020bfc1219294939348242bc49c78cae1974bd28782938b146c28a841293875e94b8449c18daa1b3410249bf802610e48ab4139829e04e24dec3a32a9526ee3a092d293731d0493d498d8e9626324dbc6912cb1095632b825493671cf49ff49838d0e260a458c09b116126c639680a48d5b138435649af8efa497a401c43b100526b639f830893531e6467849a784124cfa4bec74512f9269634895c488ff16cc9254417882e11fa305c2f30c1517d622c85f493470e9c50845fb841217ea4cfc5c31a490f3e28b83ce933b1714bec499b8d662dfa4ccc0db2ec9265e17e967a932b1d2c93843298e960ca24c9c5c32ff126463a593568faf1d043eb42f78eea0bda4c7c0232cfd263617894bc93171d2c8134989842253724c3c6752795197e3b9865e930b1a74b3b49838d6244da4c0c6c9216525fea2b9060865f1d2c197497d85de4b8a4bdc73f2a7525e63368bba92ef1a349f046dd8ee61b724bac8752c4d00160a8800492d319e4a6d483f806e20fa4b1c04f296d257619194e092af405cb1549518d1e068cbbb49498f86400c177928b0cae0da24a1c3ad0daa4a9208bc34d068a045cab7493d87163fea31cc6a720c5183e3a292f287cf004c0be867508ae5a0a0f9c0132d5e44e20d8c04b00a207cc269897503621734028804b08ae1354364949f0c72019400c8955128a24744b287552eda242448288b50f860f9c49884950c1e25b449e87390e265b2498f892d071a40fa49ec0510096115c26a86c912ca5db4484949f123a22d41f389310c72123c1e8890710fe5e744a0460faf2225021f3c4e92f8106c64ba804b00a207cc26985a9201e183c4aa8931129a06c44b69779127906c603380650efe0f9c0d884e903463caa49ed0ad227e1e7c4b086af2c8524d63a387968c1f07cc028804b089a1354367949f225e403c4ba84d30b5225943078909227e2582307c06500a2013c03488b5129a24744b089410a2244fc48290db0aee195417482cd2b7e3de43078f468c73199c33684d483e707cc4ba43e792da1edc4b241f38c72255400f806b127225640f9893107ce137c4a083d71f8507ce0f984510c72019400c801f00d60fa43f449298e4e155a48dcdcd1e5622e62328f1e8c7324e44aa85b51172246c0338051003624940988941125213944b2863912c224be89f89050f864a12494c925024e39ea45cc9550bd207cc49c85b5125e22e248dc91b125225b2497c3db0ba124a62f481f300ca00649b7903f07b6019403381ab0036))) (q (ReplayFast.packedGroup 6 0x37471a4e4d87663e8a6bfc0491afd391e10b82111cad052e0a58e31029e391a5d2cda315792e8636d8ba509ca2e82721c3b5076e3e6271dd3832b3538de207978481bb03a406e4e3581ba03b40728dc89c6710e442e4a3790e228dc5324e25aa92298a4bdc97b157a2a545548a7d16161a2ca88497b89d229cc54f8a8b12f62b12711c66f2f6538860a681591d25386e08e89d09c3357cc9834e15859e298a708cef30dc63cca6e8c6e32c1637426e5cdcb1f11381616697c29c07135c2698455081d34ee0758d3a855b0ab41724b7982a62de26fec7791bd30dc439b4ddb8422085c76d4dd9a84600ac0db8762837706ec0f38dd38bde1cda6e8cee90dc63c0a6e5c3b71ec103163e89185018936b60228dac9b8f013c11080809b873be41838edc8c7718ec31a4db98bae17647c24dad8086380a426cd0b1099052e0aa815302963a1a6d2c14d2709335e0258cd681cf089c116832681bb037407180eb1bb503766e180e71ddd036e06e8e1101b6370a6d1c4e909ca2ad26cccf5107663daa6bdcf5907663dca5bcc159029a38ca376c04b01de0202375c227045a0cb206ec0e301ba3692328c6ed0ca21baa595c2cf059a2caa42ec85d0a1523068e7873b11812c9616782cd16492dc60a98d7a96df1b6c5b78b7916e136063bc952084af095c5324d7f808638126bec0df01ca368a6bdc15702963a326bcc14d02b638d26bbc5ef0cd21ccc947832c821701240854d7585220a546fe4d7381f6142a352c6a51ae31d248104d6d8eee1dec0d68d6d0b4633ea6b6c77b0eee35b43bd87770b46175c6c64d6d8b4636720b7c16f2a5535ae3bc86730cd61ddc3dc87650e1535a63bc877b0b99357e33486790925356e13895e09ab3084479e448189022c3a6abc0ef29de09047f34d4f85f227b26a6c511032d21467268850800f0a4c0034d4b8a860d026a4c1a31529351e0938a769a83068c5314d3d89ca40c246bc8d72e8134ee06e8e229137144c44d97589a6708dc34b967106d12c9e1678b2688cf1a2c45a886708ce5cf43724d318e8a4b42696c74b0bd64d6a693c9d3215d18ae399862a9a471d2cb6e4d218da24a8268ec6972fbd23363b984e9088a1ba446a90db2e6a2332528c04b14a1346e113826f05d509ae13581b903c1345e08484250ad5344610d803302aa4df2685c15702b605747234d038cf219c426a40c3812a026c15e4001808a0afc06180010f8133dea3884cb2b25085621d9334801b14cc10a800c909f107c42784ee87cf05bc2b940719ff64b5c17c8249075a1b541a2834d05720b04038816301e60f9c9074cf58e96498a62dd23d11e6316a204c39f081133c622d8cef88ba28c2673c6d12b7921f6bb6887d25e133962af976d0b6640ca66dcf171ce2062c7644c7182ee2aba5a7d60315652d263cc8b4318e22d2a5a1cb490b5e16cc5a14b49969e16ac5a44cd989d2410a66bc0f301013336b878aa897a718fc5e98b0c8dbf0134027834a85ef029c3468237088a583c0bb889d1142219c40d915508d6578c36f82f69993150c1a34cc78a860d2265dd1891ba532e63a090252b9906ee0dd81e696f71adc35a86b116f531c62dc8b4497a75bac57c4b8f98e23c125bccb8f09c22de22fbc7410bed2f266f48e6d03223c325e2c5330ad52bae2368bc917c111b62368bc709ca2f1212fcbad1682097c5e9463f95d618fc5814aeb8b6616bc5754bbf8cde199c5df461f8c76187a659ccad15b22c342d88af6995b50fc2da85b3159532964d485af159932862f984232645325e15884b50d05292e80190db02ee4abc2bc86631495324e3a582f307163562648c6550e2215da641c6c9283d32063e3902a98ff068c92e4c7d8e8a458a63dc58b030131c6bed8e6498d34ddc8388c5c8f3b111434584e90f3a15ea633c515208d3196178835b2552438c95d4c6385de0da2526c45b149923d62ef88f50f0d230e2db84e511853186b4c874b00f608a4a85906e98bf4e8c4c54c5d85e20d6c1964bcf8fee124a5d5c23527852c5e3598237059e0e84a718a41264e234c9cd4b118e8a0bbc88949a38da209241d3820325ae268caca809505812c3e03e9272846308ac118832c93930d3c19646998d32429a4afc69527ae48324adc0cb05ae5c5a205c40b2ed9220e1d090a9200a4b6a415c24117550f7ea8083de88370114a97841b242915ae0a8856b232217e23cec5df031a5d4a3cdc5150b821d0a1f3d529028d0f5612492d7074e09841f343518bd21d2439b41978f4e16bc91c40598ea6065c58c805925ae2a04360875515e21e6c17c870d0e2e1e1447c88f310fe3fac88585a906a22bf428a8e150b361d2c3a48451152e2c3c5718ac1024e59021a8c753032e2c643cd870d0f0a23cc7f58c59160d065e3a9805925ae2a043aa8af112c21e6c17c874713ea0e345338351032e2bf21a8c7472dee1e5489c41978ea62c1c3f88c5880b305cc3aa875315e225843cd82f900b22a5c3a5870715fa0d443ce40598eaa1d4c57889610f360be438c870d0e2e065c02c870715fa0d462d78b0680b30c0c3a387490eb21d7458c8b0f15c651e43479231024e20ac2f9805906e639ca0cbc1730eaa1d4c578895f12c21e6c17c895b0e321c3438b879d15fa1c1c3a3874916322c3c5718bcf0d1e2c4491881270ffa220c1a9835107aa065c0c9852701c6) (q (ReplayFast.packedGroup 6 0x27c3d885a32bbd27ae04f87b1207647944b1c5a72bbd186e36a82e91da9047604f86db0f5a1ea49c787690f62047433487330cf619e45ef8f03299a258c837816b137e124c81d91e50b4e0c665e08cf8823b1de405287b12076027c8f2811d0b461614428411da0764794aef809f9b4a027c3b2831903da2f7c33c873120764e3c08e816b2a2604bc30d801100423bea08ec6db013e07b43388da50f5e1da42f58765063209ec2f697810cf21cc4399832d13d610e49c8857309b6059402b89cb023927ae13a81ed0e621c944f585a328f9369604f876506322f7c3d6903b0ed23a046d2959d26013a063d6873329fa0d1a6d2c27b03da19e43998f49011e1f4c77d4319813e1cc43998725063236940b5951324c207b45ef86710cf217a4334857308725fbc249859f1b3e362ca3d8be904de60226d2c09f03da0c643b4938f207617ac5ef86790e6619a42f791e51b4a124c21c857302ca37f26d2c5a71a53329c635819119f10c6604f8bdf0cf219a43d6903b271e1da418c816b0ae610e4249816b03da094c3bc86db23ca4c042d3937f1ea20c8c005946505d233e41478cc11a52344c6d28d9e86331eb404f81ed17be19e4334831929fa53fc2498e808633027c3b487ad06313a063b487331e92604c721d03b23ca1da436d94eb0b4e398a6bfc0451afd37f6af994409bf310d49b44b8daa9a060c1c481e4938337e40c88e80813f1b6c81d87650eb61ec404f89c104f609b41409343171a37f433a86d330063d8471987e90b12168a719c435078e17fa6fec7790f5e1a0c2288f36971b1de42b387a91db61a0caaf83772b41270604f875b1c86270488b8b8d0daa1de435596ab2bcd2e3672189c1013e1b543d7875b0ef2159c88b80a5271e1d947f286a51e3a2e3413b96f4971b1ec43b48b8d0b4e272c0c185930e6a0cb24e0ce430ef2027c81d875b0ace1ec43b286db13821aac6fe86d3089a4d149148ec90d065fdc105824100a250840168e330796168c0f889ea9bfb270436d938f20760ba4721809f0eb61ec4c018dfd0f5e0dcc3558eda9bfb1de49c485a30b1237f44f549c1a71e1de404f80a50f621d6c3b289c10f563f9474f4f95aac6062278ec27d1d923c742c895e69d3f1a944e58c5d04fa3b2478e85911e6d270681d86db271e0ba472187790eb61da43b287af1046199c33b8287138210d4b48857303aa56340b2834a9c87027c3b494ff0f623e1204fc75b013e1b543d586cd1c864e3c0e7c7690f79027e36d903b013e09b43bc82810d06073ca8091e50eca09d474f8479014a2de65ae8b791c221b8c7c4ce7b03163b3a74fd03b01693a4e1da8f94839f11d4a75409fa71e1d6c3b4876520761de436d81cf0cce19dc36a87ab05d20a1c04f89c18d4a3c7439a834502df06dc4e0409f8cee1b6c9c7903b0daa0ba436998030f521eac33a87b10ed21d940b78c51086a15cc03380d5013e3a4c74f80110b460f1c28e8a4707d228441ca4e938b4e3a4a0e7d38f0f6240ec3bc86db039e3f9c7f8843929d6600c2b986ab1f124ebc226806705d23b24341860704823ff64e785a29fe3073c3d88ff10d56124424984510b453fc63d8903b0ef202948f285a7101738fc4054fe7839e1ec481d86db1fce1aac71985a308a21714c0184929c6738cc2484fe78f62169c7f34fe984ee46fa4bdc6db16de25ec1cf8aea9fcf1de43b287690f621eb481d86db29d63f9c0528f490e6a3d863ad8f609fcf40ec13791e51cc53c766918dd29cc738444ba8e631f3538467088f2a839f4e3c3d8875b0ed21d9481d87790db6314421a8fe50ae6059478e85ff089e4e1c17487b118ba073a71fd1e31c7e06346d84f1d8ef23b241e283e925123c727f2c4352d220f9410583c51d913f8e3bc85669fa3390c3de4fcf8ce2272c3d74e39896638e27e1cfb12fa60daa7d8c1a3155137f633386770ce2348c14349eb872a0c1e18387330ce249841b987ae860f1de439b8dfd06ee56cc3d74259860e35220d0c2590342315a0e7c39513d642ba0d0c1cf03413e665838627160938de2f686791c6d3e46b9480b48cb319643274f8fa8a6340a7c4c44d2ac13e163d68f209ebb41f40f24f51814a19a4399867b1eba3d3a749cb7916ba3a4c3718f509b97372c7834e4d9c9a3c1a7bcd6930f793dd60c88dee8fd302bc05887e89ee73a6c7de4f618f6207c480b83949e930cb47a44f5d86460a1a7accf0301493d461da8fbe9e9f04b47a4d5e507293cf60d189549e774aec9ac91969e7339347954f378ace0dccb7d4f21a77a3c76591839497d32fa46068be909c22fca781c6690cf60a2277dc7e901693b0e733818b1d853b7e77586e31e0d3b7633692809dab199cb794b799e663b540c58e8082972de40a54edb8ef25ab2764c26924d937260c78dc89c8705946c04d7b9c8635ea756c3b7076a3e4274fc6ab0929369e0c88da69d371b8c5ae4e939c224fca746ce8d07620edc78c4e8d9ee20ecc77a41b98372079a743cf371e9e0c1c72f4b2387522212258c2cf059a2c8a13fc27f09612e363368b8c9ce70b342044e719c9a4fca737c2cd2bfd39b6b4786e89c9b39347c44e639eaa1b8c7214dc39b86392272cce591c9d00fe722803f1dd12ce6344868d1671396e34493ef26f1396677d83071dbd395e113958305c938d613782e49ba7508c9ac8dd281bb) (ReplayFast.packedGroup 6 0x3a747cd8f4b1c520c660a7800685331ec43bc81b320f21cc4a658d5f0c3600446bd8d3e816f40ec04f82990fee40ec14c80b723ca1d6c3d887650db6600c04f938f05d61de4133839d02e6577c2d1858906324504a4786890e6e0bb41bd8fc2816f02dc14c86db2076600c9c797f30122027c3d786670cea12340b28081086a2f3a3dec7b1060e0e5a05bc09f20761ec414c87bd016e479413389628f7b027c3d8875b0eca02443d78667091a05942b98435204231a45d240b7811e02da246c0910f5e1da436a938f10461ef214ccd99013e02443d88bc11aae1eac81d87790532123481f80110e62540214cc09f01221ec493b829910a136965ef84769b33027c3b2927720761b6c9c782eb30062de26c0cf891e5535ee1db8f9a9127124401284531125355e9c7875b0ed202443d788230ce21b547e84bc1813e40ec3d8809123ca02ec14c8962974b40ec8f280bb0736258a048cba501221ec43b487650f521eb404f87d320761fdc90794ff0db64e3c175980309221bec91782bd1ef12e9604895130f62024404f87690f5a40eca7f91e50fee3c844b14a2fa7e63ab46cc40918f621d6c3b486db2076600c3d487ad013e1de45d2809102d6314405280d5825e54dc6af4091a076479404894ef01aa0344125838313d30e5c4284091a076479436d98032fe61de45e085a30b061604048816529be3604010866917be28ba048c9e9207e12340488d3baa020e0c1cb897a93d321444f4965f072d2f063bc85cb203e44e439a9509068d2e9681d809f0f621b6c9c782eb0eca1eb472149eb9e1622de6f3818d1d8d11e623c8ef2896738e4259818d1b5520de0c581911b7917ce6d38e0088f337740c88e6088ef19a433c848e86570ec477543278cd219e424b43199dbe3c3a14cd5cf072d099e1b9839682df0a647a3411d8b0a169204fc11d063202c404f87790ed247940b79301014a1ccc1948271302905be08e831901624794bf9938f0f621d6c3b48765013e1de436d816f0da61134195839d0f5a5fbc2b9816504ce0c9c23b93e914065244bfb4477a1d6159c5ac43278da61de42269339271e02c48ef949108f1099e3698779089a0c9c35580af106e1a0c13384771c3217ca41bc7330e62386a2f9c4830db6113419384db14064e348758f0b046645046a486892e1a3ec223bc6d30ef2113499c80af23be5e14a108dd90fd2355c7fe432b8da61d6c3b28779089a4ce405887b10ed21aac36d87af2da2168c19594fd097e11dc3bc8267212e4db4a3282c088ef1d9436d87af20a25a4ca7e875b0ef24ce43b489eb0f790cae22687e917be508445b416f823a0c649c7875b0ed2027c36d8477106e05bc3d5832b174a11e6bf9938f0d561de49f4856708f24dc48328b5888f31aac13f85f324a2274a195c11d106e1b6c9c78ba502de1eac08e88370db60c64058980323ca5fcc3d887690eca02bc04f87791b9660547b984790b464e940c4c241139d05be08e883708ee1b6c18c80b130064e3c3d8875b0ed21d94057809f0ef21ebc33b86750ce21b5484b93a702de0cac7f181890912168c2c4817f20fa374a0c4c7e9086a0fa401595631eba0622195d38f0db6425c058980323ca0cac6e58e9b00221cd41a24837823a0c643ad87690eca027c3d687a90162479436d938f2fe62f04c0186ab0ef234eca9a8267212e55ac41b4bc1978233b269dc779302a0cac6e586e31cc611e4775832704fe3a1c6a449eb847e3cec142497ba94a33b2352ca0520dd17ce0f2935904fe00ac01397bf0e6d11de08e83192fe61d6c3b48765015e1de42f486a504160f8423b81d5267200b43d59086865739c46bd8dd11ded0c6608e809f04a61de436d87650ed21ec481d938f29d65fcc195816b23ca169c18c85f30f5625ec99689eb2a3254d484b90c9051e186c7838e211a763f647a593851e8525ee0b585fd0eb61344269866d0cf2024c22a949116aa41fc928802c8be71ec42d3934f0db61ebc8b086d5212e17ca18cc11d0f620cac2d3903b23ca4e3c0b585fd2fe61b6ca7587690eca027c3bc87ad0f5225ec2e285f32a6a099c13c8da50632131a6d2c75b0ed23e3c26a8b5514120ca24bdc09f0f5a1ec42d3903b23ca1b6ca7587690c363ce2195c09f023a1da436d903b29d60cac4bd87ab24ee4e3c6d28f91292240ec3d58f910ef21da4c0a93b09b4b027c08e87690db640eca75832b24ee4e3c4f58ba5abe6425a4f5c61b1b9525ee9c7903b0db61ebc9f886d5212e49dc7388b6f26861b6c97f8e6f15d50cae36d903b29d61ec43ad87690eca047404f87ad0f520caa2f9c59f1cc50cae81d934320761de419585c50b3e479473182792a3602d47c7950086571de419586a5207649dc2f9932d25fe169c05a9139012654041938279284a25ec73845f38db6167c7318f392a6a2fa47d58fbd0be63d02195d6911bf24ce2193d06f064e1ccc13f411da076047436d938f065657cc174432b813e0cac3bc8f588c37368c5d284e1159d0cae3b4938f2076027c3bc86db13d610e4a7598030ae6186c1749505275e0caca0a461b813e40ec36d89eb29d61aac1448245271e186cc01844d1e0642bc3bc843907ce1d6cb15885093d7047436d809f20764e3c30d875b0ef227ac3558da508a2124c5ef8435270e1a0c2b982e9048a090403389cf0ace27326d2d03b23ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d943ad8d6b16f251f439b85670ec52de63b28b789aef01845bc4d3f8a2a558cbfc85930b2a027433c877b0eb62922673c6db0f7133263f181829413134c47384d700a228225e7cca52d711f463a990d0890b1d9406281ad1a7d031636d875b0ade031407d9391201e1214700926f0c1354a43dc42599aa233e465382591a25121691586db0ade03146b98485272211d407d86090f721de436985e28c131f4436d856f018a4e446b9848508ea03ec3bb838b0f62052c2f186d7097212f430447d18db615bc0629391201e50b46b98475079e121407d80890bc61b5c25c84bd0fa21b4c3dc47d181124ec43ad81ad0f622d746be87d1071a1fd43048b8d809a150c5244609875e427a2f1d5010c1103163b2856f0db6031471085e30cd217a43998bdf064e0cb442e850300ee403c5c68d768bc7388406286db0eb61d942b78bcf0716178c0c1900f0a052f3e71086db018a1ee40f08cc91c222f3a664c5c3259e060a2f1c89f0f260e2caf781830a2a114469185ff092d07862a181f08297150cb6a40c78a7e5b52062c1ad0db615bc71080c70a16140c07a85e3201e060c1b98765093606b43ad87e30a8615040a580c4818f388404486db0eb6377c2b380c71afe02548078180818f377c710875b018e0e544e587e306ee3322063cddf1c4206b43c980c7201e11340c1838d135e381423c40c78f26377c71086db0eb61d942b78509270601940638e11030655343f1838d13ce07847198496818f1ec43c981ad01b61d6c0448ddf0ace117c0b9852d0a7e151c2e790770fc6163c418817f092e2ee49a286af08f2339c8f383b5018d339e19f83af19ce372c6a4882f1f62068c4418753160d38860d6880a9c370d6c4e54e11a01e501c2814e0982d64c041c785be8cfb1ddc052466b8eb605ac980812f064600a42ff8327014a19ac33e84969bbf2f7c19341dd83ba0e4a6d8cbb92842145c2ad43fb886a0fea6bfc0f530053446178839091cf134c8db87ef8cf219c426b47e38efa4a5a3ecd6751b99031e7298dcd1c2e3a3c06388e68fa31b6c5968b310b5e2caa063c7ef0fe61f643f196b3058e2662062cd7f0c1a11e406d91e704321f446ec85f3083a0a5406380c50fc2377c6888db08fa33c9420e87d09c0356c40f687770ace023c3fb838d030d1826304903e96931a040df89d88e5f1cbc39980a496872d245a18b529bf33f5c6fb84651f91376e6ed8ed904263ba26eccf751ced2db61d183a116d9374603b81e29b97052c7478e17000e3b9a6e4ce8d1eae3e5c1da8f009b7b4cb4983951b29de1134b884661a15642c43304db58bda17ac33c86712f052fbe5fd8bf10b722fba6d7cf351dea1b8c7964dad94620d126d5c18b19bd2ca616682cf1651369e16b82d5010136667358f0b03163b1a6beced31cfe062c7984d7b9bee3b4c0c68f309aaf0194a7581b0917322e46e64d3b9a763caa69fc4790c1a1b8c7088d3b9cf606446f94d398c1256c20edc1db0415328e54e8a5715362a2468e8a6e98a304340c34a0394063f2a255c4ab1e612f061cb839504f60cb24e0c27b065a272a306c9c11e651236344860c81b7123406d44ab9e4a12ac70b4a03895638a241bca031c7a20dc7554a03940620dc0c68dae9407372472749e9a35e4c424b1c46d04722dba0b8c1710ae50fde27284eb07ed0bfe17f802c8ec7023c1bb817e8cb329844d98a5a8c9f114493e46098d5609b434144b389663a8a2cfc44d293d12360748d7c87db3dfc1f680df1c510c6606f831887db12347bf431582d657ec1f6924900520d4418a813087cf09d4ae1437b859a3a4214cd47f194505be32c864f02de3dba0efc383072d06f60ef8c5c813f0c4c9194091813e05ac4b1809117821b4c04f816b0ef204d4097874b0052044408790492f02134433c80a4819f59545aa409f81221b4c04f87790db61824067859f087206f481d857307ce1da428594f31fba1d6c3d782991a726054b564299889a1b4c3bc911706f60df491490631d06136a0dec0cf012234ec4f480910da618242cf80cf1a761ebc36d84392076142c226809f0f621d941f38f950ef2136c5018763037a4e3414c459f819e182404886d30ef21ec481d8d3f0b3e1d9403e875b0f5e57444b4809524520acc1858e372c5527a604a818302fe046cbbe4969a83e25a426b40cf813e40ec04886090f62479406795d12be64c1c4f440cf8122182436986db019e10e404f903b0a161de4bfb8a0321f6314481d87b123ca27a2067c6092be6182404886d3013e1ec43b2903b23ca34fc2cf807d2ba2169c22684d123be1de406793072886009404c87630d4641c462e839310a134fe36d87b1013e40ec9c782eb23ca1d9469d8e11072e58e46a04d3b81221824ae84c51a4a64e32304c0910ed21824a7885c5179f2c8c0c147d19b5a3ccc77f8e8f1c2e373410d82bf0fa118263d680910b8a1b4c24d809f0ef21b6c0d687b12076168c9c7876905d62f0425f94fd0872142c5ae8609090a40fc9298d3a8c13052c71f86091b6a382475d8eae9783024404f903b0db64e3c17587b10ed21d942e285a3035a1eb47314ba59dd64d9472f4963887215ca2cfc5732fde115c226859e85330e5caef40b7859e2972048c0b702d64d3c81d80b702d6027c2df938f207602dc0b58c510ed21d9436d9803013e0bac0488298891b) (ReplayFast.packedGroup 6 0x3cc6d2885d04ea16fc105c32d073503ce4e595130dd5031e36d8061087250a404f810100be0f44c0986710cf219ec399866919ce07b466489ab05ca371c3ca885d1c1253bc196981b0581027e04f84e1201e0184a0582a90eee1d1c052820b07ce031c29f8b7a818f082c1548747013e1ddc06380610db60f0436b83fb079e0f1402580f305460a9c0668d1b0f26417c5c684c50ab61cd428c8b48878b1b5c47384d309ae1cd4028845914910f06030820b07ce0aa43bb80a5013e1384a0586db05ca0e3480783128417138410543138306202a04fc2a90f621384189853f05521ddc06380610db60294a05809f04ee09d41c6826f078a1d6c83b856f0ae2355c1e0846c878b1254248875b0eca0f1421a85fe813f018406382a90eee138418986db1fba15bc17287930eca1d1c83b809f214a162c29f85411aae0f043048a1b1a210f06b6a83c08c131f8c688409f844e027a302c2ab075d15062e7831385521ec41548777014a1d1c27080612816031c10583e70f261d94189838f071a1504236d1e71a7612e41d0846c8a83150428a97f90b26558c67793e68a830e743068d3b101647543708ba12bce0aac23684b913362dbc4b188e91ce61874993883b0bae1c5c24f90e118165c7c5f3431385520184a0584e10eee029410583e70eca1e4c3a3856f0a820e2c30282270626348c9f3851924924a3c01181871015181615485410eee029462e45418552031c030940b09c21ddc052820b07ce0e443c78d3b23aa2f3c25c420b8ade0aa406380610d4e1d942a0827504de082c1ba454185521d94353856f0eee031c03086db0b16429411395351a36027c44980650a82075c4f783508a83031c36d806105521d943bb856f0d4e162c8529535271215041c88249283a0e9c72b458b86ea506c9e28025177257022a0ce3505ca082c13a837489c31e5415443c186e20f041c8437586ea1252154c4e10db6182427080c700c21b6c3dc87ab05521ee43d6875b0c0a134c2a0858a8807100c01642a9942e0aa4a7a46058e961ee43d587791411162e0448de90729138606380610db6138428a86e504ee09bc13a875b0f721d9430285c3060e420469f95ef0b4e162c5dc84928dcb0e6cb2a839689c31b6c3dc876909c2151c7c244e18db61ee43b280610aba138436d87b90ef202942d180612816031c3c486e50f5d1e2636a8d0927111b96937880b04ea2f7c68444e18586138435786b50d6e1b943d78a75054a0c2a270c61b09c11b9635886b515a513862a48ae70a922b5c5808861161512e66e584e109ca2faa1fcc3db07290dd62279612855b1a2485a93c8818f018436d8439272a50a422686e50eee1a9c06384c11fd20ab2063c6db00c210e4a149395089a1b9435387470eee0fe425e90771fd21a0c1ba80c707210fe636d8061087250a49ca844d07f21b943538cc90eee04046bc8789137e089c85287951b62125c13a93c5097227026bcc06900a240dc17442a185420aac3414cc99fba5c4496c46e58db6018421c94290c121b6c0308439272a50a422687b90b8e1b941728bdfa22e0e5a2a4c6891faa4f221fcc6db00c210e49ca9429089a150c2a3854907f21ddc3538747278e270413a80a50f2a403c5bdccc91015270617282ad206d0fe61fc86db00c210e4304942887f315242a386db00c210e49ca9429089a0fe417287b90dcb1de43d58fe887f30aa481b43c19b4e0eba0fac6b30d622c6a030c6db00c235e439287330e6219c45ef87950f721da40fa85a30b8642049fb87bd0b4e544c4e08d5e83eb018436d85710ade1e543b487b91af21c942f5866917be1d9402f80370ce21cc433d852d09ba4e4c9e38e012a261f4c2d185a70f5e49643de845f13960a1c0ec8a510102036c27c81f507f20d0cb73948716f61b9467f8c951e3633cc1e08cea8dcb17a42f591410d121e1c47d88b50dca068c7cc4e0180c21b6c3ca87b91af219e46efd6db0b450f060aa83c09b9713a42704dab889a47e26d2d0810b4521862d693fc9027227c2b3818102fe0ddc9f347cd8f2a169a1fcc55b0a2a168a1e0c0490f9a018c409886107824e041fc4d7f821251ba6bcc75b00c21e542d385a30ef614546bc917b0b861ef43f18567072a348c303817e9af31b6c8038060864f017c1e89391064e140a6bbc6a32bd535ce08992ea9ad7145480f4ca994620d1a3ffc7ff2d72329456c46e38dc6362a180c7330601270e35989c2822f1cd408b4c8d84424322426c1531099230634788c0962f1a2c58b4c158d125d025bcc3a72261289e1d190fc8ec704643b14a199f1e1fba507c1531af11926364974c83b719240ed43cf88aa0f3a439c6b7250d1f2e1d38a0e8e5f1aec3e5466b8ef6289a31bc17d143118a63be887289c330542708bfa818b32a46d58cfa80c31da403080c51ad602943b2947c862b173c31b40c58db60314281856f00c215c43b293c71ae6142c03b80f5062a1ee43bc852d2a261d6c24d937f2a16330466e8cf91dae323218ad5130eee02943c983150bde17a40f6928f146e35043148485831a31aa062c061278e1b6c3ad8571018a03ec704812f0e5e1ee40888a2b208d031603087650ade19aa030c061090a03143b2875b1ad62de40478d77291634fc9b0954d28fa27bc39b4d779b4a501cad14b79818a1d946bb848480c314fc2428061018a)) (q (ReplayFast.packedGroup 6 0x168c0d6944a803f15c42b780cb003e099416d874702420b7cb7b85fd04c90b6e00f80cb0ae215bc09082db05bf25540a542db84ca04843da82db0ade15c4065801f02420e5c16c826f029626840368a33125a28e48458a2284cb007c03082650f6e2c22132c01f15be04843da801f15f2157400f8121161a032c132877d0a220b7c39e92ad0c1223e4479887f1fd614941e88603159e454c5838b05227e0f5c2d4898115790b7e00f8b0a8583455469b4265803e032c2b8856f024225540a587b7072d0786025805109a50486160801f83c21edc0f08121019615c42b782df0a2a5954183806513265fe400f85c10362141437b901f06f2415200fc56f0ae2032c0f0812105be1454b2a8307003202cc00f85a7073611443be826504de557c380806d17721262183c14b07350b7e0f087b50b4604843be80a503c2032c2b8856f0eb61c2437a86ff281606c49e2814b07364b3c17986eb19ae239c3ff91d483c304840f080cb28160e2c3be80a500c21e542c541e18242078416ec3070f710b6e28a965507350786090877d019601842ae82db04ea0e2405285a328161ee4405926f2a52078216dc12101961ee41729117259e0e6a090c1210f6204843bc80cb014a502c1ca839704ea0b6c28a81f085b7168c189412182421edc09080cb0ae215bc16d839705b209bc0a5806d125a25b448e908b12b10b6e09080cb0ae215bc1fc855d05ba0b6c57442dd85be0b844b842db87262c8426282db05ba25c2262c3af16064ab447c887f0e7a1444292852707a2047c3018c68886b0b6c16e8080862b0e5c0a5c2df05c20202090c06115ca01843dc81210eee02943ca85408243032c3dc940b0eee02942b780610306068c3b487950f26202c262953504ea506c9e2814b065a0b9401286d70da21cd418a40cb81961ed409082c180c22c22090c0cb0f6204820f0c2c115c9048606587b50242032c030830703c22b92183c5150b861d6c18341e18242032c030855d03c22bfc8a78b1c83c35e8c0afcaff0b5a2b52090c0cb0f62032c030815f02421ed4572415f819614542e1899302be07ec52683948243032c3da80cb00c204840f084350bce1a161d693bc8bcf4ab447988f900c22bfc887887f0e7a07842ae85112d16149c56a811f05e20d6c62e83490b8e089410f443580c22c72090cb1d255a23cc8879035155e048454183c5abe6171c56a8367ad162bfa090d4e71531032e09087b701950ae61d083a314e107ee28a875083f32c1c8e08a7c83b71d4c1fa415f88a214543bd859b072a0e5c3a58d230c0e204a065c0cb02be1d6cb7b415f87f2032e09081fb01961edc56e8adf0b5e2b9c3048ac922a61b945718367156d032e09087b70242076c0fd83c50ae215bc58092ad11e63fac21a8acd0d92454c57e8753227e43bcb66839d14f6092485182b9019607e40af44359352440c89f83a315fa1a1453d43c5824207ec1e285110aba2c2c3e88acf0e7a4ab437288f9157a21fc29283d107ae180c58243c58b5e10d48a986e5078a1e04932875315810f1658c85e7158907ee57487b70f11076e090878f03b61edc56f8add154601cc57341db8f1e04843db83c515f21dc42b8856f0aba1f440fd81da8fa3182458543c58fa20f145808acd154e4ab48a983a111e6240457e43c58d7e26a458083c5154d1f463e885af0a221f5c0399265153d1f5e55889e515891f4637284358b9e168c21a478f95d204843db81210f131e245868b030aba1444590873d255a23e443f852507a22b6430186e5162a26e45634789961a2c0cb4590e111fa4ab459047418f0e32443c244358aba16bc7c38769086917f61ed83908bcf1ae43e84073a46a0e842d78c592fa224142bb87c300e50d9e856913e83b714440ed873d255a23e4479887f1fd614941e8860306ce0e8487785e722a62fd22f3cbe707ae30321b3cbdd178d076e5fc8be31466304c36491531896179c35c875306ce3114036869b0c8a076c38584fd01010d9e288874107ae1a4465c87d70a4a0d9c61a888083f71a743728c13179a4ab41d088f31fd643bc60785510d8a18f40fd85fd0a021c2a372c76503b90f1639e92ad07420f120eec69d2d8d076e0ed81dc8dc340d433ec39f2e750d861b080808c1343743c288f3221e17fe7f588ee824301843dc87950cfa04841c581ad1612162e0d18ae5098b131472941218f7219f43ca806102422b945848541834606b4729812707b62a62090c1ad0f721e543b487650eb601845728b09034641d40d181830eee19f45ae8eff1ca621d409381211a96017474744e1824e2b92262c127153111b691e88a688b3292c1d083c0886b3e7c1db83b10bba1f1c3d343c5938e3ea21e0c90518b10b0654c8ad518fa2bfa154c5b505470bbc3a983a518724014b9d40f380465c0a063c5af15fd027e56184df15a90186030809f018e15bc2b880f305460f9c36d81ed05ca17a42f591832816604c3b487950552535c50c42a980be0f442f48d8b17d221c4242942f269e3372151c05f07a219e43348795091d03ce36d809f0bd201842f5856f2306502c063805f07a2604c67380f307ce169c6cf8d8b18d633e4c04846503462fca079c05f07a219e43348d5f091e5d8c6ef40c7818e1ec403081010872027c39886db2852031c2e3925913fe54a402f83d130261ccc3348571137e) (q (ReplayFast.packedGroup 6 0xbde610808f2999097e18a825f0dee0bdc18887b7126a1a9c1898e1d187e313c6128c4717f62d4c16783d70afe324c0b995cd134a227443382550db915fe5a98c470dfa2ef2189c2f70f6e24d4353866f06223874409831318be324a189c57f0d660b3caa881732aea0c4a2bfcc3d17ee310c6118c2f259a4f7a189c57f062622446f343138b720c4a2bfcc3b17662fc40e58cbb1ec90c4e28997231d52205448290db0afe198c2228bf323e62e8a17bc311126a1edc353831317ca30fc6278c2517f60bdc5a9431390260c4c3c781730f110c4e5ec8bd7178e0c4c5f087d717a1204e5a88b4b168a2cfc5a18b370faf1acc3aa90d08f131e243eb8813106a2f841679604906b05dc5208c3c902702844f547d78f121e3c5ec8bd7178e2f8422297728f1f0e844689155121a1e3c58b8bef2f351e3e619972518791e2659a8b4b168a06161d081848def097c18a8e1d062224d43db866d0d4e1bdc2cc851d099a3664616812f116e2c3c7ee891b1eca2cdc1678bf68def1bdc18a8e1d062224d435395752bbe4dfc38046f7862a0c4449a86a70cda1e242cc8d990a3a04ca188c7472fd1097e18a8e1d0eee097c3c786f7126a19bc35486a70b9a150458787d719260cbc4c5934f0056009c4ca851f06211f5ea9887d1a5ee577a3c7c3150f1e1a9c49a478f84be276c18a8e1d126a1aa463289350d521e26aba94792bbd1d467478f250a663cba37ec1cb1eca46247a043098d66236212fc3150dee097c57b89350d4e1aa45528af315722c5c52f425f926a1aa470e86fd18ca097c2af8f0915662c5454e830914d91bf63bb8e1d126a1aa435387550b661d1c37e92bb1c3a546438046fd8dfa05ccb188d988e030bc41ad96f925511bf638087510742491437e475195462aac1eb8a9e8e031c0446787a30e0f0e845574701921224148cd90030dfa2a245558ff914b11bf61d088d125b6295a37bc7b7062b0c543dc45478d121acc98e43f98972313a18ac5470dee0c542a383f913b61bf458584571e1620bc5768d410eaa4fac53e96b52aea588455e46fd862a0fe42a390e90def17445868cad1f751b960ea806c8bfb1ae42f9c69726390fe62a38aa90be60fe42a3831514c62c34585869707424c7435f8acf2cca05ccb6f8ade8be7151c55485a907f2151c5858a63161a2bb41d085e7a2422414211d0030f8634ca1fcc547062a1a7c2f38b0b0bfa0fe42118173161a32b42f98fb11e1917f6120843d0bfa2aa458683a1195a3e9a2fec241075e0d8e36582d906c64a9a2f9ccad1069179e2a383150b5217445858aa90d3e115c36489dd02e620d45864363a65a563a1b0c36306c1151e2f38fb71e1617647d987091eca0edc2a38f8a8bcf3edc78585d51f75162e7db8f0b0bb23eca2a3c5d109f613f44f145418a8e15042ea85d71fa5151e7978f310ba63caa280c50109fe02022a2c241005915067eb85d91fb5149eb279661232d137e9a6876c898b0434b7a443d8ef6449a211c5951a6a14744bc43f98ef6115cb3286c90b26046cb7a439383a65a62193c44711325e1a18acbd30b9a3eea189cbd517c9035637980d4860f1a7c87b42dfa9de02e4a98809309ad0b7667d818d18d90b6e2f98e1685270e8c8e196cc8243048472a8dcf031e3ac20fdcbfd09be30620f9c1f305220a5470541f39c1a0a4c75b41db9aea39741498dfe82430484720818d1b6504860c8818b1b81034e4ba80d31dfd03a634e8681049e388c24b8501207d025e07a809681cb085c6ac40d58dfa1a0a069c9751d263d52065c43d08721c2a05fc0bf1de603946e640bf81d2038c6ee401f8ade007c39880cb01a6496405f89930b821e543db83270361034e065801f03da1ccc05f81ad01a644e40f987692a260e441969813145502fe065801f0ae215bc03087b70eca1da43d88b09035a00bc02f80370346031c67f8ceb19fa108c10d85470a8a173c005946b195e33cc24d814f017d034e3ca80cb8196255406a80cb003e017c01b856f28ae17a403087650ed206b46cf8d5119f2086c0ac80d30242604c689980914423282090ca2b003d035606581210ade007ca2b86710cf219ec39986690e4a15c42d185a70f6a00bc3b28769035a0b740fd87070b82076cc0983070e12052ca0880d50659076e33d8733070e0e742d386710bd219a42f5870b090606849808323071228dc8a08acf0d7e2b7c0ed8b06840f017c01b800b1982011410340cb803e1ccc06582df22720b6c00c801b02fe0dcc8c34259835a096216dc01f01960b7c090856f0ae207cc3b2876905b50b7e00f812101961ed401785eb0aba0b7cbfc85a9128225844b681a30e7a1d4c92142df8b4e007c09080cb0f6a00bc2b794570ce219e433d87330cd217ac39285710aba1d943b482dd03f61c1c2d485c1070e0e7416f85db09ba1c2c6af9813060e052ca0885bf06590b7e45488a70f863fac89f90012206305a16ec397072a0c5438584830a020a1c0ec808085b719c433483150e164f1c5154207829e042490b41fbaff21c1c840412180c22c2409082dd019504860308b09003e19e4090805f006e15bca2b86710e6619a42b887b90b865b6c9fb81fb072e1d943b481ad2a26272c0d1845f04a62f041968c5719fe33ac64a849304de0764211820702aa294406d8c79008609968c696b28243018458480cb803e) (ReplayFast.packedGroup 6 0x19c4624932923ed1d86005805f07a2364401b8b9f1b124c6c3b04c47808e0114658421184320844a558d1884171ccc2f485ef2f9e082a5e2cd61196e2f146ae4c45a98e33b2242c48519f1310e03580650a1530fe50187969877006c033812e987303e404297ec986f060c9a0907c97974dfc6944485890a33720acc15919d6053c6574159829a056465a4b7396da2dcc1cf8bca986b0c542a6907a9867407cb724b679c0a2d9a30dc3db0b41027e04f861a944b35a451244c58cee19fc33784c4985f06346eb4c2d8ef6416a612c05f07a255d4ad884769847173c6b585d098431df4b184a258b9a44942e8458f944a0d1a04ec09d0b1e060260cd4791a51193e32784d4982f008c00c8021048a28fa609c02102650a560d1832a852316745e341f390a21614aef41db83e6076c14882950316383a607c4830a051e3e3c78f2e8dbb1b74a984c0d9bb6085c723821103163aca605c5eb0ef6115c976461b8c362c2218cc16f063229f2604c06101212ff60e6970b05112fee833840c97f33264674818b199d2fde4f683868c2f11ec30b90208fbf36a43ef8dfa97eb0dcc1c84bf390ca4c046924be78486494a106c20d029e28ea599c7270e5a1cc4b18478f831a37d2253c0f9010a571a1f6c135026601d4a9b431987da129c98a878f0bb23a847a683191f390f7e07d83de941f1764782465f986e2ccc32f478b8bae174c3c549f38efa5a9a426ca0f1099055e0ab8be692eb19e44ba428184da0a04341440383c2100c26948bb8ab201444f941fb95d60e840fd422f84ea22ec117975e97e33c5c0c68dea97cb176473e818b1da1280e35486a72ae9128e2518a02894f385c7738e8f1dfe0c6477944a38946129c7134b7181ea2f92480c5d31de121365b8890102a238c2277c4ef084a2fc20aac84d1a1605525f4cf0917d23b125f2c4bb17c9055677e815502b239425f8c41f084e3f1a3b0c7612cde10847e241bfaa6a32340df4bef9e0a3b040c58e6482af2f742ec8c3682a7054c72481571e11054e0ad81531cd12fae7618f0697d306346f24be79cce2f9c5e84999a89204d498094472c611f7e3ef899897c707b45f143f9848227ba003ce131d123b8c0038eea83f707ec1fc4be78322378a0a0c13502664c040a04b338baa174c78344b189622cca5f2c42d0a112f8e12186a91daa3b743414be19f7214cc74c408581f202149d24bdf88ea34e2054d18d01512f765e884dd0a821e5478685d31e112f4679587951e0d1afe7f686be919716ac27488ca91530b3c3468bd08bff13942ef88a9114e436c2ff4bd5873e4e2a400c75710012f4673685de91af427432a88d6979f3f2c2998e9c978f51e4099851d203d197e7da85d91e190b061d282c12e750b1e16385488c8f144c2d5865e8a6b07049aa43e38e92191c1f1452f8a5e14d474b4bbd81725d6c05d4bb980ea04d25dbcef31d7a06346ee4b47858a2d1a5d9c80b06e6479a45ec3a32d8a422445e4ba38d9253bc8f082de915f22bc8634ba18d2e2e36162823504b52dee9e68c5c8d7f0e8c89646bd8d7e05dc22385bb1691190e3ab86bc83ef190c0fb935c86f708e41cf837a96a71b3c4394b518eaa16e42898c5a969707ac9bb4b49afa25ef44e34a3382ee48d41d084611fbe42345194b45850e0e62208d067082118464798feb227e23ec45a88bf0ea61844251972e96873ebc7d685311d292cfe81a839f2cd25c0259bc20326ed2cd68558a51920a1f0c9e44a39859e1522414c39f105128de90487149467314cb0b471582ee1c5432a857a8e3f05ccaf247158f0623cc88781770af615e4331871f0e2909fe355827f092512861cf84a08fbb109c3ee4a2baee221a485c4a25ab6a0d32511c45d08b60984016481791aa237c80188170f92592a510c35b071e2632397c3f30e5d286e1cb92a88b2b0fcc30a448f80221652245c74927b1024e05d903f10264e94245869d0126123a50bcdd91e4928267958ecf031a37ca067c77d019d27fe6048cf893cb202c3ca885093bb0e3497f49db871a5fa24e3c3a1144a442a4e0ccfd1956064463749bfa25e522a4d5cf271cf206446f8496392c63c324d4c59d2acd26961b98dc8934347543ca8bc893370edc6a949798b3633c4930425784ae3d6a4bac77b0cda19d422895c692c73e341db8f6691cf239c281491b8dbe32a2480ca0f16e23942477d3c9255a2b92474c05f07a2357a473ce3b2d564dea46cc07d00ea1422117c22f0ed9027e6d1809e919f0774324909b2d35095e7d08f3f04ae3782219c43326d122de1f48d772491226633686750e15224e917906d23a518d631e863491231344a4184d290eb3e4c7a98f15076e3db2438c2a1075d217649a87b890b719bc33b870a84e3356c13880232a650cae782832b1df1058e3ae81632a4120ee38487b883131dec22b8189060d0bd617a906e906b023c62847c1995a2c3215fc47d2ef5000e5548b0d1616298c68e8a7c80030afc00087c10fc2000c42d481381f6204ca98478f8f1e38aa3ebc7d71b19204e929936c8bf33abc7978e8f0ea23c9478f8109082e4e642fc47d78bb236523c7ce290bb2385a3c4cf871f06175477946fd9bee37d42ea8dcc8def065c57f46dd976e40fa25cc7590e6d07ee25c81fa8aff080c1a543158e964d6a189cfc11f7e176478b43118cde0aea12fcd6304bd)))) (q (q (ReplayFast.packedGroup 6 0x99c196800b83b237f2000c00d00ae36d42f585ed2f02011c996876900aa3354000802f271e1ccc2f585ef1bf90006a3581590016017c1e88d91195a363c6aa8d871b42323c66284a50436000202ac00d00ae36d499685eb0bda5e0439887330e4a498402a822301c22f4c3da809102be3042070ccfd19c232aa02bc00d00be0f44399876901c2015c00f897b20de03f423b82f7184903f639987250b0a2e743e991d113e236f450c8c0481c3017c1e886790cd2525469481a10926076a02bc00d00be0f4433c80e1011e015c07085850b9a1ec43e940e18e6225ec07081ed0f2a1ec461985cc81c325ec0068769008e05542e88a19260e53bc07e87b880af40ec77d40478eca0032009c09f1b150046980800d835a003402380111146004c21582070e62365c3f790410aa654640704013801a528c008c013008e1cc42428c450f2a0042009c00d1896011c00680570856004c401810504564dfc09f40138e6204540099519011a154c3f79040822b365c39885eb0bda1554aa380e1843a2bb202bc7330e4a1cc4023926101c232143b38057001a52240238d970cf61ccc1c287250e62498402f85e9199a332ca928ce280af236c0064047801a1ccc0238c4b00ae10ac0f181150422047447481a7100650cc115820a84231ccc2f485ef03da1edcbe7943304170ca40964115821a1ccc2f485ef183230ec097832900fa01ecbe7811527d1078e02b842b001a011c0f18207834e50cc9a741e380ae10ac0068d0d008e312c451810d00be0f4433c867b0cd2124c0ed812f00fa50cc08a87b7050e0e5c1338bcb0ce2428c624831883b71e5408e4057801a528c023c04700ae121462287950856168c2d388e91726069c10a90510f7212fc4ce4057808e10ac006805726fe04fc6868d62827f002c02f85eb0bda364c66e8d131aa23304210821326d604243f9820726ce14b4aa38d8280af011c215800d0e6617a42f7805703da1e54be7832907d9015e023842b020a003402b867b0e660e142f485ef19a604fc0c5c3292612605209fc05f10ca358465b9823084204246668bc50862291202bc0470856015c082c48308dd015e0508105008e00349bf85a300ae04ae3d6907a80af10ac39887b90c96193452285570ba2340c02b812b0dd904162d4800d023e19ec39985eb072a0e1c1ce87ad005e041448280590f4504163e187f9033235249429140808f16a4006867b0e6619a42f5834f02d252240708047188a0c6c3ca917907363d3c143839d0f5a0b0c017805922de1e8a070c00d11b6358a023c00d008e07b41ad83ec808f0034a44867b0cd2236c0238483111a1694142870927aa20ea023c767001a236ca44805f0bd2341cc1195251acd00360d6805f0e62011c070800d1a52364c66a8555194e366c67c8cc10a4617542988c1a801b038402387310e661c940069495020a1e542d185a7027e1db40c583dd0aa63d7c19d833d085a13e44f0418b801a5254392804701c204143ca85a3027e1db42d389c10ce205bc70d87ae82df00bc3dc883b03ba32b209fc67b0e6619a427887670e06200c31782310456313c5a24105801a525402f83d10cf219a424987cc801b038402387310bd617b40318cd51b2e1554426800d2a8e104c24d87ef1b7a4c1ca77951b08be03f43dc93f105660a343b040fd8ce219a4b9c400d8e6233542aa8d9700be0f4433886790bd22ffc268821d265a30c45038c1b18060f4c5d48223020a32246478c8718ea003464540e1808e1cc4399872524c225ec68789fe808f017c2f580471a52364c4ff8cd501c20f7425b8ca71982360c291853315b503860238d2913fe309466a805f1b2610841e886790fd250d408280e10a5a33e466094630ad503860238d2913fe309402f83d1011e19e477d87e9291603e46a18079286a546c0f6825319aa21340058d93084200dc33887330e5617ac2f787251d06340ca3580e10eda367ca2e82110dc60b4c14787b92b6a1eb40b740e181f201dc0f687330ece605c9f487b5178205ec2e44047808e018ca4a8083993e0682031cb6b03da2232023c05f006e0f44338867b0e6617a42f78725008e16143e985a10f6e07b43ca87b108be23a4a7787f7276e3354047807701b2605c426891103c61db46c881050306173c2e6837f23ee126c29683390fb6311c0318a3b10f232bc65f8cbd0bb213ba023c731034225ec3ca85a30b4e011c07e85c30b824cb4041842b2082155c215897b0342082c3dc80af0162274409f8a4e81070a6402a80e10086017c20f897b034200dc338867b0cd21d9c3dc870b016603e413a822d01060b8c0ef828f054a0cec146884d1a3d015663b8c79031631ca023c45f12f606842f585ed00aa10acaa3804702ab19ec39987ad070e2f02023c15500be0a644bd81a10b520f4401785d10936340ca778d0104f62fe40768c0d008e068c64a8cf328be20fa023c05f083e00dc2f58b9f0092011c30a8a2880ab31444bd87670342017c1e886710cf61ccc2f585ef0bda1c9402a87b50b8a1eb41178413265a0e1c0ef8b9b17f20af421f8395016256d41b081db123931464bd87670342017c1e8867b0e6617ac2f680550b8a1eb4209838703be10fc1ca80b112aa0d8202ac6710cf619a42e887b90e16015413a81de989f19e42f785ed02fa2802625cc3b286d1d8662387609893) (ReplayFast.packedGroup 6 0x1d423986f111b2120425e82a491cf10949ce48d1803e40ea09ec5310279233629885d31a2d12fe25f80968217086c08543c9804a0f2477d48bd8d3e1f2a452c9151c0d228e0bb94588aab0e8463f4507873a141a19bc299066e155244dc12124de2f22424cba7176a26cc5d644a7803e1db2232c70905d1106636b86d1210904fe18a82f1198d02162538085027d105e20c84651092105a449c6972436551412d488b809a47ba43cc39f13d219f2438c0a520dd14fe29f80908bef1a1c3a986270cc24eec2fb46a594820b3c86c88d08a0f05cc6a644558dae16dc21f850709a2115408685c90d4911662d7845890d348242bb486189ca2182429d527272921362c68314836f4ddc0db8b7a8b731d5475485b90a2645222a2cd7b025a475223ec2450a8911c623e847105491b0e11c86950d8520fe523839d166920ee54382cd163d204ea0f84d30d9e5e02400c88b10010a1e3a586df277902ae518935901560a1a25ac433096a459a021c4a100860dea401c80321210b1e35b82c690074384485979a8fef27bc20847ef96562d323f4c2cd164d1f8e867954d2b1511ae345846a8d33049c724446b814e1a64434846a8fbb3714ae18eea8a5f2d0c2978be08e5f1d5c3974615abde08ba15ad1ed056a18523edc177156100060008c2c8f9b000461a461b8002186a3e5c001182d1bc600086f08f7b000461c47a5800230821efc00107bd1e8e0008a24898b00042624765800227ca042c0010109129e00084a68503000414047618002487a067c001019d024e000809284ff000413f41898002062239bc00110e11cce00088e682c700040b142bf80020afa398c0012ecd1cae00097948973000425c439380020e4a392c0011025035600080d4887b000421e430780020c1a18ac00106291c6e000940e8e0b0004bf346ed80025bd2150c0010541178e00085e28dc700043f146df80025482341c0012b8d19ee0008fe88cf30004b00467180022f7a334c0011d9118be0008d268c2b000464b45ef8002319a2f6c00118c117ae0008b548bd3000442945c980021e922dfc0011149131e00084c68b6f00044d7457180025ad2139c00104e5025e00080968adf00049a6456b8002255a2b3c00113610f6e00083da814b0004052455b8002417a2a9c0011491153e00093e68a470004b4c450780025d72282c001147d13e600090ea89e30004b1844ef80025b5226fc0012d8113460009344896f0004b5844a58002415a242c0012d5511de0008a0c88df00049d7443f8002585221cc00120a910ce000955688630004874442b8002557a210c001265d106e000898088230004b2a440d800254021fbc0012a0d0f96000950887bb00042b343d38002542a1a0c0012a2d0cf60009078865300042a7432180024eca18cc00127610c06000938683e300040f842f780024e9204cc00101310b8e000907e85ab000484342d3800242ba160c00120a50a9600086828533000439b428d8d2e1a5459d42798b76472c283979e84cf0b343608511221624244828821116a436c748929f0aee1954adf87dd2d1908c64798feb11f622fcb33823084b31d2c1798bf6846343bc475839d169508be012802b08b6273a111c133026a00a4111414782264fb40a3422b88ae5822111c07d07c90876b4098008423268c550420b8d361c2a103caf50b722c020f6c2f10691078e57e89a314f5014e013805283b70e8455341a788ae594a0d0c00109bd062e000832082e300041a0416f80025bda0acc001202d055600085890fc504fe13c95c282571b04160411d8d8222f208acfe1082103f6b4f889281d3090c074402f8d6e00ba070c69f060102c62388432810713b41fb407785e61c6a031c68b1199017e0a8841a80af14743e540558dbe36b2023c5b7113500be1cf908e802710e49ca40118e0a1ee2006c06b00ca1412005c7b527a900060d6800d0016004402a80110002018c6b14011801a002c0b580010872007c2b9400b8002002ca4a897b276a358a005c00d000210e400f800b02e234a407d873313fe4114196825880171e542d1800d0ed2004400989c1034217ac00f80010e621ccc2f7872529e200bc196804700161ef2023c00d0eca007c0b785a6805f17ac2f6800d003e5e0433886791f9e00bc65684db0096313c1ca4013810600460318001801a004400f8d63001a004400f80012a2631140b581350ade011c02f83d10e6619a42f787690652509c03b928f03da02c42d3401180020034008801300ab544c6224013801a0004008805f07a219e433484930f9a544c242401180220004023800d0e621ccc392951324c2004c3b48d6300be0f4439986690bde4c042d1938f065207b494740138022003400095130e661c9439892611a1e017c1e884770cd219c402380550e1636d4009405582d603e413a85be802300343b480012a320044980805700aa311202bc00d00020044980805f07a219e433484932a321da43e6848500ab228c50c812b0ba100460068769000205ac02387330bd217bc008812f207600842df818b03da5464338866901661c2c09587b880030034398867b0bd617b402b8001003e15bc2b8949512f633542ad840d14324c1c07794ef0dda0b54a8a82293029000602b800d0ce21ccc2f585ef1b6a0004a4a8d2903422704a788cad005e1ebc3b487951396)) (q (ReplayFast.packedGroup 6 0x38458686b3014633345548af9001216a45a489c70cc61c6432040a395f200242d480e101462b7c1ce87ad074e30142888b0d14fa126cbcd880304ce2414331922c81475644051852d05f22be4004895515be048c3a387b10e0a27c42e7854d0a321e4c06489d90b6e163a091c0090b52038436d8b0b0f721a244d9969c814706b417c8af9001216a407086db15da17342e5851307521ea43d88b0b0d121e1c479910f232615e455e817309f24b5caf28e1505ca168c1ad8f548013028c531800904860be40a4819115be052409180090146298c07086db161606140ce90fb0f71067658392ad11f622d40708689159e1ad417c877d12aa067436a8057161a0d447cc8610833b2c1c17c824301c21b6c4aa8a7d0db23da44c183a90c4a2c143a4881103aa11da0c2cadf01c22c2c95688fb116a05240918acf0012028c53186db134629f4bbf8abd08561b343dc414982462b3c57c84470012028c53180e115be05245858689136600f4b1d96b882932b7c3d89559161a0e7413c41238146298c00482430efa038424d95d1161a05243598aed030a2be45a88bbb16162af431c8122830b002417c80a314c6090c0c281918d520e343828747070a16243cb418595be0024ae88b0d02922bb43aa80e10d660be43be80a314c6255458583f51dca20fc1ce8a7d02f63fbc237805703fa169c516414980125744586849b0efa028c531822515be0164091816f201e1d1c2d38b0b08de3b9453e4123960e01643cc8af902920e74091414981c21b6caac87b882472b7c28880e10d620be412190ef07ea24244838905121a2c2c8cd88b510fe436c3e486a9071a17dc7fd8385160a29f40b9929b059a15f4ae48a95077a19542248d31033e213cb464009955207e458696bb15be002457c8ccd0a22061435e8aed159e586448290ef044a2c1a004c1230e8e028c53186a90eee2b7c07081f9161a1accb5d8aa912aa1854004817301e60f74376867501622a54588888325b62bb43a988390a2a2c1c45a8a2d1a421e6c2ce8a7d159e5dfc55e40b18eee0c542c4936e80131d1c56f80e113522af434580b1215624240a4919b0e260bbc54a835b071e57b4004929d1609052607090ab120a400c4848abd0d521acc36d93e3263e218c53e823f087e0da4567809f0cc626dc2338b04816325543aa80b115d9048e56f80e103f22c3435996bb15522c2c09183f511e628cc38c8755206a2be41b5974915d9048e0c88b0a814709540918aa9046e038434682cf04a61b6c4a9894f161a5aec0a486b3162e290440b932b160e028c4ea86e9080e0ee41de8625043613742138839033a4dd44108b9f14fa0b941d7829e84ab048c0fccaa901c2254c4a795f314fa1ec42508b0a829303843588aa9046e2c34b5d932b21de4014203412381c21a3416786db0efa048c586814914fa0e8c3dc874705f21c140fc805912060474330834f03d618941a4876d0642150cad441f98246052407086db059e094c17287b9161a29f41d1877d035a07e412a879505362ecc5ae94ef2aea56c41bc8bf51c3e18e47b596b71ee10a6e12980e10db6048c0a487b903f20be43a38a7d161a1df40a0937f05c6489457683490eaa07ac08e42558e0a1d1c00787a5174a15a461f808f041316240c041f98e0a0e2c1ad899526fe159c2458700829305244d18b068293038409186db0f722c3407087470ea625540ac83a725ae24f428680572b2205cc54a8af913ce56b458286a10b6e2b3cb5c83268247048c3d88b0a8247038434682cf04a61b6c3b7911714fa0b9411a86b715be1cf4970848d2c0e224c8bb88fb09ba028405381c10c4a2af41d493f110461ebc5678b070cce1264b0f849d26a6508424f8f7a81c32c2400187b51619000e584895500061edc585812315f228cc3048b5115522b3c576877d048603842109153157a2c1c56f87530d720fd4bc5839d248d048e3db814915da048c2188acf161642f40e3c9050f8606469568ade82471edc585879915525aec0918a9516fe2c143478cd10a4207e20a4c3db0a2a1dec3db8b0b152a05241218adf05f25a041a88a7d160a3b94347871700b248c436283d708722af20a4c7b702472aa41778b0b0e7e1e64b5d81430ea62c1c8e08a7d2f122b7a058c51512f1000e58487b7161202c45828a6316162b7c97088fb1036219c0c88697061a000c554877d12a6253c1048abd0b4e029c4dd92dd2f5e23941eb846915f2071c12a84432f5a109c27995630292048c1f5833d1ce908260018aa9049255f439582088163298c5858adf25c223ec0c886cb00062aa4124830d0efa1a6c322860300da0a941e881c10162310444c8abd08361144104cacf0c122be20c8cb0b14fa298c4a9894f15be4b8447c887f11f6208439e86c1046a0b1451393eb0746581c449829b033a064407187170eaa0824b28430d94c616a456f87b716164b8447d88f310423fac89f8b072382473453e81eb046a0b1436083a30535000e3db8365061a000c2408a1a80071edc585836514c61e642f980030d7238b4583448194c61edc5858697160a41c439d9377239a0e748798b06861b1edc5858a63061a50748e685fd160d0c3654a87b714c62c2c34b806d061a2c12203c3a10d490d361d68b3683ff452c10181af0da207fc1258407147a28c40a292c286530ca41a644738876) (q (ReplayFast.packedGroup 6 0x240c0800d047a014402586c908ae136a11ec00d00a20134bfd82a9047a24e44a2800d00a215444b083f3187626aa154c2a9061e0034bfc423d801a0aa449c8327001a522c3bd800900a2012c49c82e7047a3eec379867085cf003400493b51e7a2382006c0090b0a0aa400682e700a215442d487b50db606c44b083cb09ba1d4c35c85d107ea157449042e785521b6c001400d88be00242c282a908c601442a885a90f6a006c00c817f001a258421887530d720b9c48c42a98f6a019c032806900d625c2151c5811876202a004c009009e012c8d382ff0f6a118c033806500d201ac4b8891d00b23b944a0400988c61dfc23482ff0f6a019c032801b00d201ac0f6813110a226fc18e83f1054624e4004897112c224b449282a912390a8e033801b02622144035806500d20c741f887b50b5224b44b88961124a0a8c48e446983da0e52231c7b712d9110e61d89e488271b1c1524409871a0e12203c5af08da176a1fcc5af12990fd6819879e87e308fc16c86cb23e909861d5826087d7171c49c420f8752083a130c261177e12da0e8c1d1267a17ea107c2f9230d011e028804b0c9e172a020c3f30eae1aec2238041231e5d64023889d21c2158c2b0886f117e23f425688f7239e1394273820f121e4c8a1e5c965225e24c21b5d7f100a225344b08993128a16c41f98fcd09ca1ed44b243638fd63f32193c5b50b7a16ec50397f914250a1611f828505160aac04241ed809e01341ad81ec85ff014402786c50c450a6e0518a990efe1de42d482ff11f623cc47e8867221e1f1c6a481ad0f3a177c54584e5151a1b4c2e3829b1522295c1cd81bb28b60b3c7758a8902e6574c172430d8d6a5cca17fd3c915310b46369877f01462a643d7839d0aea1de46a481ad03aa0b3c1668a5714de0a6c88b85a5072a3c2a14fc5ad22d10a6e491891f09f211bc54484a114dd09e654a8a93153a1de4492827914de11bc50a8a8d15121394a1585ad221e229c6a485de84f32a4c54e82792d2a2a2213cc2791086400cb1442799a922f52133c5150ef60d4208cc11905fe05fa12ac6a31ae108f62518e2e84772d1c5c4422f8f221e4caef421b8bae24020ffd5f924d507e616681f883d311340f441f98d121dd435b8239073e07e43c1870f0e2621e433e80bd107222d4332968d088242da0fcc2390d6e1dd447d88f3104222d481a8e912d1a59a405e84dd2be107de3a58a05053107d6355824105490786025805103c25fdc62141e98d560a920f3c6ab054a09141fc41d5834643fc9e441c7a56e02443b641bb8b56228a0cfc051045e104a0c8c6c70871062634f877b0f9606220c2c24106c505d627286b5115105262d7889d1212282c2bb412394da2a743bb86db059e1d1c0918b15039606b441795ad163605247758ed9066250140dd81e727ba07a431083cb03ee129ca8f965c829346242944123963e048c357861f03e9048e54e8b1f14da0b3c0d6882f014605241c886a10e9a1a340918ad909ca1ba446f87c92bee0efc1ce834f05f222141a2937f283a439c72c959b007d052654e8eeb15d23f7409381351c91048e58f8a6d059e028c0d6882f0246113435083910b6e0b9423141238d4229b41678ac709d2029c5d58a2b0fba2a1c56c83910dae16dc30f844103ea11aa070c1a30145032620685f4818320ec5438a9d08122aca006c00d0361028e0708123161a1acc06480a3001216a436d8953129e25540cf8abd0d1605241478191033a06144848905155221bc45a9003162e298c354823f087e2b3c2e8809f08861ab488e96d707b612bc1f782d1047a08ec54a81af01824b6c58387e102ea0fc43df4149833e2af40648123161a028c00480e112aa29f41d181491212241440d8821200659cc53181c715520ebc01794e703d64ddc54a41c7871a27dc382419f819206b43a380a30ef6002407086db12aa1a9c2ce96c9033e29f416681c7071a18dc67a82e509e22d720e3c123161a067c53e83a3029224148018909104200242d480e10d660b3427a834f15520ebc11c802f0e4254f20cfc0a3019216742288123001203844aa8191033a06144848905121a2aa440d90030f92592c531971126de308cb228a94833b015c382418582460324051800912aa06120c8c1230192028c0048955029206163a396bb0c6e4b5a0a4c123161a00242d4979b01c1048e3d880c981461dec00480e112aa2c2c34480c915520be40918b0d0752170c2e289fb15da2b3c18a835115be2a54582850f251648c447d83d7117e2af4b168b0716f21b3453e842b1c49048e58580090b52048c58381c7227d048e0708b0b001216a40918aed14a25daa091c0c9155200245bc8a7d01c22c2c05185a902de1ce41d189c2819303845858689001216a44aa8adf0e7a5e4447d88f3116a3fac0648b0d0d6614844e1976b227e29f41ce8aed03fe2c1a064cb0b01c22b7cbc888f9104e23ec4108689014600244a785c315da024428780c9160e048c54a82ef246225f4be4834f09162c140e583d714c62af4b96804314f9048e5858adf01922c1c07080a30012170c048979111f622d43449661069a1894adf8a7c8193002405185c5159e03842e1809115da5e4447d88bf11f259ac47b82ef0c4a598454a40a381921ec40518aa9199a2be400485a901c22c2c3448787146e23cc38896a48193) (ReplayFast.packedGroup 6 0x4de447d88b50d121b4c02080472d1a1b4c05186db003a171c3d68041008e4de447d881b09d2012c55c803b09f2189452f80150c6614d4577404b85f2028c9bc88f3221e1c7ca2d4047a6f223cc88788f910fe23ec40d873f0d1229e44af88c928b629cc33184f914aa381453b825d031e4bc2020c5a90db600749bc88f3221e1cfc020871514e1010605186db003a171c3d685a926f223cc81a849b29ce02449bc88ff0f9223f43e388f3221e23e4444887f11f622d4410873f0d12249c55282cd00765a344af85131192516c00c862509d62a7c331808b089201041a783bf008e2aac12a83d12f3a2a8a023c6250d6e189c3188aad29320c2c0f5829c80831894493892b0eda593c3a4834715462aac09b855f0c4e18c40418538803b2a6c14d82d08037483427488968033158c0d285dc801b1de4af9800d0da657449f8839d003200745428a710d12028c11281d503461e1c0488a791c0a23e447988ff10fe443c81a87c903760eec53d834f0036122c5398a7f243229da00ec019001a57449f8839d003a2ac416682a8803b4fc41ce86d3003a0b3402388450081011e1668239104221cc017868703d656f4589401d8da620a200cc00d2ba21b4caf9801915022c640fc8aac803357cc00695d127e20e74369801915622a14166801d160258a481a8046803b00041668ab10c2a0074023c841008345041de401d88ae207c81a837b2c4a02f40b984d709b64034beb4019801a57449f8839d0da657cc3bc8689003229c405181ad03aa068c3c38e0511f623cc45a903514ee592453d8457003629cc2d384e92cca3c2c2c9973f139607fc53f401b8002115c0f481f5046609141b68173139d0066ae893f1073a1b4c16681f903aa2aa2006d5f3126e2b5c4998a750d6e003456980a32792128416681a311fe2a8415687c92c6e189431383bf18122b441a787490ed90036af98a7510461b341d488291541002677a821b1ddd000600687b10002006c4a2400180960144000801909a624e4025805100020064269801b0012019c032806900d625944b8830f217a242c05187c7003a1574b8c400d801a028a00ec01900020144025804d09ca0d8c452400d80360034bf8804b00a2000400c84d30012251449c896d12c216c4020836a801b003400d806700ca01a403581ed124a25144b689710e7e102a00cc01d0f62007403380650356006c0008019036217343ca85850b3a30ec05a8850803b25b400e801b01462514004896500ce0194034806b180e25c200ec01b014600244b2806700ca06ac4a2800100a2012cbf887a912c200744ce893909ca0fcc79e8f22803b007400d8001008e169200ec01b014600244b289450002014402581b1012208f43d484e909ca24c449c899d008d006e00e88e3009e083c4a6801900360604051800912ca30ec000806700ca0144025806900d606c44b885a30b420fe479e85ff1272167c48e82e9059a02ce3ca8568809f028c00489651876238c000899312425fe40d880610b821614059401d9876238c000800900ce019400d801900d201ac00e8965014625c40bf892d009e24848068061016724e42728bea809f028c22c894c803b006c00c8993030e5fc43cc8c3b11c600040048965014625844a6892d12821ac40bb8511003a16a41f5916909ca111c20a8beb1c7a3b3c48c81270b4616841c78278803b000400d8019003a012c201888b12721574430400180ce01940d980010012310c353804f00ca01ac284844d0eee006c00c80b3097a17040c08c3b05fe0c742f1880a816700040048c430d4e013c3a3801b0032222c4b280612e0a1e5c0c0831c809f0024621806500d6142422680010d4e02cc2db891d128a25940338069009e25c405185b3137902ce4a2800912ca019c034806500d6013c4b880a32eda241486d800118861a9c284844d03561ddc00d801902fe24b418e81bb129a599480d901f097a178c151404f8f620002006c00912c900060048965001201940358509001a02cc00084dd00ce013c025806912da25c449686890d6614842a497d5123902ce0048051009607844ce85c712ca028c4b6892d129a251434493d7037500360048c4300ca01ac28484dd001a0984369896512da247427c82c71231003600487b880030024032806b0a1202cc26e806700a2012c026806912ca4744051899d12e2000400689410ab233944a2400180122594033806900ca01ac028804b0a1202cc8e8899d12e2006c00c817f06fa310c1ce85a9097a5e6c00089050d4e1a8c3e1896d239e2562059c06700ca06a4059800900ca01ac2848c430012014402587b90f5a5fda059c2e701650c7600c83d908850b9e033801b05ce04bc18e42e780122594032801900d24dbc81f82eb12320b3c5db40b385ce0024033806500360064035813105fe25941c8831d1016522c059847516ba0b3448e97110a110c763ca82fe85cf0e7417342ff90a23664241948a85cf1374004806700ca006c034806b05ce04c4492831d05fe0bac97e939313c90bfe3be800900d60bfc1c692fd27262f8a18ec00912ca25b49bc868911f622d4b4692d712390bfe004896500ca006481f8919059e12ca173c00912ca019400c80692baa40fc48c82eb059e1d7c1c5896d05530754051423d80a201345e78fd2801b019c03597f90ae50026471801b0032))))) (q (q (q (ReplayFast.packedGroup 6 0x21ac46a91eb2e62450c05e82c3254a296206cc0b11549030605895f30b8e2a92058c69508be028c0d1895f0f6a5a1c47a8aeb09d25f945ed40ab90da23b2030c1a32bed012606095590db6117c058804901b21aa43bb81ad01e2173c2e887470b3a114441885151ad6153cb6483dd05a21d8c03086ed0796569424b89872706236408080ab0262181c300826d03420ae420c855681e3117c05880490db603640d680c12ab203c40c1859d08a2164ca038bc70a3a32b45ac89a081e3117c05881ad13521ffc1328d7d0f2a1e3407842658db6117c05880d9035a1ddc051874701e20fdc052879504fd030636d845f0162012413280c10b9e1ffc14980f10f1a3eea149c0d9035a1ffc2e78183200e35f49808135014609fe46c8540818303641d781ad0d521ddc2ce84512e5a129449a8d350e8e0f745ac967d130e236446880c10ba232b42a24265871a1d1c078c45f01625b240d685cf0ffe038478640d98eee0e3c178827f25760d6c954937f014a0cf490e94310a4d0126169859d016203c414988310d5211445fd936f0db6094c3bb81ad1a6a1d1c49a80f307ba2d640bf86ed106659f424b898711b2040406c87610c0e285c16d847928da012430688d1083a0864051896f15d220bc7978dcd0aca0992169c0b101e20a4c0c18b4f0ffe06b42e7882f1d610a4e36d838d04860be41c28ffb0db20b4c21593a301021c12078c0b10db603c414987ff0b9e11dc1c68ffb068511de0d68fb103062d3c75842938b3a1d1c4ed8ab284ff1ddc3a5838f05e24aec277937f014a0b8c1e9818b0a460e4cb3088d906924d2402a861904fd03c605881ad105e03c4b9686db052503c61b287ff0b9e060cb018eb081831144418851517f605c42ab40b1816203c40604475875e3a9a060c77708de06b436d882f05260d0c0608183169e0e3c7524343852620bc0d6838d15d24e8c17c8243070a1ddc38292cb011602bc5f192d9067a4aec34c8a9c852720bc354859d26de0304148c38d10b908962d4822517a503c6058877701e2090c31c82f9071a090c1c281732ab20e743bb87470e0a5b241ee850d030202bc5f182c30146065c0d1884715f903c6058877708de0ebc15c8a21035a1d1c36d877701e21674148826d9062479c0578279053214740bf8cda81e306b43a38777030603c44cc8bee81e31d1c3bb87951332060c66d40b181620d6c05886a901e20e3412182f9070a3274114826d274615b42d089da84db03c41c68ffb048602c41a786a918162b1c53980a302db01640d1829281e302c41a786a90eee03c418c816d04d90b5e1ee8b5884db2a2cb4b8a9e82db1b5c34182d7291a05b2078c0b128921aa4136823f0dae10fc0c180f113c905b636b895a81e305b481e908301e25234b8b426d875e2dcc0d691e70f2a2e3a058c7470146126c36d86a90eee02c42d0936f10ba276c2788183035a202c1f3951b04da09ec23a86d72e225c5cb93956b07be1a0c101834308d6360403c88d1132e2f94701936920d217e223ac3af01a502c655b874701462b1c3bb84572e2202c427881ad1516049c3a2887d1572403c806816f0f2a0f745ac83af16da2e3a058c4572e220e3c4c680b12baa0eba236c2412bb511ae033971088d34dd43b3857e88cf022c18a4463ac1a0eba22ac08b06a10dd603c837488871394a1585ad206110e688b83ab035510de1ed8adc823b1d5408e42e7a212146c173818f03c110d622284e908cd105611b889288171ac44578612880b17642e98dae813319dc33780f50131100e0e0897687f3090c1c6955087eb4f3495d43f387b617421f8c05506010fae35386ed1351056e17192248233056c9644001800204620fbc00103ed079e00081e6831300040c443e9800211520cec00103390f2e000847c86db00043fb40ab800202aa1b5c0010c290bd600082f484b3000412c436180020d8212fc00104bd0d8e000850086b3000421a414b8002052a1abc0012b090c9e000862e863b0004458430f800218aa17fc001149d01de000807685d3000452642e7800210da168c0010aa50b1e0008a468553000452142a38002141214dc001146909e60008a3084c30004516425d80021d3a12ac0010cd508f60008d4e8437000450f420f800218da0fcc0011421015e000805683eb000423b41ed800228120f0c001140106ee00094ec836300044fe41ab800227ea0d4c00113f1063e00089f6830f00044fa40e9800227c2045c00113dd020e00089ec810300044f3406b8002278a034c00113bd019e00089d880cb00044eb40558002274a026c001139d00b6000802c808f0004040401d800250243bc87ad08221a744fd801d24aa1ecc3a586c7008e41f402a8382808f000420882f30e960934124804d0b460f1c28f82d506420d641ab858f0a02011c03c97eb2d460fa202ac76507ba566200ec00108221b1c3bc801d04b101460008a430871013e6dc8f7c809b168c074404b9b723e02023cbe70df501063a585ef0b45007628c84d10301005639f92070a5a1e14479910f003a05cc00a87b51585005639f878511e640d447c910f2eb22ad446486630082196c32a88fb116a0c0c289876f0efe00543d692d7153e0bbcafe8ac1035e452c9ba8203080a092c3b3805480831b4c3d7839d18c643ec54f401da8b615ec2228ab8802b171c05186db003a) (ReplayFast.packedGroup 6 0x166df8eaf01c63a140a680450062126c0028ecd0976132c7678ed3022204f202ece2118263884099803700fe3b2c02e83251c4200a466f8097099e04d4111807d0df625fa04bc0991c4101fe01b805d064a3b3c757807f1da217647108dbf01c64dfc742809701332ee406840978936132c7668533082d01fe01b8cdf0271017601b805d2602388202eced31d5e3b442ea80a2806f38841a189eb11b60d0c16e8e2100fe025c04c852d068627ac03f805d2b96085c3c7815d1c420b749bf82d3008a282407581690aae24a4599851507a60c8c602807d05b6126c05f821305d604a401b885711ce3732075c4cb0a9630142cc94d105d201d41fb4099868601fc02e82170f1e388416e937f05a6025c19e807d00ea534404c853319ee05a204cd5cb013203ac2cc9249017e1eb461140eb8f5a173205fc3c7116d026650482eb092200dc45c8ab8812f12fc03e833c80ff0d0cae582170f1e0574710805d05ba4dfc16981091af603f4298813b14121fcc04b80a30dfa175401880eb02d2042c04c807f0876524c05f409981ea4dfc2858509093613042fc847105620262075c42d01d5025e9bf8559085a12ec16e80968217057437e85d50e121c0c01880bf9e6602fc08540fd85a623346bd40eb96e203f46264037883e00dc0a78109008a27ac0758d7f041a1fcc1848131063d05a6792818d1bdd043e6388afe80bb38849bf810f1c420d0c16e8bf1042e1e3c0b495cb00ba0ecc6e6416982d20c6c3ae8760842f0d0c16e8139814a388202ece2100ba043c1a195cb02620b4c08481390fda053c02288e7141203d410b8221054e119210bc34301a504c6109821705b625745db4111884a1fcc3f6912911ce03ac6e6410f9c422e5c4f5405d9c422e5c710810f13d60c6cae5832305b6084c181937f05a6042402e410f9c42219408781690695043e71081311c42043c088834305ba219438d834a86872e5c710432f94b205dc5304309985e3b9a175cf1f031a37b216dcee1031a3752169cdb7031a3a3a168c7db16010afe384914685272a340938ac882c305849d54271885e15ca135c22704e254d413586cb05ed0a0e37582ea84ff1ebc136c35b0f9906f63bc83ad0d0a0d341439519037a50c212dc07103fa57cc36a83a725ae3fec12482f90efa0e6c3a581f10d0a07d41ee94d5219e00b47ee80c2846b1714ae842298a2a4fb42f48556834b0d4c0d283ba83f3147401641e58da613e203bd10900ed02ce2ba81f901662d3c0c187b70b460e5476340b383ca07e405985f10aea08d42d18985045108d63db81f883cb1df40fc80b30aea090c21081e50ffe173c0d68229071a4bdc5e48fbb0dea1ef2114c1ad0aea173c3ff822883cb07e43be80b3048610842ba87ff0b9e06b40f290cb0453168c4178f3083cb06b40fc877d0166090c21085750b9e1ffc2f8822903ca009c9d19591026609ec44d4229835a07e43be80b3048610842ba85cf0ffe52cc1148235071a258a11ac5750b9e1ffc2d18ae90aea39fcb838bc30d1e21220fcc7b9163e02cc0248122807b4b5c0b9803c83df34f4b4541a18762096a059cae9158e0f5c2888a9d0aea02cc6988b4f2c3621ea059c0b3158e11142888a9d04860f5c3488d3124622204590838d0d5248120cbc44908961eea0a4d0350e3902ce54e8ac715d21f14536406383de203c3e74017802e1edc5724017802e0e34a9f80170d520e3449a80490b41005e3d8801715c2018c0a481ad0e8e1b6c3bb92d709e20b943f480b316b9052656f8add15d2052455b80630b5e51e435087470eee065c87087a7073a0f74aa681ad26820604a0b8055011e40243ca91d5092a0afc2e7419795ba2ba40b985af0e8e15e4286815882931acc22284350291018e36d8add07160bcc0d08adf032e2d041678063070a092417281a30505018e0cb8b4115be0e2c350877702e6018c1ce837d0d1a0b3c19780610382211440d88b50c660c345c383e91801018e0cb8b410d1a0b3c1c586db15be0bccab6941906fe0b945c38233049e1adc1b68c1f0b56516c031889d17da22d43738625001e07e20cbc38b15be0bcc11a8173032e0e741fa41978eee065c2868350846b0e2c1798381073a29742d7823483432b7400b82f3071629946138adf0b5e06840b98381073a08d6bcd890d0f9201820d0cadf05e60e2c3a58309183a1044074850d023b0e740cb401795be1ec456e811d0be21b6c5a082cf04da0b945c386b7046a06845f6801707161c049bf92ba802f2d0411a86b7059e17c436d87730eee30a45d6955d002e206440e844710aa237c6008ff9228618e41e884dd0372388c3ca87e684db04742f886db127a268c61441a18d0e17943b9844529825cc208ecadd15be068431386250d0e09b448488b504fe2adc3538a5d059e0c345648ae3089a4d7495b85b703d62b6c08e8a7684ff1acc274914314b909b62d7826c834316bc34381a111a63fac89f826daf52099653b89a315c5082e3bb838b05e6148a0d0c6b327a21b9cba08ab70d4e1fa41678b3d020311342db40c781e2031c61e40f18b5e028a06cc11310090306322820a816302c43d88ab0816357cc06080b117ae1a542d485c70b862f345ec89b315bd03063da96870182036422f8aeb0a063f5c3bf85a681b3117c0608aeb155e1eb406c85c30daa2a8455386b52316)) (q (ReplayFast.packedGroup 6 0x26c3c887b70b3a115c3bb888d276a50b41ec930f020a4e4c1ef97112f26484c011965d2a4e0462000c7b70166026c0d687b10b3a00fc22b80012e2203ac42980ce81d70c9c0854001813606b442885890f2200fc3db87470166167422b8777228e2e9425886d7019216dc1b580eb0002172411d410b875e2e3a059c0b31b7a028c0d681f302ad02ce05981a701361b5c22b9711035a16743bb81f30f2219e2059c7b1013602cc1d787050b12160414d40b38e8e06b43bb8037036a2fbc16b8b8e806f00dc382409ba01e115c3bb87b1016620c43db810b0b2e164c079851d005a2d6404d809502525c4436b81a7206e0fac8a3842d01860734349412981c206b41d781b52bae4dbc1728b671dd9042e09484570216166439a80b3007e1ec40d6900f036a0c9c10687930271083622b86d704a904a622b810b0b3214743d880b3035a0a041d7812908ae042c2cc87350f6206b4807877704320832140ccdb26fe4ef409941298dae1e4c12a410b8f62403c08580b3007e1ec407081ad201e115c3bb8327041a0e443c99711075e0a0426484bd068e2194a09812906262eba1a3c1ad0e8e1ddc16b91e685030a9414084c523cd0cae2cb85930a3a03aa09cc777043102ce3d887b7027206b43d8900f01661ddc1c582f304330b4c12f40b3807e06b43a380e10432115c12485b70f2602cc61f87d084330b942588ef283730c0c19595331b85063e01383ca807f1edc3d8803f163e00fc0c787070e8e03840d6830308ae1ddc9a583af2e220e444cc869915c9063e0dc818f0b1a1c120c7c1b90432063c382432f83561c1210cc38d037206b43a383030eee05640ce858105ca26645b38b5c837300fc1b2829701c206b422b8f0d03721e542cb41b9860651e42708e54807f1ec422b81ad01c200fc0dc9711075e4d2c0dac2b9036906e601f80e1035a1ec436d8303072208340dc82e51c0a3baa106c7470eee403c49a825f0bd6577c5018d9883731b5c3a38303007e0e44b6487770f2210fc39884f10eee19e418183910e8e03840d689e52bde03acac585c90372370a01fc747041a0cbc3d886db05ca1d1c07081ad06061ddc0b784f1007e0e7410c81271c8a2cb4598925d1651086636d82e506061fa4775879517ea2d7201fc3030e8e1ddc27881590a36147417c816f0db60b9407081ad068e06ac08b8219283a05541aa8adf0fd21e243b4803e86ab049c729434786064a6477586990fd10cbe3a3832f0e090ace1a38349075e0acca4f4327864e2a7210cd7cd04320e1a1a5c101002d0d0e3bb86a72b4a12f4268432f93b616241fc43298ee23fac93a87d4816f02dc572432787422a22192c3a1107a5f820d7ca97134629ba0bac2f11a5a06bc1018329022d040605183270e8e1edcabb80e1035a276c1928511024e0cbc2d48a9914ae3364167817515163bcc54686a702020b92197cf3101e21ec454e4327aaee1d1c3db877d133203840d68e52864b049cabb8a92809b276c35088dd0fc5009e013802107ba013206fd68b01bd0c7e07088f486230f3c01643098f0a1e1c38887130cae11841b742eb835a197c5ee8394816302c453842e98e965b8a173c6d521450b76215954d064d012e0258ef484130f74104841085b703ac1be84d118f60a92169c76910e10ac607c8afc854f21442418bea8523117401642578dae032211dc4b90ed908a637786f9054908960d6825e84434b2c1c24219849e00b20cdc74b0335085e0b5825e823350f49d340df8d12111c35a85ad182a13941869759095e12b42ed85df0432037c20e811884270be40c1420d80ae0562103c8f910fe183a0f6c8f9120e49020f3c87b10fe3fac47c924083c30cbc167810e83a30becb7741cda27a0eba0dfd67d2a9a0d5a0dad61115650636333831082d340b40f085892ac505862d3825e82bb1de4209414f83064b2c0ac414d840e2c8209ec1ab082104ee2af87550b5e40e42dc88870cb65d2a09cc6a9052104c63bf87b882533c5474585331e21044615082e4821735a442685cc82131dec11440fd8e6a0b9a07cc2250ffd03be594823a81d7227c37640e38e4e0f4a064c4d10191034639681e6819f1df45f140c58ace033a05fc0fb0db902ce03488f081330bf47fb4097839a095a049c6670c2d023607c81be8113227c2b5407f81662c52022d253012500de393873501d20e042c492ca8063337c0d682dd1aca031467d877d0eee02248b58044800b001418c87790ef600c42e6877b0ef22f4c6ce4031800a0c6466f877d0ef600dc0468031064a333400f87d7035a33ea018c00529de00dca9693072a3603bc6d586ab0062007c50e4031800a0c640188d6f29de00dc13a8d4502c20ed467d406383da07dc1c9808a80bb0f0c1e44037800a359418c4031800a00dc01840458636266c6a24037873a53bc1298319260e36f43be87790ef60a3c1598b4f05a234ac6b28d05072a345418189a719a20742018c00519be0c62002ce21172e00dc7108eaf13d6017418d8ebf0062001402283b7176d011615390c0800b00dc71089eb00ba0c6c75f83231d6a084c66f937f000a0112018c0371c4227ac02e831b1d7e0c8c75a830319be4dfc0188045814a3b42018ce851d72084c6df8eaf01c60534022800500623b3c8f6828f0bf6201c4168354806306d4109842500c6262414790c11d79) (q (ReplayFast.packedGroup 6 0x2b6015806501721a9c3d887470eee02bc392804f035a000449a8541003e03145e98d7c80cb02bc05d8747035a1ddc20680ad0f261e4403240bb80561ddc05d903f0d4e1032057c677009e000417c83850f2a0d2a027c1ad01c21edc01580010eee0e440c183ed1d4a36640f0856905ca506cbaf8085004608b415586d503720c9c5f7404b86a60492004c00900961754027409b830e03a40b9811c8037157c2d5801a811b122cac6406788064aa2024cf63076a3c22015c0490e8e00ac000814e809306b43d8802b000201241818bd3011a019c07085cd1d6202bc786404980021ec4015809b01c21edc0518a9315222a644658049151502be07080010f6200ac2e68777071a333417583f70f6e2c3c024810e80cf00043d8802b0b9a2f4c033409b871e4aec51095d50f6e0e3c04687b10e8e1ddc178966106b64874171812f26fe118ca18408d8eee02341c782f105a502363d88747005600043bb8bd30bd61734033c0e11afa1e54786403f8da607a2015c03f0002084c01f87290d52000405787970f620fe401585cf00ce16843db8049011900ae01f802b01c21ca404d80af0f620fe40d688510002033c5f781b505f60bf4786846b0ffd033e354803f0e521e5c0d6802b00021ddc1d78067050a0ccc3ff826b12c5019e1d7971105f60bf403340af8f6e1ec43ca838d005603840d6803f0e6a1ca43bb84f1019e27940248dbd04ea02bc07e83af02e21f9407540fd820a336a067c001021e3aba064d54d0302044c45d4063854e366201fc7b1007e14643bb80ce807f00ac09986a9000206b401f80c900c6168407e8935015e279466d8dbd07ce0416b9381b481fb018c01f80c9005604cc1d780eb800216840d686a9126a02bc235956b04f6202a057c1ad0002173c3ff8d7c80c700fc06480e1035a00043bb8063009202bc1d7846f0b9e1ffc758810f047e1ddc23786a90d9610cc1f8956b03fa0614415827b05761e5415a837523f102be01f804901921edc046c0e1035a00043bb808d08de173c3ff80af1d621c1c5a740cf8e8e0a62064c2430811018e01f802b026601243bb806313ba1edc046846f015e1c1c58f408d81c206b400081b5021e11d2031c06305b20fe41d74063835a1aa400087770e8e0a6428b83cb00c6181439b81e900aa173c3ff808d1135018e1c68186807f1aa4000877702e6060caa69341030213441c6925b011e27341ce828b044e15b414c89db0dea14342d0804901461bdc58f402b8d5200043bb874b26de0e3c03182f100560a642d085ed0a32145c01f808b00aa06a42df87f5186e0a8496c833d257502be00081ad0b9e1ffc0708f1880c702bc354838f00c611b49b78777004a008412281a905161bd413980550c3502be1c780630d5211b43bb846680c71ddc18a803f871e4dbc00087770a32145c015802d015e1682015c02b0046018a01bc55f0bb900063d8803701c206b400087470f6e5b24281809f1e0d00de067803f01c206b401b800126960dc406487470a9d033e01f838d0716048c3db8b1e807f1edc0518037000200fc1c780cf15422abc52c86b509ca01849b99142819f00fc1c780a3006e00040678b1f15b229b435a84e5102e450a067c03f01c206b400083db01931744656910c807f03840d68777072200fc54c874709e22b9409396be807f000407081ad0092140c04f8bd0806f00043bb839d006e16a401f80cf0f6206d406487470112028c0d6839101c210cc69080eb07421c1c5508aad009244fc54f8c81121503ae0518b1f15b21394024850317a1033e1ce832f006d00fe1ce83f5007d032601b800107e500fe000803f20361edc28181ad016a027c5f540b58e8e026e3bb84f080cb27ac6cc97e9177900fe01b8585035a1d1c61f947903e500de3db80370f62000401f970503f6140c0d680a300ca06b400097050a06197a032c39d0ed2393201bc03f053605ec1ce941900ca05a401b8260807f1ddc000839d0e8e1ec401f81b50112028c04d83a1154216d469787350a2a045cab88aa503d61654556409b81461d1c3bb839d0f6200fc00081b501122ba46978ad90e6a145408b957115ee07ac58d85b10abe200484c40898d0219d422e845b2dda09e4511851d053100fe1ce82c7007e1644382403f8e8e0e7416383770a9e0de43d880010eee1c140fa87b7022e067410086d90f260a92000c09b0f2a0002013c1650dbd000600087770e8e1edc4cc87b70e8e026c000937f0b3a115c01380b3007e16149a7810d00fa01d45878891011257bc0bf840f012a1b3c4b44089813600fc2c287470eee40b4104403f80024dfc3d88457007e5c441fc83af277900fe1ad92a900024dfc3808001062e026c3db8457007e04bc2ce8b0f00fa4dfc01380b30e8e1ec43bb848b03ae022425c8e8301fa0aca044c0272cc100fe3bb851d0629009e00080138eee0292000d2bb0e8e00043d8809b0b3a115c3bb8013004e17042c083e5271e40ec0ac80bb016a1aa4b88824518160ebc0e74027813636f43db87470002167422b8777004e00fc3828589053500fe1b58b59201a40eca75881280271edc3a38001013606b43d8859d007e1ddc0f988510b1202240ac8299012a03ac19386d7034e03245c78013067e0632059c5c11a49000695d80b3013606b42ce87770f2200040f984bd261e0f7a000c0b30002) (ReplayFast.packedGroup 6 0x457340af80022c82056c001156102960008b18812f00045c8409580022c72049c00116f9020e000839880fb000454d406380022b1202fc00114d5014e0008b12809300045ca402580021692003c0010729000e0008007072a1dec3ae800302de058a001c0070ef61d743b4800302aa0dcc37183790b2216340d680250002028c3dc80d50a8100962c68515222e5b4441180e1244227143a884ab1595000e96b80010eba1da40248a7714de2a1439e8025150e004c36d8003255a23e4479887f1fd6014c059843114f229542d987550a1e11fc97884d922420ca41da865d060a224a029ca75217a05bc53c4025800201245428a770ed21ed44cf80a3004a2a0c53c880914e90126051875d02de1d74024805300be0b1c0d5815880bf00041d487b880a71da43b3834f0f6a17441638bb1033e05b45748af715b22c6c2af880c80930004003802508620e6a012c001046a1ee2003c0070eba1dec0ad8049035a366416b95de800f06b4000875d0ef6056c05185a70ed2001c2c485810cbe137403140078092017c3ae877b014600943b487670e3600043bd815b02a6169c1a783410ade0cd4b68830b00a616143d4885101c2018c18c808510ee001a029c99f0cbe57cc1b58f4500a5017e00080250f71014e2978a7915e62a94aa08a9080930094024404d809a028a024c0010eba086c3dc402580921bfc37a835f00a61ed43bd875d0ed23ddc03e80a30106162c32f85830b020a942ad871b05f6009413c824b036a017a012c025012a024c2e883fd2e6d02560a5835904a1024e1ff810881070be40ac90090702146c18e407d9eee1dec19983410a9e097c2c385890b020a940d88736809301f43b4875d0f6a014c3b3885b00f2226404180931f4a01240da885f22c9024e3ae87b500a61d9c42d88990ed201e403e8083014606b43b4875d0f6a1d9c42d80790ef6162c32f85810e360cd489181b51e0a17647d1408386be1dec19c83af0d961cac21982bb0ec24b9c42f885080fb1da43ae87b500a61d9c42d80790ef60f74912817f035a2d6404a81f32bbe2f2432f8c830b120cdc3e0407985f205640b783850b12089202fcfa3141e3e92029c0530e121ed43bd875d0ed21d9c1ae806b01f603d427e805f0a9e042428a816f066a0ccc8e682b7210a06d43018dd3012d017e029806b01fe0d7c1ae83630f6a1da412f805d8002169a029c75d0f6a1da4216810900021da403c807d0f7213fc00081b302c100d600087d2802f0ceca8c92b080230d6c00881d3006a4ac41c4826904f6005c18a81ad00ba1ed434f87a300a5017618a835b0e964ef416a80270eda08a4023959880a70ebc219804717a6226a00bc0010ef6168c00b4047879a147414840358002004419187b503a607641ad869f05e21d2c9bf8349006a0f4c023867f0ef601e4170903b0512168c0dd825e806b00040b580350eda169c2d184df0c69011e178835b26fe0d24008832303a6076434f874b07a60bfc02386730cfe1db404180cb0aa23ca201ac167042d0046000835b05e21d2c196805303361db43da80110c7a192c01a95471d0600a433f877b2de204bc2d1807500b900d6000805306b61d2c3b686ef0c9a18f43da80110336182c178832d0d3e4dfc1a4906b2de200d418a833d05c60a9403a89752b3100d6000937f0ef6168c41a8d851a8a34546c680e519be3654661803501da017a029c35b05e20cb40b582710aa2024c097937f00a5024e1ad82f1065a05ac05286730d3e032c2b94083885e4ee2040c2fb2c7d013e070910080635ea489f81e2805700041cd4017913e00c2009c7b9000300ac0098001002e1684080404d96ce0022015c0130e0a004c040824d002602041278249009a0e2c105877705e617b43a582d30d4e33d40158083009e40fc2448075251e0f4c3b38994809f00ac3db82e5009e0004009804d0716005c0d6875f17d203bc2af93628107013c00092ca8103013400982f30716013c0008220809f013400982f30e960e2c0c3802b00021a9c67a93a313161ddc208811b04ba0b6c28b8083041617b4169804f08f6024c9478767132a4dfc07184730ab1013e026801305e61d2c1c58187005600043538cf52746262c1f1877705a609743db841101020444104808f012a082c0d6849302064d241b0876c802706b40008183002602b4027804d0f6e00ac42880e72ebd02b602787b7002601343ca880b2a6a3172027c01300561edc7ee804d0e961ddc1e94013809a1d2c0158777009e02b43ca8bb716ba0c6c00980a30f124c5407d8725097a08543b640ad814626d4027c02b0f6e000405181e1009d01961918c2a809f068c412404d809e06b402680b513c901363d89479009a000405687470eee0f740c085cf009e06b43db802b00ca095c17280ae809b000405687470eee17341ee81810b9e060c0d680e1003e1b8c3ca8b330686013400b84cd10b102b60008183035a03843db802b015a04b482c81411fba2f4c4d28f0c815b1d1c000804f035a1edc015877713421ffc1ee818100ca095c17280ad0f2a02be5b38ba4815b00ac3db82e5009e06b45b3847880cb013c0d6822e809f00043bb804f011e06043a383dc809f013c01594ef035a1ddc05787250f621d1c05d80650172056417c80c5014602b43ca865f030e40ea062c0010b9e1734226854b09a9)))) (q (q (ReplayFast.packedGroup 6 0x28c0d680ef01ce3c242af80b280b71de4296857500b6445c2e5846f0f6a049202dc05b0aea001c0c181ad01de048c752405b8aea1ed404a805b0306048c0518779035a03bc4618ea500b211bc073405b8f6a0eac92a812480b3016404f8ad880b3032c02d8ac92f2223cc0148cad00b1027e02d80c90122032c051805b15925e4447c887f016e2b2c978811f0abe23f43e386db009606b407097a105263c240a785e11e5e2b341c485a909ba048404f40c980b603242e1800c8193032405d81608193016c36d804b035a038405d80c90712296c1678ef3024a0b92064c0e100961df41498e5303162194591405b81962b5402d80290f6a2b6202dcad515962b2428780a30abe1ed456c8755195a02dc06581ed111214dc1f781e72f3a0f44301855115a2016c56940b78192032a025caa1126e24cc06580f915b2012c53a84a10f6a2b52025c0a301f22b640258a8d2be616a40cd8779075a09b4af9404b81f22b645508ac901961cf417792ad11f2209c02586d511e6443c47d881b0ef224dc49995f30f6a16a456a8689031a2b4cb3586b115965b9c56696e91fe649940bc866308822ad41808085016e04e4c068a39038a070cac3862d032e4e720c6d5f30b520eb4051818d033703840a7418d840654e423440f995420e840658ac900524ab45658cad11e61d54a6740c98e7a2b2202ccfeb206a44fcbd497a715a6084453a4029831a1e6405d8013014603840d6819522a600a40b0815711e63fac07c80c900b200ac1188afd0f022b8a0cac799194a063e2e78f308193454c02c96cd019229ec3c08a7681931df445e869f04864b5c1d382d92e4e131c064418d81f2028c0ab88f311fa3fac3fe83db01c205a40b98193031a16d4149900f0f36017402c96cd031e351c537418f8efa3fec237802a831b44fcbd48265024e06ba0b4c2f907b6028c96b900d0212040c1ce85a92e565ea453a4157a55a473c5709285118e23bc5478b7f14b903e605180f9120a1f0c0c792ad154601cc21b40f981461e640ca815701f206340b488f3206a5e9c553860915410636051879901f244140c6419581461e643bd819505720e841ed8aa31512063c46a819b1542170422b81310866020c0cecbf301c206b434c419b857216d489f8aad26ea47043128c15155d0656877972b032a4ab447d88f3116a40d40cd8ad31542056453a83db26ea2a3431297e114b64704b968ad527a22ad20cdc5150b8240343a18173155a4b6c1ed8a96832b2b8c3cd8ac8831f1f0c9568aa3151e0e844a4415782ae2b740ed8afd21e24ab20abc5af02ae01cc48297f4831b1e640da818d154e056453d418d82ae0f020c3caf30b562bfa0c2d3831e8a536444a41058e961c9c082859a82ff29e44d18af082e309640844135826a039a0b7c8a111fe1d0209ac4110055021652e813514da02140b78a5f2f42028a0b7c13514da05bc051817114d204d45368085122e244c3c388fb11e623f443788b5221e1f1c0bf80df14b505fe534813514da1b4c2e3813514da245c48995f321f629542508a5882e304d43da8a6c82df1a240b841358f3204d4530860916a2296c52f816f22a6004a0b7c13514c2297495688f31fd6299c078913e826b1e64051801314da04d41ed817f0b5205bc5338a5d255a23cc7f597a9238229520bfca57028229740d680e100561a620b7c3db125e295a09aca6d14be16cc09a8a67227e24143e192ad14b904d65368a5f0b661d542a891c107de2954b668907111240e452e408594c205bc05181ad01ce45740bf858103e21eb43d487790f6a04a414a80851fba04d40f9417fabe605bc489891714b2295425081718f6a29a20b7c0a302de0c0c01581ad22ba58dc2c292de82df028c0708a570e960bcc2f78a5f14ba495c2d485b12ba2296a0b6c5c709ad05ae34782cd2aa62d4c55640d18a32015406841698f0a1e1c386923e82cf423418441658d7e5ea20aec69f0ef2063c0ae41598d8205645ab88f30e1a1e120b1c4e50a9105860d680e11e1504e680588fb11f223cc40d8827206a04e49e7415f92922414200914d2001056e02e859682b308e41d286c10f41055e86d87c30e81054e0a988ef11e623f488787c70bbe13941b38ae482a7025405981ef0169053e0658ac924ae2b2a0a6c1ad01c20094795408d8e9202320a5c86504da54620a2c75d0bd103d65968b2901ea1fbc9eb945a81af03840ca40ab81ae48841c340818156426200bc77b07b64aa41fa82f1062a0ebc00b835b10e20d240409661055e011c1148012827308dc34b81a1135900a68ae801f005104ce008801280532f4c2e68f30804300a40108145123504be0af80a281af092406b40b7816e0b3c32c805e80ef0bcc03b412180261dec097841102660aa42c487ab05ee20dc3c58120826710442c482c6825f039c32f412d8ef607e40fb412986b6000a000c00102990496000825a82470004168411d80020872006c00100190106000804082330004247411780022cba088c00103bd04360008ca28217000459c410980025792082c0011395040e0009080820300041c140fd8002576207dc00123e103d60008b5a81df00048a040eb800225aa074c00112cd039e000839681cb00045cc40e380022da206ac00115e9033e0008b8a8197000456b40c580022a1205dc0010b4502d60008b008167) (q (ReplayFast.packedGroup 6 0x10e409a80d8802b1e640259529002a0b0c02c86b5021d0056004804b002a0b3c0384015802a00cc0d695290a06012c06c8c0900724c540514039ada6326c06c4033835a54a400a85030012000c0258b6f16ce0384777401581b20024a94877d026a00ac39a851704b2010413f86cd0146012c60486670cea1b543d48bfb05ca15640d1922126fe005424a898701fe12ac5928478802b03dcad885408013012c06c8c090006090c92a801503ca00cc228842b090a06b407086cd02521ea4163837700125bfc8af854f04ce028c064875900725d8c6078875080a28ba01cc6cd09321ccc0c24009a4aa0b1c910842b0d5e11443558009007204542c9965d0c4a012472d84dd00af150405140498956024a01cc17302aa1d2401c9285012e024c07280cf00924e5c31380c6807323ec47e88bf0ffa064c0938b8117062e14b168b74806700540708039017600ca01cd255006a07943be86d5222e0b742e585c9004100ce06c9255006a06b4ac886ab03ca090c0258c09000600cc5918039011a044c6b98331037e4dec44a403385f20794055845f24aa094c3be85c920b206040478a6f1a8e1f7a00ac0d924aa012c60480030f321df401a805d00ae04243d785a9035a038c0708e8f1e5e22140a887670b92416479992e9030202747298429016e023c33d86690066041c53d80a3010229bc04f905d002a28ea02bc0d924aa00d402e82f900061df402596d1109606b40708503022e445c02b83d5016e083c38d920f100a01d495f411796de3caa084c00300961b4c36a850316de0532071c113028a027433d80d281b354fc7fd8099835a0b945b380e11dd500265b280e316c62d7c4048b608007002414782e500064fe201ac3a905f20422001c3a900120a3c93c82e525b2012c06c8c0904ee09d401a93f10f5e208c9bd80030132028c2a0805d0176162424c817d0c52051a087c0a30102058c02c40358efa1ea43b2809d0b9200d206cc009051e54fc172403581b20f72004c04b059a002c051804b0d6e045c0d6810f0a9203840ea87290eb61374779839d021200d400441178016012c35b874b021f028c02581ad01c2043c6048eea821f4f240d182ad11fe18943e491110ed9037612380dc80ef0e2403b40fd8e9605d201fc779007d03e61d582e681e71ed40de40dd80465bb206dc4470b5a05dc0b392ae819728dc0bb871102ce15e205bc6d50cf6250a04ac41f084e2302025cae5012a02dc0658a8302ae23cc81a94e71532012c1b283db021e5892065c04b01960254051815711e6443cb7383c48097032c04a80a302ae23cc81a88f910fe23ec40d80b70e7a2bcc978811f2f1a2bcc3bc809506ca16a40c385b12be6012c54186d308ae5894a73812902e62a6417a8c5d038219a45d08a68819702540ab88f3206a3fac05b8b1f00523c4cbd340b7819605cc05b80dd052e025405180f30b86036a079c0a3012a068c081925715e5037655780b715fe0254051851111de23cc887829f00b25e84bd18af2816f032c0b980950e7a1e144798feb01e62abc96b80b701b903ce0658173052e2abc04a873d0f0a23cc7f592d701bb2a0cbd48b1e8197032c14b809501462abc47788fd0ffa037428a841125ea2a6206ec0950146036ebc68af28197025457f8aaf11de23cc887929f0b52032cae880b6819b038477940cb852e04ba001d3bd05f22c8c2c780032b210326a10848b2109031e272872f11ae23da028c6c92d36121c02881dd084203cc5fe8250817b12a446a40b7818e2c7a057c0cd0621027e06e94af01b5020600580ae80e3021402f405b8d2e10545c687130dc22052017c0af00c6035406280b500021d54b65400b80e21d243da800b01fa016c45a8095018a1adc3bc80a32e62018c3518081005e016427286510c4a4d4c944807d016603bc0d68999024e1a641378e44805f02043da800b01fa016c45a8095018a1adcb98806300e222fc41087790da611340f2803f015a00bc1bd81eb017a56f4052800f0c4a194426e84d502da0fbc32180d4801f1a8c3a493532042098c33483e1001e0f2a040c0710f6a002c07e805b116a025406286b72e62018c351881b00be57a43129353038218ca038c7b5001603f402d88b51042206c04a80c50d6e014c34389830dce1ba40528625061607ac01780ad01465cc4272806300b24adc0f2805f118a55741ce876b00f9016e051805b108a02b400580c50f6a02540778bd480b71ed404a805b09d2018c2728059108a002c0f2811700be03bc0d682e500c20efc775839d05f20d3c604802b2a525b441a296610ed6564431d405b80b616a441c8071015a020404f80d50b621ed40068094813f002c06283db29ce01f2040c5a90f6a025405a85ad001901c602d85a900e202d42d695d100b101c602d85a9016622ac3fd80ef0bc2157c06a8515020610440b9923700f9016e45580ef0bbd002e03880ad2be602dc06a87b5012a016c03180a309d257cc2d483ad0d1606b407788cb0bbe02d445585c50252002c45a8059145e0b0c1864071814657cc02d80630f6a025404f89a300e2035405281eb010201642e280ef119602d202dc05b01aa027c05695f3016f5b9c2e380b500b2028c3da809501de110a04fc0a30f6a445ca7285a90b860164077815280b71ed402d80b5090a049402d80b5090a1ed404a852d0122) (ReplayFast.packedGroup 6 0xb0c44981c116f5009e00d801f0002028c013873d255a23e447e887f11121f1c017839d07422bdc287979d0abe0f4402185a9196618fc3bd80e10bc2137411583ef007a03f458d87570a7a04dc9de403d803e000454e80130272072c01e40438002028cbc68af6807b027458a402f8002028c00f8027046e1a5cb86802f15ee5e3400f8a9d0146094c1b2863f01ce005a017c0a30002007c01396fd0e321a5c39e801b0a8e17f494985b3013e2bc2013c00115d22b6c1d085b30bcd006e00f800101460d940da802700362ba468e8a76803700042118905046e1a5c1298365255a23ccb869035021a006c5438a790b665e9a00dc001255a23e443f873d0d2e148400d8af7023e4bc2013c365003e06d40008029009e2a1a00fc027127e24ec00f8001005e29dc04b81f12be614fc3bc82f12cc20d6c1d695f3069a18941a2826d15c607ac2058ada805f128404b402784a60d940738001255a23ec40d801f046e019c04b401f803e2a3c12983650146020c04b80010e7a4ab447c887f11f622d4410881b123e08dc34b82cf0086561c1868a6f014201641d695f32a525b442d48a9115265ba491392f102e636ea00fc00101461a5c39f900b02720bbc0e588fb11f223cc45a9035279e539c1ce8097059e0c3402c95292da2007c0178a7b15f638b4013402f800208dc805814911e5009eba78000803f2b6c56e8ae114ee191c716875715c5006e11b82c500b6070447f87c911e640d41b483b905da2722005c03d150d002611f877b018e0234084810700ae046c004932d131e02244c881228003002c00d8365004e001c03e801f01020e84000877b01662c4406a81ad01de004c0ce809f1e16160c05280c7064a017a013c08100020f6c06a801b01661554051401f80360d94000877b00160ebc00f874b07b60c541fa93bd050e4ddc01380e700f659840db8b7b04d2081430c804704fa0a9200fc00b00360d941d780c501020e8403e800705de187409587550b5203540a08e65024e02ca00dc00b015a004c051800105f202cc04080e100360354094801e8037038400d805f000202cc040851507b604d403e811d033a03142d48164803f1d542d9925d14a614ea00dc0a300020be412180b3034606b400d838502f601dc03e92f70d31006e00081ad0346002c0598081071201f4093801b06e651e472580130746033c062401b80020be4059838900fa049c0d1824304a603ac074808125ae0e1c062839d0d82497406a900d04ce05a4081805900a62424482890b121a16a443387f90f8e1f2480a97510332064c2ee83bd09c603b40438565059202a2000c081016a000402880a301f6006c01780ad0efa0be412180b30a22018c03e809b003e06b407080bb024e06547298f31093603fc05b886528f2088c26185f88137090c92d85070709018e3a58389013500be05180b508b2020200dc01b018a017c0518081074603ec3f897a88037020402880fb016a027c052913f120a436c52580ad25ae02cc0b9929e800302d404080d52eea0164000801b0cc6196c2228ea900c62414801802f00a3002c009402f8102021400884f900fa02b41d08c628037035405a80812ee655e436086b9018a027c0524001810202d406a800b2eea01642898755000202cc05185cd0abe04ec20383ef09ba134c0288063005e0094973801b1bf202341fd8fda80a3004c07a40038db6000a025c051009504f60ae804a8023004402541318322012a097c6db0261049636d828282475bc402540c18182012a08ec11d0095007600e804a82430624025411b896a012a08bc8bd009504565d1804a808b01140254113919e012a088d7370095042e372804a821345940254107887a012a07fc307009503e65bf804a81ef1b6ca1840f58c92012a036c06d009503962b8804a81c70a8c02540d989be012a067d68100950336b3c804a819355ec02540c78866012a061c431009502de210804a8157106c025409fa382012a04ec603009502668f0804a80271b6c00940978f6a012a049c7030095023e37a804a811b1b2c02540858d92012a037c6c50095015e34f804a809b1a7402540498d36012a020c2d9009500d627e804a806713ec025401589ee012a004c70b0095000e1d48003002a002417240158756002409240038752000c00a8033004a06b43cc804b0102002407097ff010900ce001803900660b1c09e80348073171422b815a806706b4001804b0a061eb414d8c0900ba015a00ac3a902e6000c02580d900ba002409a810b023606b400a86d32da254a40c080c301ea033200ac1ad0012000c06c804b1812140c00a91170099005606c8009026a046c0d592e901f200e2001c77d00060eac36a824900660364020801501f201bc974831907ba046c3a58749026a0cc444a404184921b541d592d502021aac187401580060eac06c8249002a002401581111fba4afc9de400381c20104001917b002a0dcc3d5842b0131000e001804b012202340248a76811b000c53c404980161cf402593c911fa1f1c47c887f0146000c0208049035a20242af860f25e2016479785e114de047c36984f909ba0482024c04b0d1216a42e285c32792038447e88f50f8e13945bb85dc808300e436984f901460b940d68b67034602ec77940398016028c0018a7b0096068c02c868909ca16b447a4033890a))) (q (ReplayFast.packedGroup 6 0x5a34276803b084e18943bc88fd0f8e23cc8878821124e24ac01f8233001e2aac4c1863102d62ab4b89839d10460c2c55296d10b5207ac553829d28b6223c00c9282800b028c00080150d1202f4003800506b6005c559877900020054344874b001a2aac00d828f0d6e0b34adf830d2e62189402c8a9f2cc24d540e38091043e04fa00dc007000a0d6c00b8ab303e20bc43bc80150e9629c434295f3075a0c841f294d50a9a2a8c0a594032cc201d455280f30abe049443a400d800e001400b8ab303e21de400a874b0be2003453886852be60d341f294d501ee5982006c001239e005434495bf13061894b308015000e001400b8ab3014623f43e388f3221e23ec45a886f124e24ac006800101220ba4b8980df154d005e0038005002e2a9400a8001154622cc05140178052000200ac007000a025c5598001001200a45524009801223cc7f580a3000e16cc3aa96cd227e29c404f8aac8013000400392ad1545001600280038006004a002c0a300121df40068001035a03848ae838900e2231c47988fd11fe443c3e387fd0f92025c00b800502e60de406b80b715762b1c07888ac800b00141c480e1035a0bcc3be874b002e021400a801b0cda1a0433c810110160e7419187d90779006e3a58005035a005c00a808500360b7c26b880b057e019200dc5a90b9a0b042ef84dd022100562268014802f1ffc0c740158192005408882c10b99002600680170012114405181ad22ba004c094804d0036407c03480cd1a69006e1b98765011e034a00bc0170006025a00bc001001a06b4051915d071201c446388fd0ffa23ec43380e105e61df43a580130252153c0089135014e4be402c8dcd023e021405f80b92b860114196802301823742008c001158e2ae423f8ab6801b00341ed80ba801b02ec00080a30036003403880e70d2e231c00b88fb11fe22d43e48097059e0184186839d2da20162006c007003602ec00e801f00221e6405180010d6e0b342a4810f09ca003200fc0b114e2121454f401d800e006c55280e101460004559847f1545006e05d877b0e960bcc00e801b0712090c1698078803b002402e401b8026000403880e1014602ec00d8af7003a495c574401d8ef616a4659811500ba02ac089401b8002231c07080a3144e006c65985b308ae29e4072805c803723f43e388f31fd6038405185dd227e0174228826501ca157c53c400980060072003c01f000e006c03880010026009c01280091605009639180a3005e00dc2d487ff1ada00cc01a8093002a01ac25380251ac900de0658000805f028c000863f0195009e00f80130146001c00d80710002009c581802f005a04cc57b863f153a144c0b7873f05de21a48aa84410cfa031c543402f81460004581807100ae0bb417d82fd05e22a7494288f3206a19f4543823f01c6036c02c402d8002055c57488f30a22443c14f8059022e00b403f810b08a900b608b8001062a03e40458b15048226e405b8ac6804f007c003801b00e20004004c009005204ca00fc007003601c400087790146007c4a3894b012e1a242508a7b075a57cc36a85a900422aec274831e804311bc18080dd0b96114c227805501a209e438d8020803f001c1b28183035a03840bb80bb1d5d00260518001074201cc549873f05de057c0a187530561001e00080a301c21dec00d8071005a0e741d0839f00865b4402c800707b60c540ab88fd0f8e002453c9397006e29da004c00102ae23f43e38485001257cc0ff84e50b5225440134007805a0e84021839f035a028c00f801b00e20d940038a6f005e4572016c001014606b400f801b00e20d94016879902b2004c020800714de457406c805c805b00043bd801b00e20d94016805908ae00f402b80c7010a041c08b824100865b442e2803906d6048404c813d065602ac0968e19020a012a021c01f003601c454e804187b604ca01cc1070466115c1b285c500720dac09e81730e7247ea01ec013001b1714006402d8002028c32980e1035a006c038876f093600b401e83db026601740ab8f172f7223cc1d685b1272e1b0c55c403d81c206b400f83650002001c54e8a8b1e0a1a5496083ad11e62cfc537402d8002055c228801b00e21aac07081ad0146007c3bd88ff0f9200b428a851b0a3a0f2c152803d02662a7201ec3bd05860eec36a81310f561ea49c593971d1900b607088f3206a114400d80710d5606b400f877b06ca0c540038a9d1e0a1eac3d681192d860a9200fc02d003601c400080a3007a04bc06c801e807b06b41b28303000e028c8ae802d003601c4017c48500b900b6000802d01464a1447c88f310fe40d4a738a790c1e29da016c001005a455447f9284805b0d94181800729ce00b40b992db074258442e1819d14ed00b60008365201a00b404b81b5150e4cc40af402d825e170c0814009875a01040044027957e2b8453f976f2dce2bba00fc05700021cfc11f843f00b2007c5638695241623ec433974307a2027457497471629007e1d085b502bd006e00f8001046e006c013802915d24ab44799035005e0f6c0168b03073a3152017c01f00022a740098139039607040368b14805b0004051802915d24ab4479910f11f221fc39e825307b62c0cb45851100b200b41e885250a56157408f966118ba1804634402d86b600840e886d7079e02bc016824b057a) (q (ReplayFast.packedGroup 4 0x4c007800b001a001402e801102c240ac01580c300b1004e007800d000a00040518a9d15d22bdc10392ac801f002c3bd800d000600040518005000e00a428a8ab312e625bc54e8ae9255a23ec47e88ff10ce206c3fe87c9001e2a1c17c8351162a557403880c300b20384ba88127246e2b1c0cc81730856021c0b8810300de0e742d48b1b034a0ef44a881c905960254054400f8002000c0068029000a001c559811d00170034002800f00060004051800702ae23ec47c88f3103621fc887801515662ba458180130efa5a2c024809d00da1d2402c83d103820214bce8af705f208f401682a5016e01c41468441171a002a00ac0010006028c0ab88f31fd60034002800f000e00a45e9913f2f5200540048ff5006100560bf8aa480270034002807f1605003604b800380060032007c0010e7e1cf4547400d8026001c00680b1153e29c436a87792be60eb40078071090a0082007c007001a02c454f80a300020014544937911e6443c47d88b510361cfc34482cf061a01642e285c7154e2a9446486630cb625dc8f993fb03825934555400d81460004002800715124de447d88b510361a2401d86b7059a1894b988a9f001a01c45c681cb03824d54555400d800e00040028a8926f223ec45a86b701460b34b988a9f0d120c3402c844d0da6) (ReplayFast.packedGroup 2 0x18007001e004c000800b00122a92000c013001e00040518005151e2a44070847e8017004c007800b0006000405180e100221144072800d00e2289c53b847f14f100360018011001611440728001250a23cc7f58013001e0034061842b196601bc89f97a915010046000800301464a1447e87c701c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36876 : (runProg 6 (evenMask 217) (s36876,get4 s36876 0) p36876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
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
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h91 h96 h106 h112 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36876 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z958 91),(R Z4588 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1796,(R Z5716 u106 106),Z1796,Z1796⟩,⟨Z2602,(R Z6897 u46 46),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z174 68),Z3712,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1122,(R (R Z4932 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1964,Z6058,Z1964,Z1964⟩,⟨(R u117 Z2751 117),(R Z7168 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3880,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R (R Z5034 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2072,Z6350,Z2072,Z2072⟩,⟨Z2901,Z7441,Z2901,Z2901⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4150 u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1496,(R Z5268 u106 106),Z1496,Z1496⟩,⟨Z2322,Z6634,Z2322,Z2322⟩,⟨(R (R Z3179 u46 46) u64 64),Z7675,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z4651 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R (R Z5768 u106 106) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2663 u123 123),(R Z6978 u46 46),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z228,Z3741,Z228,Z228⟩,⟨Z1157,(R (R Z4968 u15 15) u79 79),Z1157,Z1157⟩,⟨Z1981,Z6142,Z1981,Z1981⟩,⟨(R u117 Z2784 117),(R Z7283 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4058 u15 15) u79 79),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1330,(R (R Z5056 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2145,Z6418,Z2145,Z2145⟩,⟨(R u57 Z2929 57),Z7466,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4228 u112 112),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u32 Z1557 32),Z5352,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6702,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R Z3233 u64 64),(R Z7733 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨(R u117 Z1056 117),Z4686,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R Z5838 u112 112),Z1871,Z1871⟩,⟨(R u124 Z2700 124),Z7065,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z302 u15 15),Z3793,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1181,(R (R Z4997 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2013,(R Z6218 u46 46),Z2013,Z2013⟩,⟨(R u53 Z2821 53),(R Z7353 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z523,(R (R (R Z4084 u15 15) u79 79) u106 106),Z523,Z523⟩,⟨(R u91 Z1379 91),(R Z5156 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2217,Z6474,Z2217,Z2217⟩,⟨(R u57 Z2954 57),(R (R Z7527 u30 30) u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z864,Z4310,Z864,Z864⟩,⟨(R u1 Z1663 1),Z5411,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z6776,Z2438,Z2438⟩,⟨Z3327,(R Z7787 u46 46),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3651,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1102 u30 30),(R (R Z4913 u15 15) u79 79),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1928,(R Z5990 u30 30),Z1928,Z1928⟩,⟨(R u53 Z2732 53),(R Z7114 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3833,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1224,Z1224⟩,⟨Z2033,Z6282,Z2033,Z2033⟩,⟨Z2871,(R Z7407 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4104 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1435 124),(R Z5198 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2247,(R Z6550 u30 30),Z2247,Z2247⟩,⟨(R u124 Z3093 124),(R Z7646 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z911,Z4510,Z911,Z911⟩,⟨Z1744,(R Z5568 u112 112),Z1744,Z1744⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6839 u30 30),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z4598,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z5723,Z1808,Z1808⟩,⟨Z2610,Z6917,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z186 1),Z3719,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1126,(R (R Z4938 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨(R u53 Z2755 53),(R Z7192 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1310 u30 30),(R (R (R Z5038 u15 15) u79 79) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2081 u112 112),Z6366,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u128 Z2905 128),(R Z7448 u30 30),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4166,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1531,Z5281,Z1531,Z1531⟩,⟨Z2328,Z6654,Z2328,Z2328⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7691 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z4655 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R Z5782 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2669,(R Z7023 u46 46),Z2669,Z2669⟩⟩,⟨⟨Z251,Z3759,Z251,Z251⟩,⟨Z1163,(R (R (R Z4972 u15 15) u79 79) u112 112),Z1163,Z1163⟩,⟨Z1992,(R Z6156 u46 46),Z1992,Z1992⟩,⟨(R u117 Z2788 117),Z7299,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z464,(R (R Z4066 u15 15) u79 79),Z464,Z464⟩,⟨Z1336,Z5064,Z1336,Z1336⟩,⟨Z2160,(R Z6434 u46 46),Z2160,Z2160⟩,⟨(R u121 Z2934 121),Z7472,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4250,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u91 Z1592 91),(R (R Z5375 u106 106) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨(R u128 Z3245 128),(R Z7739 u30 30),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z4702,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R Z5843 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u124 Z2707 124),(R Z7072 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z311,Z3800,Z311,Z311⟩,⟨(R u32 Z1187 32),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2020,Z6234,Z2020,Z2020⟩,⟨(R u117 Z2835 117),(R Z7366 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z546,(R (R Z4090 u15 15) u79 79),Z546,Z546⟩,⟨(R (R u91 Z1391 91) u123 123),Z5164,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2224,(R Z6494 u30 30),Z2224,Z2224⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7601 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z879,Z4386,Z879,Z879⟩,⟨(R u65 Z1698 65),Z5528,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u112 112),Z6787,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3339,(R Z7812 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3677,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,(R (R Z4917 u15 15) u79 79),Z1107,Z1107⟩,⟨(R Z1946 u46 46),Z6010,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2738 117),(R Z7132 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3841,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1233 u96 96),(R (R (R Z5020 u15 15) u79 79) u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2044,Z6302,Z2044,Z2044⟩,⟨(R Z2883 u64 64),Z7423,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4114 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1469 u30 30),Z5206,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2266 u60 60),Z6570,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7650 u30 30),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z916,Z4530,Z916,Z916⟩,⟨(R Z1762 u106 106),Z5657,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6845 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z4618,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,(R Z5734 u112 112),Z1816,Z1816⟩,⟨Z2634,Z6934,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z207 65),Z3729,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R (R Z4943 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1972,Z6094,Z1972,Z1972⟩,⟨(R u53 Z2759 53),(R Z7228 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3971,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,(R (R Z5043 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u57 Z2089 57),Z6382,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),Z7454,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4182,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5296 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2339,Z6666,Z2339,Z2339⟩,⟨(R u128 Z3198 128),Z7699,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3586,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4666 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R Z5796 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2679,Z7038,Z2679,Z2679⟩⟩,⟨⟨Z270,Z3775,Z270,Z270⟩,⟨Z1169,(R (R Z4977 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2004,Z6182,Z2004,Z2004⟩,⟨(R u53 Z2807 53),Z7304,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4076 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1340,Z5072,Z1340,Z1340⟩,⟨Z2196,Z6450,Z2196,Z2196⟩,⟨(R u121 Z2942 121),(R Z7483 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4274 u106 106),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1611 32),Z5384,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2406,(R Z6744 u46 46),Z2406,Z2406⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7754 u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,Z4718,Z1070,Z1070⟩,⟨(R u117 Z1905 117),Z5954,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),Z7077,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3823,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1202 32),(R (R Z5006 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2024,Z6250,Z2024,Z2024⟩,⟨(R u117 Z2845 117),(R Z7388 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4094 u15 15) u79 79) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1405 32),(R Z5174 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2233,(R Z6518 u46 46),Z2233,Z2233⟩,⟨(R u121 Z2981 121),Z7637,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z888,Z4414,Z888,Z888⟩,⟨Z1712,(R (R Z5544 u106 106) u112 112),Z1712,Z1712⟩,⟨(R (R Z2452 u79 79) u112 112),Z6794,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3353,(R Z7827 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3689,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R (R Z4923 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1951,Z6022,Z1951,Z1951⟩,⟨(R u117 Z2742 117),(R Z7141 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3868,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5024 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2053,Z6318,Z2053,Z2053⟩,⟨Z2891,Z7429,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4118 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1474,(R Z5251 u112 112),Z1474,Z1474⟩,⟨(R u124 Z2278 124),Z6594,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7657,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z940,(R Z4554 u106 106),Z940,Z940⟩,⟨Z1777,(R Z5680 u112 112),Z1777,Z1777⟩,⟨Z2560,Z6866,Z2560,Z2560⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4634,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z5749,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,Z6943,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z214 65),Z3735,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R (R Z4948 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1976,Z6122,Z1976,Z1976⟩,⟨(R u53 Z2763 53),(R Z7254 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4052 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,(R (R Z5049 u15 15) u79 79),Z1325,Z1325⟩,⟨(R u121 Z2125 121),Z6394,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z7458,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4206,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R Z1551 u78 78),Z5305,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2346,Z6682,Z2346,Z2346⟩,⟨Z3211,Z7703,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3594,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4672 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z5809,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2693,Z7056,Z2693,Z2693⟩⟩,⟨⟨(R Z279 u78 78),Z3783,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1177,(R (R Z4993 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2009,Z6202,Z2009,Z2009⟩,⟨(R u53 Z2817 53),(R Z7328 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4080 u15 15) u79 79),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1372 91),Z5136,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2211,Z6458,Z2211,Z2211⟩,⟨Z2946,Z7504,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z843 65),Z4290,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5398 u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2413,Z6767,Z2413,Z2413⟩,⟨(R u128 (R (R Z3314 u96 96) u112 112) 128),(R Z7760 u30 30),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1097 u30 30),(R (R Z4907 u15 15) u79 79),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1913 117),Z5974,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),(R Z7085 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z334,Z3829,Z334,Z334⟩,⟨Z1212,(R (R Z5011 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2028,Z6270,Z2028,Z2028⟩,⟨Z2857,Z7399,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4100 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1423 91),Z5186,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2240 u123 123),(R Z6534 u30 30),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7641,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z901,(R Z4486 u112 112),Z901,Z901⟩,⟨Z1734,(R Z5559 u112 112),Z1734,Z1734⟩,⟨Z2472,(R Z6819 u30 30),Z2472,Z2472⟩,⟨Z3373,(R Z7838 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3696,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R (R Z4928 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1959,Z6042,Z1959,Z1959⟩,⟨(R u117 Z2747 117),Z7155,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3876,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5029 u15 15) u79 79) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2060,(R Z6334 u46 46),Z2060,Z2060⟩,⟨(R u128 Z2896 128),(R Z7434 u30 30),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,⟨Z1481,(R Z5261 u112 112),Z1481,Z1481⟩,⟨(R Z2318 u46 46),(R Z6614 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7669 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4570 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1789,(R Z5691 u112 112),Z1789,Z1789⟩,⟨Z2585,(R Z6879 u46 46),Z2585,Z2585⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z961 91),(R Z4593 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1802,(R Z5718 u112 112),Z1802,Z1802⟩,⟨Z2607,Z6902,Z2607,Z2607⟩⟩,⟨⟨Z175,Z3713,Z175,Z175⟩,⟨Z1123,(R (R Z4933 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1965,(R Z6062 u30 30),Z1965,Z1965⟩,⟨(R u117 Z2752 117),Z7173,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨Z1288,(R (R Z5035 u15 15) u79 79),Z1288,Z1288⟩,⟨(R Z2077 u112 112),Z6354,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u128 Z2902 128),Z7442,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4154,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1497,(R Z5271 u106 106),Z1497,Z1497⟩,⟨Z2323,(R Z6638 u46 46),Z2323,Z2323⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7678 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z4652 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),(R (R Z5770 u106 106) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2665 u123 123),(R Z6995 u30 30),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u14 Z242 14),Z3754,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1158,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1158,Z1158⟩,⟨Z1982,Z6146,Z1982,Z1982⟩,⟨(R u117 Z2785 117),Z7295,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4059 u15 15) u79 79),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1331,Z5057,Z1331,Z1331⟩,⟨Z2151,Z6422,Z2151,Z2151⟩,⟨(R u121 Z2931 121),Z7468,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z4230,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 Z1562 32),(R Z5356 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6716,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R Z3234 u64 64),(R Z7735 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3615,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),Z4690,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),(R Z5839 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2701 124),Z7068,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z303 u15 15),Z3794,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1182,(R (R Z4998 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2014,(R Z6220 u46 46),Z2014,Z2014⟩,⟨(R u53 Z2822 53),(R Z7356 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4086 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),Z5157,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2219,(R Z6478 u46 46),Z2219,Z2219⟩,⟨(R u57 Z2955 57),(R Z7553 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z869,Z4374,Z869,Z869⟩,⟨(R u65 Z1689 65),Z5417,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z6781,Z2439,Z2439⟩,⟨Z3331,(R Z7804 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3671,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,(R (R (R Z4914 u15 15) u79 79) u112 112),Z1103,Z1103⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z7123,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3835,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z5016 u15 15) u79 79) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2035,Z6286,Z2035,Z2035⟩,⟨Z2878,(R Z7413 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4106 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1436 124),Z5199,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2249,(R (R Z6554 u30 30) u46 46),Z2249,Z2249⟩,⟨(R u124 Z3094 124),(R Z7647 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z913,(R Z4514 u106 106),Z913,Z913⟩,⟨Z1750,(R Z5570 u112 112),Z1750,Z1750⟩,⟨Z2507,(R Z6842 u30 30),Z2507,Z2507⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4600,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,(R Z5725 u112 112),Z1813,Z1813⟩,⟨Z2611,Z6919,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z193 1),Z3721,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1127,(R (R Z4940 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1969,Z6082,Z1969,Z1969⟩,⟨(R u53 Z2756 53),Z7193,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1311 u30 30),(R (R (R Z5040 u15 15) u79 79) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2082 u112 112),Z6370,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2908,(R (R Z7449 u30 30) u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u14 Z653 14),Z4170,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1533,Z5283,Z1533,Z1533⟩,⟨Z2330,(R Z6658 u46 46),Z2330,Z2330⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7693 u30 30) u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z4657 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R Z5785 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2670,(R Z7027 u46 46),Z2670,Z2670⟩⟩,⟨⟨Z257,Z3761,Z257,Z257⟩,⟨Z1164,(R (R Z4973 u15 15) u79 79),Z1164,Z1164⟩,⟨Z1995,Z6158,Z1995,Z1995⟩,⟨(R u117 Z2789 117),Z7301,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z469,(R (R Z4067 u15 15) u79 79),Z469,Z469⟩,⟨Z1337,Z5065,Z1337,Z1337⟩,⟨(R Z2161 u46 46),(R Z6436 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2939 121),(R Z7475 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z4252,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1594,(R Z5376 u106 106),Z1594,Z1594⟩,⟨Z2402,Z6736,Z2402,Z2402⟩,⟨(R u128 Z3246 128),(R (R Z7744 u30 30) u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z4706,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),(R Z5845 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2709 124),Z7073,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z317,Z3801,Z317,Z317⟩,⟨(R u32 Z1190 32),(R (R Z5003 u15 15) u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2021,Z6238,Z2021,Z2021⟩,⟨(R u117 Z2836 117),(R Z7373 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4091 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5165 u112 112),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2226,Z6498,Z2226,Z2226⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7619 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z882,(R Z4394 u112 112),Z882,Z882⟩,⟨(R u65 Z1700 65),Z5531,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6788,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3341,(R Z7819 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3682,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,(R (R Z4919 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z1948 u46 46),(R Z6014 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2739 117),(R (R Z7133 u30 30) u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3854,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1234 u96 96),(R (R Z5021 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2047,Z6306,Z2047,Z2047⟩,⟨(R Z2884 u64 64),(R Z7424 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4115 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1470 u30 30),Z5207,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2267 u60 60),Z6578,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3098 124),Z7654,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z917,Z4538,Z917,Z917⟩,⟨(R Z1763 u106 106),Z5662,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z4624 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,(R Z5736 u112 112),Z1817,Z1817⟩,⟨Z2635,(R Z6936 u30 30),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),Z3730,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,(R (R Z4944 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1973,Z6106,Z1973,Z1973⟩,⟨(R u53 Z2760 53),Z7242,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4049 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1319,(R (R Z5045 u15 15) u79 79),Z1319,Z1319⟩,⟨(R u57 Z2095 57),(R Z6386 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z7455,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4186,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R Z1548 u96 96),(R Z5297 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2342,(R Z6674 u46 46),Z2342,Z2342⟩,⟨(R u128 Z3199 128),Z7700,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z4668 u112 112),Z1023,Z1023⟩,⟨(R u68 Z1857 68),(R Z5798 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2690 u60 60),Z7042,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z275 u78 78),Z3776,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1172,(R (R Z4978 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2005,Z6186,Z2005,Z2005⟩,⟨(R u53 Z2808 53),Z7309,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4077 u15 15) u79 79),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1368 91),Z5084,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2198,(R Z6453 u30 30),Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R Z7484 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4278,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1612 32),(R Z5390 u112 112),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2407,Z6745,Z2407,Z2407⟩,⟨(R u128 Z3292 128),(R (R Z7755 u30 30) u46 46),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3639,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1076,Z4730,Z1076,Z1076⟩,⟨(R u117 Z1907 117),Z5958,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),(R Z7078 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z330,Z3826,Z330,Z330⟩,⟨Z1205,(R (R Z5007 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2025,(R Z6254 u30 30),Z2025,Z2025⟩,⟨(R u117 Z2846 117),(R Z7392 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4095 u15 15) u79 79) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1406 32),(R Z5177 u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2236 u123 123),(R Z6520 u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z3010 57),Z7638,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z895,Z4418,Z895,Z895⟩,⟨Z1720,(R Z5550 u106 106),Z1720,Z1720⟩,⟨Z2459,(R Z6796 u30 30),Z2459,Z2459⟩,⟨Z3355,(R Z7833 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3690,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,(R (R Z4925 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1952,Z6030,Z1952,Z1952⟩,⟨(R u117 Z2743 117),Z7143,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3873,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R (R Z5025 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2055,Z6322,Z2055,Z2055⟩,⟨(R u128 Z2893 128),(R Z7430 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z599,(R (R Z4119 u15 15) u79 79),Z599,Z599⟩,⟨Z1476,Z5257,Z1476,Z1476⟩,⟨(R (R Z2290 u106 106) u112 112),Z6602,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7658,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4558 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1782,(R Z5687 u112 112),Z1782,Z1782⟩,⟨Z2576,(R Z6870 u46 46),Z2576,Z2576⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z4646,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),(R (R Z5754 u106 106) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,(R Z6967 u46 46),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z3737,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,(R (R Z4950 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u117 Z2780 117),Z7275,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4054 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R (R Z5050 u15 15) u79 79),Z1326,Z1326⟩,⟨(R u121 Z2126 121),Z6402,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z7461,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z758,Z4210,Z758,Z758⟩,⟨(R (R Z1552 u78 78) u96 96),Z5306,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2347,(R Z6690 u46 46),Z2347,Z2347⟩,⟨Z3229,(R Z7719 u46 46),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3595,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),Z4674,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),(R Z5817 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2694 124),(R Z7058 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z280 u78 78),Z3784,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1178,(R (R Z4994 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2010,Z6206,Z2010,Z2010⟩,⟨(R u53 Z2818 53),(R Z7333 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4081 u15 15) u79 79) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1373 91),Z5137,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2212,Z6462,Z2212,Z2212⟩,⟨(R u57 Z2951 57),(R Z7508 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4294,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5399 u112 112),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2415,(R Z6769 u30 30),Z2415,Z2415⟩,⟨Z3317,(R (R Z7763 u30 30) u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),(R (R Z4910 u15 15) u79 79),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1914 117),Z5978,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2728 53),(R Z7091 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3830,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1215,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1215,Z1215⟩,⟨Z2029,Z6274,Z2029,Z2029⟩,⟨Z2859,Z7400,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4101 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5188,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R Z2241 u123 123),(R Z6538 u30 30),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7643 u30 30),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z903,Z4490,Z903,Z903⟩,⟨Z1735,Z5562,Z1735,Z1735⟩,⟨(R (R Z2475 u46 46) u64 64),Z6823,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3375,(R Z7843 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3707,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,(R (R Z4929 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1961,Z6046,Z1961,Z1961⟩,⟨(R u117 Z2748 117),(R Z7159 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3877,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5030 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2062,(R Z6336 u46 46),Z2062,Z2062⟩,⟨Z2897,Z7438,Z2897,Z2897⟩⟩,⟨⟨Z644,Z4134,Z644,Z644⟩,⟨Z1485,Z5263,Z1485,Z1485⟩,⟨(R Z2319 u46 46),Z6618,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7670,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 Z952 91),(R Z4574 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1790,(R Z5692 u112 112),Z1790,Z1790⟩,⟨Z2599,Z6886,Z2599,Z2599⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z966,(R Z4594 u112 112),Z966,Z966⟩,⟨Z1803,Z5719,Z1803,Z1803⟩,⟨Z2608,Z6910,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z176 1),Z3716,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,(R (R Z4935 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1966,Z6070,Z1966,Z1966⟩,⟨Z2753,(R Z7184 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨Z1296,(R (R (R Z5036 u15 15) u79 79) u112 112),Z1296,Z1296⟩,⟨(R Z2078 u112 112),Z6358,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u128 Z2903 128),(R Z7444 u30 30),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4158,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1498,(R Z5272 u106 106),Z1498,Z1498⟩,⟨Z2325,(R Z6640 u46 46),Z2325,Z2325⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7679,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z4653 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),(R (R Z5773 u106 106) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R Z7005 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u14 Z243 14),Z3756,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1160,(R (R Z4970 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1984,Z6150,Z1984,Z1984⟩,⟨(R u117 Z2786 117),(R Z7297 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z456,(R (R Z4060 u15 15) u79 79),Z456,Z456⟩,⟨Z1334,Z5062,Z1334,Z1334⟩,⟨(R Z2157 u46 46),Z6426,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7470 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4234,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1568,(R Z5366 u112 112),Z1568,Z1568⟩,⟨(R (R Z2398 u78 78) u112 112),Z6719,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R Z3235 u64 64),(R Z7736 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3617,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),Z4692,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),(R Z5841 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2703 124),Z7070,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z304,Z3795,Z304,Z304⟩,⟨(R u32 Z1184 32),(R (R Z5000 u15 15) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2016,Z6222,Z2016,Z2016⟩,⟨(R u117 Z2833 117),(R Z7357 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4088 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5158 u112 112),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2220,(R Z6480 u46 46),Z2220,Z2220⟩,⟨(R u57 Z2956 57),(R Z7568 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z875,Z4378,Z875,Z875⟩,⟨(R u65 Z1692 65),Z5521,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,(R Z6783 u30 30),Z2441,Z2441⟩,⟨Z3333,Z7806,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3674,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,(R (R Z4915 u15 15) u79 79),Z1104,Z1104⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨(R u53 Z2736 53),(R Z7128 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3837,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1230 u96 96),(R (R (R Z5017 u15 15) u79 79) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2038,Z6294,Z2038,Z2038⟩,⟨(R Z2880 u64 64),Z7414,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4108 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,(R Z5201 u112 112),Z1447,Z1447⟩,⟨Z2255,(R (R Z6556 u30 30) u46 46),Z2255,Z2255⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7648 u30 30) u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z914,Z4518,Z914,Z914⟩,⟨(R Z1760 u106 106),(R Z5571 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6843 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4602,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,(R Z5732 u112 112),Z1814,Z1814⟩,⟨Z2613,Z6923,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z202 65),Z3725,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,(R (R Z4941 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1970,(R Z6086 u46 46),Z1970,Z1970⟩,⟨(R u53 Z2757 53),Z7197,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1313 u30 30),(R (R (R Z5041 u15 15) u79 79) u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R Z7450 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4174,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1535,Z5288,Z1535,Z1535⟩,⟨Z2334,(R Z6660 u46 46),Z2334,Z2334⟩,⟨(R u128 Z3196 128),(R Z7694 u30 30),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z4658 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R Z5788 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2672,Z7028,Z2672,Z2672⟩⟩,⟨⟨Z258,Z3762,Z258,Z258⟩,⟨Z1165,(R (R Z4974 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1998,Z6162,Z1998,Z1998⟩,⟨Z2805,Z7302,Z2805,Z2805⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4068 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1338,(R Z5066 u112 112),Z1338,Z1338⟩,⟨Z2189,Z6438,Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z7476,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z4258,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u91 Z1597 91),(R Z5381 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2403,(R Z6738 u30 30),Z2403,Z2403⟩,⟨(R u128 Z3247 128),(R Z7749 u30 30),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z4707,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R Z5846 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2710 124),Z7074,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z323,Z3803,Z323,Z323⟩,⟨(R u32 Z1191 32),(R (R Z5004 u15 15) u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2022,Z6242,Z2022,Z2022⟩,⟨(R u117 Z2843 117),(R Z7379 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4092 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5168,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2228,Z6502,Z2228,Z2228⟩,⟨(R u121 Z2977 121),(R Z7623 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z885,Z4398,Z885,Z885⟩,⟨(R u65 Z1703 65),(R Z5535 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6789 u46 46),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3351,Z7820,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3683,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1110,(R (R Z4920 u15 15) u79 79),Z1110,Z1110⟩,⟨(R Z1949 u46 46),(R Z6016 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2740 117),(R Z7134 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3861,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,(R (R (R Z5022 u15 15) u79 79) u112 112),Z1235,Z1235⟩,⟨Z2050,(R Z6310 u30 30),Z2050,Z2050⟩,⟨(R Z2885 u64 64),Z7425,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4116 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1471 u30 30),Z5223,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2268 u60 60),Z6582,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7655,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨Z924,Z4550,Z924,Z924⟩,⟨(R Z1764 u106 106),(R Z5671 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6859 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z4626,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,(R Z5737 u112 112),Z1818,Z1818⟩,⟨Z2639,Z6937,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3732,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R (R (R Z4945 u15 15) u79 79) u112 112),Z1137,Z1137⟩,⟨Z1974,Z6110,Z1974,Z1974⟩,⟨(R u53 Z2761 53),(R Z7250 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4050 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1320,(R (R Z5046 u15 15) u79 79),Z1320,Z1320⟩,⟨(R u121 Z2121 121),(R Z6388 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),Z7456,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4190,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5301,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2344,(R Z6676 u46 46),Z2344,Z2344⟩,⟨(R u128 Z3200 128),(R Z7701 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4670 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z5802,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2691 u60 60),Z7048,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z276 u78 78),Z3778,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1175,(R (R Z4991 u15 15) u79 79),Z1175,Z1175⟩,⟨Z2007,Z6190,Z2007,Z2007⟩,⟨(R u53 Z2809 53),(R Z7316 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4078 u15 15) u79 79),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1369 91),(R Z5108 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2207,(R Z6454 u30 30),Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7486,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4282,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1614 32),Z5396,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2409,Z6749,Z2409,Z2409⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7756 u30 30),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3641,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1082,(R (R Z4904 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u117 Z1909 117),Z5966,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2724 53),Z7079,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3827,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1209,(R (R Z5008 u15 15) u79 79),Z1209,Z1209⟩,⟨Z2026,Z6262,Z2026,Z2026⟩,⟨(R u117 Z2847 117),(R Z7393 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4096 u15 15) u79 79) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5182,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2238 u123 123),Z6522,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z3011 57),(R Z7639 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z897,(R Z4474 u106 106),Z897,Z897⟩,⟨Z1726,Z5551,Z1726,Z1726⟩,⟨Z2461,(R Z6802 u46 46),Z2461,Z2461⟩,⟨Z3357,Z7834,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3691,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,(R (R Z4926 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1954,Z6034,Z1954,Z1954⟩,⟨(R u117 Z2744 117),(R Z7148 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3874,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R (R Z5027 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2056,Z6326,Z2056,Z2056⟩,⟨(R u128 Z2894 128),Z7431,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4120 u15 15) u79 79),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1478,(R Z5258 u106 106),Z1478,Z1478⟩,⟨Z2295,Z6606,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7661,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4562 u106 106) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1787,(R Z5688 u112 112),Z1787,Z1787⟩,⟨Z2581,(R Z6874 u46 46),Z2581,Z2581⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z4648,Z992,Z992⟩,⟨(R u4 Z1828 4),(R Z5755 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2660 u123 123),(R Z6972 u30 30),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3738,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1152,(R (R Z4951 u15 15) u79 79),Z1152,Z1152⟩,⟨Z1978,(R Z6130 u30 30),Z1978,Z1978⟩,⟨(R u117 Z2782 117),(R Z7279 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z436,(R (R Z4056 u15 15) u79 79),Z436,Z436⟩,⟨Z1328,(R (R Z5052 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u121 Z2128 121),Z6406,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z7462,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R Z4214 u106 106),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨Z2382,(R Z6692 u46 46),Z2382,Z2382⟩,⟨Z3230,(R Z7723 u46 46),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3596,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),Z4676,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),(R Z5819 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2697 124),Z7062,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z281,Z3787,Z281,Z281⟩,⟨Z1179,(R (R (R Z4995 u15 15) u79 79) u112 112),Z1179,Z1179⟩,⟨Z2011,Z6210,Z2011,Z2011⟩,⟨(R u53 Z2819 53),(R Z7339 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z4082 u15 15) u79 79) u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1375 91),(R Z5138 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2213,Z6466,Z2213,Z2213⟩,⟨(R u57 Z2952 57),(R Z7518 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4298,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5402 u112 112),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2418,Z6773,Z2418,Z2418⟩,⟨Z3319,(R (R Z7764 u30 30) u46 46),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3647,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1100 u30 30),(R (R (R Z4911 u15 15) u79 79) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1917 117),Z5982,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2729 53),Z7098,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3831,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1218,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1218,Z1218⟩,⟨Z2030,(R Z6278 u46 46),Z2030,Z2030⟩,⟨Z2865,(R Z7401 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4102 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5189,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2242,(R Z6542 u30 30),Z2242,Z2242⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7644 u30 30),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z905,Z4498,Z905,Z905⟩,⟨Z1736,(R Z5566 u112 112),Z1736,Z1736⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6825 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3708,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1120,(R (R (R Z4930 u15 15) u79 79) u112 112),Z1120,Z1120⟩,⟨Z1962,Z6050,Z1962,Z1962⟩,⟨(R u117 Z2749 117),(R Z7163 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3878,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5031 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2066,Z6338,Z2066,Z2066⟩,⟨(R u128 Z2899 128),Z7439,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z645,Z4142,Z645,Z645⟩,⟨Z1487,Z5266,Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z6622,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7673,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4582 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1792,Z5704,Z1792,Z1792⟩,⟨Z2600,Z6888,Z2600,Z2600⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z4596 u112 112),Z970,Z970⟩,⟨Z1805,Z5720,Z1805,Z1805⟩,⟨Z2609,Z6914,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z180 1),Z3718,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R (R Z4936 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1967,Z6074,Z1967,Z1967⟩,⟨(R u53 Z2754 53),Z7191,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R (R (R Z5037 u15 15) u79 79) u112 112),Z1302,Z1302⟩,⟨(R Z2080 u112 112),(R Z6362 u30 30),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2904,(R Z7447 u30 30),Z2904,Z2904⟩⟩,⟨⟨(R Z650 u78 78),(R Z4162 u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1499,(R Z5276 u106 106),Z1499,Z1499⟩,⟨Z2326,Z6642,Z2326,Z2326⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7682 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z4654 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),(R Z5778 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2667,(R Z7018 u46 46),Z2667,Z2667⟩⟩,⟨⟨(R u14 Z248 14),Z3758,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1161,(R (R Z4971 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1986,(R Z6154 u46 46),Z1986,Z1986⟩,⟨(R u117 Z2787 117),Z7298,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4065 u15 15) u79 79),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1335,(R Z5063 u106 106),Z1335,Z1335⟩,⟨(R Z2159 u46 46),Z6430,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2933 121),Z7471,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u32 Z778 32),Z4238,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u91 Z1590 91),Z5372,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6727 u46 46),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3237,(R Z7738 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3619,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z4694,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R Z5842 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2706 124),Z7071,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z306 u15 15),Z3799,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1186,(R (R Z5001 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2018,Z6226,Z2018,Z2018⟩,⟨(R u117 Z2834 117),(R (R Z7358 u30 30) u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4089 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5161,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2222,Z6486,Z2222,Z2222⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7574 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z877,(R Z4382 u106 106),Z877,Z877⟩,⟨(R u65 Z1694 65),(R Z5525 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,Z6785,Z2444,Z2444⟩,⟨Z3337,Z7810,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,(R (R Z4916 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z1945 u46 46),Z6006,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2737 117),(R Z7131 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3840,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1232 u96 96),(R (R (R Z5019 u15 15) u79 79) u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2039,Z6298,Z2039,Z2039⟩,⟨(R Z2881 u64 64),(R Z7419 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4113 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1464,Z5204,Z1464,Z1464⟩,⟨Z2264,(R Z6562 u30 30),Z2264,Z2264⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7649 u30 30),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z915,(R Z4526 u112 112),Z915,Z915⟩,⟨Z1761,(R Z5656 u112 112),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6844 u30 30) u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z4606,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,(R Z5733 u112 112),Z1815,Z1815⟩,⟨Z2623,Z6933,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z206 65),Z3727,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1129,Z1129⟩,⟨Z1971,Z6090,Z1971,Z1971⟩,⟨(R u53 Z2758 53),(R Z7198 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3958,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1314 u30 30),(R (R Z5042 u15 15) u79 79),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u57 Z2086 57),Z6378,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),(R Z7451 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4175,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1544,(R Z5294 u112 112),Z1544,Z1544⟩,⟨Z2336,Z6662,Z2336,Z2336⟩,⟨(R u128 Z3197 128),(R Z7695 u30 30),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨(R u68 Z1015 68),(R Z4659 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z5792,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2678,(R Z7031 u46 46),Z2678,Z2678⟩⟩,⟨⟨Z264,Z3763,Z264,Z264⟩,⟨Z1166,(R (R Z4975 u15 15) u79 79),Z1166,Z1166⟩,⟨Z2001,Z6174,Z2001,Z2001⟩,⟨Z2806,(R Z7303 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4074 u15 15) u79 79),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1339,Z5071,Z1339,Z1339⟩,⟨Z2194,Z6442,Z2194,Z2194⟩,⟨(R u121 Z2941 121),(R Z7479 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z4266,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5383 u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2404,Z6742,Z2404,Z2404⟩,⟨(R Z3263 u123 123),(R Z7751 u30 30),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),Z4714,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R Z5849 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2715,Z7076,Z2715,Z2715⟩⟩,⟨⟨(R Z328 u79 79),Z3806,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1197 32),(R (R (R Z5005 u15 15) u79 79) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2023,Z6246,Z2023,Z2023⟩,⟨(R u117 Z2844 117),(R Z7384 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4093 u15 15) u79 79) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5171,Z1394,Z1394⟩,⟨Z2230,Z6506,Z2230,Z2230⟩,⟨(R u121 Z2979 121),(R Z7633 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z887,Z4406,Z887,Z887⟩,⟨Z1706,Z5538,Z1706,Z1706⟩,⟨(R (R Z2451 u79 79) u112 112),Z6790,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3352,Z7824,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3684,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,(R (R Z4921 u15 15) u79 79),Z1113,Z1113⟩,⟨(R Z1950 u46 46),Z6018,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2741 117),(R Z7135 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3866,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R (R Z5023 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,Z6314,Z2052,Z2052⟩,⟨(R u128 Z2890 128),Z7428,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4117 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1472 u30 30),Z5247,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u124 Z2276 124),(R Z6588 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7656 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z938 u27 27),Z4552,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1765,(R Z5673 u112 112),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6865 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z4628,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5745,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R Z6942 u46 46),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z213 65),Z3733,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1143,(R (R Z4947 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R u53 Z2762 53),(R Z7252 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4051 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5047 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u121 Z2123 121),Z6390,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R Z7457 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4198,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5302,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2345,Z6678,Z2345,Z2345⟩,⟨Z3209,Z7702,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4671 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z5806,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2692 u60 60),Z7053,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z277,Z3780,Z277,Z277⟩,⟨Z1176,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1176,Z1176⟩,⟨Z2008,(R Z6194 u30 30),Z2008,Z2008⟩,⟨(R u53 Z2810 53),Z7323,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,(R (R Z4079 u15 15) u79 79),Z493,Z493⟩,⟨(R u91 Z1370 91),(R Z5131 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2210,(R Z6456 u30 30),Z2210,Z2210⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7502 u30 30),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4286 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1623 32),(R Z5397 u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2412,(R Z6760 u46 46),Z2412,Z2412⟩,⟨(R u128 (R u124 Z3301 124) 128),(R (R Z7759 u30 30) u46 46),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R (R Z4905 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u117 Z1911 117),Z5970,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2725 53),Z7084,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3828,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1211,(R (R Z5010 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2027,Z6266,Z2027,Z2027⟩,⟨(R u117 Z2848 117),Z7398,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4098 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1422 91),Z5183,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2239 u123 123),Z6526,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3013 57),Z7640,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z899,Z4478,Z899,Z899⟩,⟨Z1729,(R Z5552 u112 112),Z1729,Z1729⟩,⟨Z2463,(R Z6814 u46 46),Z2463,Z2463⟩,⟨Z3359,(R Z7837 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3694,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1117,Z1117⟩,⟨Z1957,Z6038,Z1957,Z1957⟩,⟨(R u117 Z2745 117),(R Z7154 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3875,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R (R Z5028 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,Z6330,Z2059,Z2059⟩,⟨Z2895,Z7432,Z2895,Z2895⟩⟩,⟨⟨(R u14 Z609 14),Z4122,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1479,Z5259,Z1479,Z1479⟩,⟨(R Z2316 u46 46),Z6610,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7662,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z947,(R Z4566 u106 106),Z947,Z947⟩,⟨Z1788,(R Z5689 u112 112),Z1788,Z1788⟩,⟨Z2582,(R Z6878 u46 46),Z2582,Z2582⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R Z4650 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),(R Z5760 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2661 u123 123),Z6973,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z225,Z3739,Z225,Z225⟩,⟨Z1153,(R (R Z4967 u15 15) u79 79),Z1153,Z1153⟩,⟨Z1979,Z6138,Z1979,Z1979⟩,⟨(R u117 Z2783 117),Z7280,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z440,(R (R Z4057 u15 15) u79 79),Z440,Z440⟩,⟨Z1329,(R (R Z5053 u15 15) u79 79),Z1329,Z1329⟩,⟨(R Z2131 u106 106),(R Z6410 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2928 57),(R Z7464 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z4218,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨(R u32 Z1555 32),Z5309,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6694 u46 46),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3232 u64 64),(R Z7727 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),Z4678,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1865,(R Z5822 u112 112),Z1865,Z1865⟩,⟨Z2699,(R Z7064 u46 46),Z2699,Z2699⟩⟩,⟨⟨Z291,Z3789,Z291,Z291⟩,⟨Z1180,(R (R Z4996 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2012,Z6214,Z2012,Z2012⟩,⟨(R u53 Z2820 53),(R Z7349 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u91 Z522 91),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1378 91),(R (R Z5150 u106 106) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2216,Z6470,Z2216,Z2216⟩,⟨(R u57 Z2953 57),(R Z7522 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z859,Z4306,Z859,Z859⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5407,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2423 u15 15),(R Z6775 u46 46),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3321,(R Z7783 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3649,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1101 u30 30),(R (R Z4912 u15 15) u79 79),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R u53 Z2731 53),(R Z7108 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3832,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1221,(R (R (R (R Z5014 u15 15) u79 79) u106 106) u112 112),Z1221,Z1221⟩,⟨Z2032,(R Z6280 u46 46),Z2032,Z2032⟩,⟨Z2869,Z7405,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4103 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5197,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2243,(R Z6546 u30 30),Z2243,Z2243⟩,⟨(R u124 Z3092 124),(R Z7645 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z908,Z4506,Z908,Z908⟩,⟨Z1738,(R Z5567 u112 112),Z1738,Z1738⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6835 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3710,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1121,(R (R Z4931 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1963,Z6054,Z1963,Z1963⟩,⟨(R u117 Z2750 117),(R Z7167 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3879,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R Z5032 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2068,Z6342,Z2068,Z2068⟩,⟨(R u128 Z2900 128),(R Z7440 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4146,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1495,Z5267,Z1495,Z1495⟩,⟨Z2321,Z6630,Z2321,Z2321⟩,⟨Z3158,(R Z7674 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z956,(R Z4586 u106 106),Z956,Z956⟩,⟨Z1793,(R Z5708 u106 106),Z1793,Z1793⟩,⟨Z2601,Z6892,Z2601,Z2601⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36876 ok36876)
